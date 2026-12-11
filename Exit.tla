-------------------------------- MODULE Exit --------------------------------
(***************************************************************************)
(* Scenario 7: exit and shutdown while other threads or domains run.       *)
(* Ledger rows D-12 .. D-17; brief §6.1 MC-7; §5 NoDoubleFree /             *)
(* NoUseAfterShutdown. Source: ocaml-specular @ bbe7532598.                 *)
(*                                                                         *)
(* Owns the Core lifecycle labels t_finalise_heap, sat_unlock_mut,         *)
(* t_dec_running and the main thread's "main_exit" continuation of         *)
(* caml_shutdown.                                                          *)
(*                                                                         *)
(* Modelled paths, in source order:                                        *)
(*  Stdlib.exit (stdlib.ml:579-581) / end of program (std_exit.ml,         *)
(*    startup_nat.c:135-136, main.c:37-38)                                 *)
(*  -> do_at_exit (stdlib.ml:575-577 -> domain.ml:246-248)                 *)
(*  -> caml_do_exit (sys.c:136-213)                                        *)
(*     -> [cleanup_on_exit] caml_shutdown (startup_aux.c:232-274)          *)
(*        -> caml_domain_terminate(true) (Core labels, then "main_exit")   *)
(*        -> caml_free_domains (domain.c:2461-2493)                        *)
(*        -> caml_stat_destroy_pool (memory.c:716-733)                     *)
(*        -> caml_terminate_signals (signals.c:683-689)                    *)
(*     -> CAML_RUNTIME_EVENTS_DESTROY (sys.c:207)                          *)
(*     -> caml_terminate_signals (sys.c:211) -> exit (sys.c:212)           *)
(*  plus: Domain.join (domain.ml:291-302), Domain.at_exit (domain.ml:      *)
(*  237-248), Domain.before_first_spawn (domain.ml:216-235), an OCaml      *)
(*  signal handler (signals.c handle_signal -> domain.c:1990-2004).        *)
(*                                                                         *)
(* The process is a model-level object: once a thread calls libc exit()    *)
(* the process is "exiting" (other threads keep running while atexit       *)
(* handlers run) and later "dead". Core keeps stepping after "dead"        *)
(* (Core has no process gate); every Exit action requires a live process  *)
(* and the test harness stops exploration at "dead" with a CONSTRAINT.     *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    Exit_Cleanup,      \* OCAMLRUNPARAM=c (startup_aux.c:107); forces the stat
                       \* pool (startup_nat.c:101-102, startup_aux.c:219-220)
    Exit_SigInstalled, \* an OCaml handler was installed by Sys.signal
                       \* (SA_ONSTACK, signals.c:721) before the window
    Exit_CvWaiter,     \* a systhread of domain 0 is parked in Condition.wait c m
                       \* (sync.c:193-205) when the window starts (D-15)
    Exit_ExitThr,      \* threads that may call Stdlib.exit (workload)
    Exit_MainReturns,  \* the main program may end normally (std_exit.ml)
    Exit_AtExitThr,    \* threads whose OCaml code calls Domain.at_exit f
    Exit_Hooks,        \* Domain.before_first_spawn hooks the program registers
    Exit_Join          \* threads may call Domain.join

ASSUME Exit_Cleanup \in BOOLEAN /\ Exit_SigInstalled \in BOOLEAN
ASSUME Exit_CvWaiter \in BOOLEAN /\ Exit_MainReturns \in BOOLEAN /\ Exit_Join \in BOOLEAN
ASSUME Exit_ExitThr \subseteq Thr /\ Exit_AtExitThr \subseteq Thr
ASSUME Exit_Hooks \subseteq {"h1", "h2"}

(* Domain.at_exit callbacks (named closures of the program). User code    *)
(* registers any of them; a running callback may itself call             *)
(* Domain.at_exit with another one (e.g. the first use of Format's         *)
(* std_formatter key, whose initialiser registers its flush hook,          *)
(* format.ml:1115-1124, ledger D-16 re-entrant variant) or register        *)
(* nothing (MI-exitfork-1). A callback may be registered again (f that    *)
(* registers g, run twice, leaves g twice in the chain: trace exit_c1_      *)
(* atexit). MODEL BOUNDS (no code counterpart): user code registers at     *)
(* most two distinct callbacks; a callback never registers itself; the     *)
(* chain holds at most Exit_MaxChain entries. Exit_AtExitOnce counts runs  *)
(* by name, so without the first two bounds it would be violated by two    *)
(* legitimate registrations of one closure instead of by a chain run twice *)
(* (the c=1 shutdown double run it is meant to find).                      *)
Exit_Cbs == {"f", "g"}
Exit_MaxChain == 4

(* Ghost error tags (each set by the step that performs the bad access).  *)
Exit_ErrTags == {"ss0_double_free",   \* signals.c:647 second free (D-13 B)
                 "ss0_uaf_signal",    \* signal frame on freed altstack (D-13 A)
                 "iw_null_store",     \* domain.c:398-399 store through NULL (D-12 A)
                 "all_domains_uaf",   \* handler reads freed all_domains (D-12 B)
                 "term_mutex_uaf",    \* domain.c:1396 unlock of freed mutex (D-14 b)
                 "cond_destroy_waiter", \* pthread_cond_destroy with a waiter (D-15)
                 "shutdown_fatal"}    \* startup_aux.c:236-238 (MC-7 sibling)

(* Sub-program counter of a thread on the exit path *)
Exit_XLabels == {
  "none",
  "x_atexit",        \* do_at_exit from Stdlib.exit or std_exit.ml (OCaml)
  "x_do_exit",       \* sys.c:137-198 caml_do_exit up to the cleanup test
  "x_sd_load",       \* startup_aux.c:236 read startup_count
  "x_sd_store",      \* startup_aux.c:241 startup_count-- (store)
  "x_sd_callbacks",  \* startup_aux.c:245-246 call_registered_value (OCaml)
  "x_sd_alone",      \* startup_aux.c:247 caml_domain_alone()
  "x_sd_terminate",  \* startup_aux.c:258 inside caml_domain_terminate(true)
  "x_fd_wait",       \* domain.c:2468-2471 wait for slot 0's backup thread
  "x_fd_rest",       \* domain.c:2465-2482 remaining slots
  "x_sd_pool",       \* startup_aux.c:266-267 caml_stat_destroy_pool
  "x_ts_read",       \* signals.c:686 read caml_signal_stack_0
  "x_ts_disable",    \* signals.c:634-640 sigaltstack(SS_DISABLE), re-arm
  "x_ts_free",       \* signals.c:647 free(signal_stack)
  "x_ts_null",       \* signals.c:687 caml_signal_stack_0 = NULL
  "x_ev_destroy",    \* sys.c:207 CAML_RUNTIME_EVENTS_DESTROY
  "x_libc_exit",     \* sys.c:212 exit(retcode)
  "x_exited"}        \* inside libc exit
\* where caml_terminate_signals returns to
Exit_TsRets == {"none", "to_do_exit", "to_sd_done", "to_libc_exit"}
\* caller of do_at_exit
Exit_AeCtxs == {"none", "body", "exit", "return", "shutdown"}

VARIABLES
    \* ---- process-wide state ----
    Exit_proc,          \* "running" | "exiting" (libc exit called, sys.c:212) | "dead"
    Exit_ss0,           \* static caml_signal_stack_0 (signals.c:654): "blk" | "null"
    Exit_ss0Blk,        \* the malloc'd block (signals.c:613): "live" | "freed"
    Exit_ss0Kernel,     \* main OS thread's kernel sigaltstack still names the block
                        \* (registered signals.c:616 via caml_init_signals :657-662)
    Exit_startupCount,  \* static startup_count (startup_aux.c:188)
    Exit_domainsExiting,\* domains_exiting (domain.c:244, set at :2456-2459)
    Exit_pool,          \* static pool (memory.c:671): "none" | "live" | "destroyed"
    Exit_iw0,           \* all_domains[0].interruptor.interrupt_word: "word" | "null"
    Exit_fdRuns,        \* number of caml_free_domains executions (ghost, 0..2)
    Exit_err,           \* ghost: error tags reached
    \* ---- custom blocks finalised by caml_finalise_heap ----
    Exit_cvWaiter,      \* the condition c still has its parked waiter (glibc __wrefs > 0)
    Exit_cvFreed,       \* c's pthread_cond_t destroyed and freed (sync_posix.h:96-101)
    Exit_tsFreed,       \* domains whose term_sync mutex was destroyed and freed
                        \* by caml_mutex_finalize (sync.c:64-67, sync_posix.h:57-63)
    Exit_fhPc,          \* caml_finalise_heap: "idle" | "run" | "cond_destroy_wait"
    Exit_fhTodo,        \* custom blocks not yet finalised ("cv" or a Thr)
    \* ---- signal handler context (one handler at a time) ----
    Exit_sigPc,         \* "idle" | "store" (between domain.c:1998 load and :398 reload)
    \* ---- per thread exit path ----
    Exit_xpc,           \* sub-pc on the exit path
    Exit_tsRet,         \* return point of caml_terminate_signals
    Exit_tsLocal,       \* local copy of caml_signal_stack_0 read at signals.c:686
    Exit_scLocal,       \* value of startup_count read at startup_aux.c:236
    \* ---- Domain.at_exit (domain.ml:237-248) ----
    Exit_aeChain,       \* DLS at_exit_key chain, newest first
    Exit_aeSnap,        \* callbacks left in the chain read by do_at_exit (:247)
    Exit_aeCtx,         \* caller of the running do_at_exit
    Exit_aeRuns,        \* ghost: number of calls of each callback (capped at 2)
    Exit_aeBodyDone,    \* the spawned body's do_at_exit (domain.ml:279) returned normally
    \* ---- Domain.before_first_spawn (domain.ml:216-235) ----
    Exit_fds,           \* first_domain_spawned (:216)
    Exit_fsChain,       \* first_spawn_function (:218), oldest first
    Exit_fsReg,         \* ghost: hooks accepted by before_first_spawn
    Exit_fsRan,         \* ghost: hooks that ran
    Exit_fsSnap,        \* hooks left in the chain do_before_first_spawn runs (:232)
    Exit_rawSpawn,      \* ghost: a Domain.spawn went past do_before_first_spawn (:257)
    \* ---- Domain.join (domain.ml:291-302) ----
    Exit_joinTgt,       \* domain being joined, or NoThr
    Exit_joinDone       \* ghost: domains whose Domain.join returned

Exit_vars == <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
               Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err,
               Exit_cvWaiter, Exit_cvFreed, Exit_tsFreed, Exit_fhPc, Exit_fhTodo,
               Exit_sigPc, Exit_xpc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
               Exit_aeChain, Exit_aeSnap, Exit_aeCtx, Exit_aeRuns, Exit_aeBodyDone,
               Exit_fds, Exit_fsChain, Exit_fsReg, Exit_fsRan, Exit_fsSnap,
               Exit_rawSpawn, Exit_joinTgt, Exit_joinDone>>
Exit_FairVars == <<core_vars, Exit_vars>>

\* variable groups for frames
Exit_procVars == <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                   Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
Exit_blkVars == <<Exit_cvWaiter, Exit_cvFreed, Exit_tsFreed, Exit_fhPc, Exit_fhTodo>>
Exit_xVars == <<Exit_xpc, Exit_tsRet, Exit_tsLocal, Exit_scLocal>>
Exit_aeVars == <<Exit_aeChain, Exit_aeSnap, Exit_aeCtx, Exit_aeRuns, Exit_aeBodyDone>>
Exit_fsVars == <<Exit_fds, Exit_fsChain, Exit_fsReg, Exit_fsRan, Exit_fsSnap, Exit_rawSpawn>>

Exit_TypeOK ==
  /\ Exit_proc \in {"running", "exiting", "dead"}
  /\ Exit_ss0 \in {"blk", "null"}
  /\ Exit_ss0Blk \in {"live", "freed"}
  /\ Exit_ss0Kernel \in BOOLEAN
  /\ Exit_startupCount \in 0..1
  /\ Exit_domainsExiting \in BOOLEAN
  /\ Exit_pool \in {"none", "live", "destroyed"}
  /\ Exit_iw0 \in {"word", "null"}
  /\ Exit_fdRuns \in 0..2
  /\ Exit_err \subseteq Exit_ErrTags
  /\ Exit_cvWaiter \in BOOLEAN
  /\ Exit_cvFreed \in BOOLEAN
  /\ Exit_tsFreed \subseteq Thr
  /\ Exit_fhPc \in {"idle", "run", "cond_destroy_wait"}
  /\ Exit_fhTodo \subseteq ({"cv"} \cup Thr)
  /\ Exit_sigPc \in {"idle", "store"}
  /\ Exit_xpc \in [Thr -> Exit_XLabels]
  /\ Exit_tsRet \in [Thr -> Exit_TsRets]
  /\ Exit_tsLocal \in [Thr -> {"blk", "null"}]
  /\ Exit_scLocal \in [Thr -> 0..1]
  /\ Exit_aeChain \in [Thr -> Seq(Exit_Cbs)]
  /\ Exit_aeSnap \in [Thr -> Seq(Exit_Cbs)]
  /\ Exit_aeCtx \in [Thr -> Exit_AeCtxs]
  /\ Exit_aeRuns \in [Thr -> [Exit_Cbs -> 0..2]]
  /\ Exit_aeBodyDone \in [Thr -> BOOLEAN]
  /\ Exit_fds \in BOOLEAN
  /\ Exit_fsChain \in Seq(Exit_Hooks)
  /\ Exit_fsReg \subseteq Exit_Hooks
  /\ Exit_fsRan \subseteq Exit_Hooks
  /\ Exit_fsSnap \in Seq(Exit_Hooks)
  /\ Exit_rawSpawn \in BOOLEAN
  /\ Exit_joinTgt \in [Thr -> Thr \cup {NoThr}]
  /\ Exit_joinDone \subseteq Thr

Exit_Init ==
  /\ Exit_proc = "running"
  /\ Exit_ss0 = "blk"                    \* signals.c:657-662 caml_init_signals
  /\ Exit_ss0Blk = "live"
  /\ Exit_ss0Kernel = TRUE               \* signals.c:616 sigaltstack on the main thread
  /\ Exit_startupCount = 1               \* startup_aux.c:215 one caml_startup
  /\ Exit_domainsExiting = FALSE
  /\ Exit_pool = IF Exit_Cleanup THEN "live" ELSE "none"  \* memory.c:705-714
  /\ Exit_iw0 = "word"
  /\ Exit_fdRuns = 0
  /\ Exit_err = {}
  /\ Exit_cvWaiter = Exit_CvWaiter
  /\ Exit_cvFreed = FALSE
  /\ Exit_tsFreed = {}
  /\ Exit_fhPc = "idle"
  /\ Exit_fhTodo = {}
  /\ Exit_sigPc = "idle"
  /\ Exit_xpc = [t \in Thr |-> "none"]
  /\ Exit_tsRet = [t \in Thr |-> "none"]
  /\ Exit_tsLocal = [t \in Thr |-> "null"]
  /\ Exit_scLocal = [t \in Thr |-> 0]
  /\ Exit_aeChain = [t \in Thr |-> <<>>]
  /\ Exit_aeSnap = [t \in Thr |-> <<>>]
  /\ Exit_aeCtx = [t \in Thr |-> "none"]
  /\ Exit_aeRuns = [t \in Thr |-> [c \in Exit_Cbs |-> 0]]
  /\ Exit_aeBodyDone = [t \in Thr |-> FALSE]
  /\ Exit_fds = FALSE
  /\ Exit_fsChain = <<>>
  /\ Exit_fsReg = {}
  /\ Exit_fsRan = {}
  /\ Exit_fsSnap = <<>>
  /\ Exit_rawSpawn = FALSE
  /\ Exit_joinTgt = [t \in Thr |-> NoThr]
  /\ Exit_joinDone = {}

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
Exit_Live == Exit_proc # "dead"
\* callback c is in t's at_exit chain
Exit_InChain(t, c) == \E i \in 1..Len(Exit_aeChain[t]) : Exit_aeChain[t][i] = c
Exit_Min2(n) == IF n > 2 THEN 2 ELSE n
\* plain OCaml code may start an operation on t
Exit_Idle(t) == pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ Exit_xpc[t] = "none"
                /\ Exit_aeCtx[t] = "none" /\ Exit_joinTgt[t] = NoThr
\* the OS thread exists (the signal can be delivered to it)
Exit_Alive(t) == t = MainThr \/ pc[t] \notin {"unborn", "gone"}
\* the thread of a spawned domain holds its term_sync mutex: locked by
\* sync_result (domain.c:1365) at sat_sync_result, unlocked at :1396
Exit_HoldsTermMutex(d) ==
  d # MainThr /\ ~dcFailed[d] /\ pc[d] \in (SeqSet(TermLabels) \cup {"sat_unlock_mut"})
\* mutator activity values of this module
Exit_ML == "Exit:ml"          \* OCaml code (poll points)
Exit_C == "Exit:c"            \* C code of the exit path (no poll point)
Exit_MLHooks == "Exit:ml_hooks"

Exit_SetX(t, l) == Exit_xpc' = [Exit_xpc EXCEPT ![t] = l]

(***************************************************************************)
(* Stdlib.exit and end of program                                          *)
(***************************************************************************)
\* stdlib.ml:579-581 exit: do_at_exit (stdlib.ml:575-577) first runs the
\* domain-local chain: domain.ml:246-248 reads the DLS slot once.
Exit_Stdlib_exit(t) ==
  /\ Exit_Live /\ t \in Exit_ExitThr /\ Exit_Idle(t)
  /\ ~Exit_aeBodyDone[t]
  /\ Exit_SetX(t, "x_atexit")
  /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "exit"]
  /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = Exit_aeChain[t]]
  /\ Core_SetActFrame(t, Exit_ML)
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeChain, Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

\* std_exit.ml: "let _ = do_at_exit()" at the end of the main program
Exit_Std_exit(t) ==
  /\ Exit_Live /\ t = MainThr /\ Exit_MainReturns /\ Exit_Idle(t)
  /\ Exit_SetX(t, "x_atexit")
  /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "return"]
  /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = Exit_aeChain[t]]
  /\ Core_SetActFrame(t, Exit_ML)
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeChain, Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* Domain.at_exit and do_at_exit (domain.ml:237-248, :271-286)             *)
(***************************************************************************)
\* domain.ml:239-244 at_exit c: DLS.get, closure, DLS.set (single thread
\* per domain here: no systhreads on spawned domains); the new closure
\* runs c first, then the old chain
Exit_Domain_at_exit(t) ==
  /\ Exit_Live /\ t \in Exit_AtExitThr /\ Exit_Idle(t)
  /\ ~Exit_aeBodyDone[t]
  /\ \E c \in Exit_Cbs :
       /\ ~Exit_InChain(t, c)
       /\ Exit_aeChain' = [Exit_aeChain EXCEPT ![t] = <<c>> \o @]
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeSnap,
                 Exit_aeCtx, Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* domain.ml:274-279: the spawned body ran f () and now runs do_at_exit,
\* which reads the DLS slot once (:247)
Exit_body_do_at_exit(t) ==
  /\ Exit_Live /\ t # MainThr /\ Exit_Idle(t)
  /\ ~Exit_aeBodyDone[t]
  /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "body"]
  /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = Exit_aeChain[t]]
  /\ Core_SetActFrame(t, Exit_ML)
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeChain,
                 Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* domain.ml:241-242 new_exit (): f (); old_exit (): call the head of the
\* chain that was read. The callback does whatever the program says: it
\* may register nothing, or call Domain.at_exit c, which stores the new
\* chain in the DLS slot (:244), not in the chain being run (MI-exitfork-1;
\* the model let only "f" run and made it always register "g").
Exit_do_at_exit_Call(t) ==
  /\ Exit_Live /\ Exit_aeCtx[t] # "none" /\ Exit_aeSnap[t] # <<>> /\ Free(t)
  /\ LET cb == Head(Exit_aeSnap[t]) IN
     /\ Exit_aeRuns' = [Exit_aeRuns EXCEPT ![t][cb] = Exit_Min2(@ + 1)]
     /\ \/ UNCHANGED Exit_aeChain
        \/ /\ Len(Exit_aeChain[t]) < Exit_MaxChain
           /\ \E c \in Exit_Cbs \ {cb} :
                Exit_aeChain' = [Exit_aeChain EXCEPT ![t] = <<c>> \o @]
  /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = Tail(@)]
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeCtx,
                 Exit_aeBodyDone, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* do_at_exit returns to its caller
Exit_do_at_exit_Return(t) ==
  /\ Exit_Live /\ Exit_aeCtx[t] # "none" /\ Exit_aeSnap[t] = <<>> /\ Free(t)
  /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "none"]
  /\ CASE Exit_aeCtx[t] = "body" ->
          \* domain.ml:279-280 body returns res: back in domain_thread_func
          /\ Exit_aeBodyDone' = [Exit_aeBodyDone EXCEPT ![t] = TRUE]
          /\ Core_SetActFrame(t, "none")
          /\ UNCHANGED <<Exit_xpc, Exit_tsRet>>
       [] Exit_aeCtx[t] = "exit" ->
          \* stdlib.ml:577 exit_function (flush_all and Stdlib.at_exit
          \* functions, once-guarded at :564-567), then caml_sys_exit
          \* (sys.c:215-218) -> caml_do_exit
          /\ Exit_SetX(t, "x_do_exit")
          /\ Core_SetActFrame(t, Exit_C)
          /\ UNCHANGED <<Exit_aeBodyDone, Exit_tsRet>>
       [] Exit_aeCtx[t] = "return" ->
          \* std_exit.ml returns; caml_start_program returns to
          \* caml_startup_common, which calls caml_terminate_signals
          \* (startup_nat.c:135-136); main.c:38 then calls caml_do_exit(0)
          /\ Exit_SetX(t, "x_ts_read")
          /\ Exit_tsRet' = [Exit_tsRet EXCEPT ![t] = "to_do_exit"]
          /\ Core_SetActFrame(t, Exit_C)
          /\ UNCHANGED Exit_aeBodyDone
       [] OTHER ->
          \* startup_aux.c:246 call_registered_value("Thread.at_shutdown")
          \* (caml_thread_cleanup, st_stubs.c:656-666: no effect modelled)
          /\ Exit_SetX(t, "x_sd_alone")
          /\ Core_SetActFrame(t, Exit_C)
          /\ UNCHANGED <<Exit_aeBodyDone, Exit_tsRet>>
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsLocal, Exit_scLocal,
                 Exit_aeChain, Exit_aeSnap, Exit_aeRuns, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* FAULT (§3.3 asynchronous exception at a poll point inside a callback):
\* the rest of the chain is not run.
Exit_FaultAsyncRaise(t) ==
  /\ Exit_Live /\ Exit_aeCtx[t] \in {"body", "exit", "shutdown"}
  /\ Exit_aeSnap[t] # <<>> /\ Free(t)
  /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = <<>>]
  /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "none"]
  /\ CASE Exit_aeCtx[t] = "body" ->
          \* domain.ml:274-280: res branch returns the exception; the
          \* exception branch swallows it (:285); body ends either way
          /\ Core_SetActFrame(t, "none") /\ UNCHANGED Exit_xpc
       [] Exit_aeCtx[t] = "exit" ->
          \* the exception escapes Stdlib.exit (stdlib.ml:580): no sys_exit
          /\ Core_SetActFrame(t, "none") /\ Exit_SetX(t, "none")
       [] OTHER ->
          \* startup_aux.c:225-229 caml_callback_res: result ignored
          /\ Core_SetActFrame(t, Exit_C) /\ Exit_SetX(t, "x_sd_alone")
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeChain, Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

\* Poll points of the OCaml code run by this module (callbacks, hooks):
\* caml_handle_gc_interrupt services a pending STW interrupt in place.
Exit_Poll(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] \in {Exit_ML, Exit_MLHooks}
  /\ Core_PollFrame(t)
  /\ UNCHANGED Exit_vars

(***************************************************************************)
(* caml_do_exit (sys.c:136-213)                                            *)
(***************************************************************************)
\* sys.c:137-196: minor-allocation event, GC statistics, debugger;
\* sys.c:197-198 if (caml_params->cleanup_on_exit) caml_shutdown();
Exit_caml_do_exit(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_do_exit"
  /\ Exit_SetX(t, IF Exit_Cleanup THEN "x_sd_load" ELSE "x_ev_destroy")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* startup_aux.c:236-238: if (startup_count <= 0) caml_fatal_error (abort)
\* The read of the plain static is separate from the store at :241.
Exit_caml_shutdown_Load(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_sd_load"
  /\ IF Exit_startupCount <= 0
       THEN /\ Exit_err' = Exit_err \cup {"shutdown_fatal"}
            /\ Exit_proc' = "dead"          \* caml_fatal_error -> abort()
            /\ UNCHANGED <<Exit_xpc, Exit_scLocal>>
       ELSE /\ Exit_scLocal' = [Exit_scLocal EXCEPT ![t] = Exit_startupCount]
            /\ Exit_SetX(t, "x_sd_store")
            /\ UNCHANGED <<Exit_err, Exit_proc>>
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_aeVars,
                 Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* startup_aux.c:241 startup_count--; :242-243 return unless last;
\* :245 call_registered_value("Pervasives.do_at_exit") runs do_at_exit again
Exit_caml_shutdown_Store(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_sd_store"
  /\ Exit_startupCount' = Exit_scLocal[t] - 1
  /\ IF Exit_scLocal[t] - 1 > 0
       THEN /\ Exit_SetX(t, "x_ev_destroy")
            /\ UNCHANGED <<Exit_aeCtx, Exit_aeSnap>>
            /\ UNCHANGED core_vars
       ELSE /\ Exit_SetX(t, "x_sd_callbacks")
            /\ Exit_aeCtx' = [Exit_aeCtx EXCEPT ![t] = "shutdown"]
            /\ Exit_aeSnap' = [Exit_aeSnap EXCEPT ![t] = Exit_aeChain[t]]
            /\ Core_SetActFrame(t, Exit_ML)
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_domainsExiting,
                 Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeChain, Exit_aeRuns, Exit_aeBodyDone, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* startup_aux.c:247-258: caml_domain_alone() (domain.h:118-121) reads
\* caml_num_domains_running
Exit_caml_shutdown_NotAlone(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_sd_alone" /\ numRunning # 1
  /\ Exit_domainsExiting' = TRUE           \* :248 caml_set_domains_exiting
  /\ Exit_SetX(t, "x_ev_destroy")          \* :254 return
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* startup_aux.c:258 caml_domain_terminate(true): Core runs the labels
Exit_caml_shutdown_Alone(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_sd_alone" /\ numRunning = 1
  /\ Core_CallTerminateFrame(t, TRUE)
  /\ Exit_SetX(t, "x_sd_terminate")
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* "main_exit": caml_domain_terminate(true) returned (domain.c:2454);
\* startup_aux.c:259-264 caml_finalise_freelist, caml_free_gc_stats,
\* caml_free_locale, (bytecode) caml_free_shared_libs: no other domain
\* runs, no effect modelled.
Exit_caml_shutdown_AfterTerminate(t) ==
  /\ Exit_Live /\ pc[t] = "main_exit" /\ Exit_xpc[t] = "x_sd_terminate"
  /\ Exit_SetX(t, "x_fd_wait")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* caml_free_domains, first iteration (slot 0, domain.c:2465-2481):
\* wait for its backup thread (:2468-2471, backup_thread_running :414-417),
\* then interrupt_word = NULL (:2473), free its mutexes/conds (:2474-2481)
Exit_caml_free_domains_Slot0(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_fd_wait"
  /\ btMsg[MainSlot] = "INIT"
  /\ Exit_iw0' = "null"
  /\ Exit_fdRuns' = Exit_Min2(Exit_fdRuns + 1)
  /\ Exit_SetX(t, "x_fd_rest")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* remaining iterations: wait for every other backup thread, free
Exit_caml_free_domains_Rest(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_fd_rest"
  /\ \A s \in Slot : btMsg[s] = "INIT"
  /\ Exit_SetX(t, "x_sd_pool")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal,
                 Exit_scLocal, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* startup_aux.c:266-267 if (caml_free_domains()) caml_stat_destroy_pool();
\* memory.c:716-733: under pool_mutex, frees every block if pool != NULL.
\* (domain_canceled, domain.c:2477, is never set in these configurations.)
Exit_caml_stat_destroy_pool(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_sd_pool"
  /\ Exit_pool' = IF Exit_pool = "live" THEN "destroyed" ELSE Exit_pool
  /\ Exit_SetX(t, "x_ts_read")
  /\ Exit_tsRet' = [Exit_tsRet EXCEPT ![t] = "to_sd_done"]   \* :268
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* caml_terminate_signals (signals.c:683-689, caml_free_signal_stack       *)
(* signals.c:627-649). Called from startup_nat.c:136, startup_aux.c:268,   *)
(* sys.c:211 (and fail_nat.c:77, not modelled: foreign thread).            *)
(***************************************************************************)
\* signals.c:686 caml_free_signal_stack(caml_signal_stack_0): plain read
Exit_caml_terminate_signals_Read(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_ts_read"
  /\ Exit_tsLocal' = [Exit_tsLocal EXCEPT ![t] = Exit_ss0]
  /\ Exit_SetX(t, "x_ts_disable")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* signals.c:634: sigaltstack(SS_DISABLE) acts on the calling thread only.
\* :638-640: if the caller's previous stack was enabled and is not the one
\* being freed, re-activate it. Only the main OS thread's registration names
\* caml_signal_stack_0: it is dropped iff the main thread frees the block
\* itself; a main thread that read NULL re-arms the old (block) stack.
Exit_caml_free_signal_stack_Disable(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_ts_disable"
  /\ Exit_ss0Kernel' = IF t = MainThr /\ Exit_tsLocal[t] = "blk" THEN FALSE
                       ELSE Exit_ss0Kernel
  /\ Exit_SetX(t, "x_ts_free")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_startupCount, Exit_domainsExiting,
                 Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* signals.c:647 free(signal_stack) (malloc'd at :613, default Linux build)
Exit_caml_free_signal_stack_Free(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_ts_free"
  /\ IF Exit_tsLocal[t] = "blk"
       THEN IF Exit_ss0Blk = "freed"
              THEN /\ Exit_err' = Exit_err \cup {"ss0_double_free"}
                   /\ UNCHANGED Exit_ss0Blk
              ELSE /\ Exit_ss0Blk' = "freed"
                   /\ UNCHANGED Exit_err
       ELSE UNCHANGED <<Exit_ss0Blk, Exit_err>>      \* free(NULL)
  /\ Exit_SetX(t, "x_ts_null")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* signals.c:687 caml_signal_stack_0 = NULL; return to the caller
Exit_caml_terminate_signals_Null(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_ts_null"
  /\ Exit_ss0' = "null"
  /\ Exit_SetX(t, CASE Exit_tsRet[t] = "to_do_exit" -> "x_do_exit"    \* main.c:38
                    [] Exit_tsRet[t] = "to_sd_done" -> "x_ev_destroy" \* startup_aux.c:273, sys.c:207
                    [] OTHER -> "x_libc_exit")                        \* sys.c:212
  /\ Exit_tsRet' = [Exit_tsRet EXCEPT ![t] = "none"]
  /\ Exit_tsLocal' = [Exit_tsLocal EXCEPT ![t] = "null"]
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_scLocal, Exit_aeVars, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

\* sys.c:207 CAML_RUNTIME_EVENTS_DESTROY (runtime_events.c:235-249):
\* RuntimeEvents' STW teardown, a no-op when the ring is not enabled (not
\* started in these configurations); then sys.c:211 caml_terminate_signals
Exit_caml_do_exit_EventsDestroy(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_ev_destroy"
  /\ Exit_SetX(t, "x_ts_read")
  /\ Exit_tsRet' = [Exit_tsRet EXCEPT ![t] = "to_libc_exit"]
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* sys.c:212 exit(retcode): libc runs atexit handlers, flushes, then _exit;
\* the other threads keep running meanwhile
Exit_caml_do_exit_LibcExit(t) ==
  /\ Exit_Live /\ Exit_xpc[t] = "x_libc_exit"
  /\ Exit_proc' = "exiting"
  /\ Exit_SetX(t, "x_exited")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_tsRet, Exit_tsLocal, Exit_scLocal,
                 Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* libc exit reaches _exit: every thread of the process stops
\* (no code counterpart in the repository: glibc exit -> _exit)
Exit_ProcessEnd ==
  /\ Exit_proc = "exiting"
  /\ Exit_proc' = "dead"
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns, Exit_err>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* Core labels owned by Exit                                               *)
(***************************************************************************)
\* domain.c:2452-2453 if (!last) atomic_fetch_add(&caml_num_domains_running,-1)
\* (ledger D-14: before the dying thread unlocks term_sync at :1396 and
\* frees ml_values at :1463)
Exit_caml_domain_terminate_DecRunning(t) ==
  /\ Exit_Live
  /\ CoreStep_t_dec_running(t)
  /\ UNCHANGED Exit_vars

\* domain.c:1396 caml_plat_unlock(mut): the mutex is a caml_stat block
\* (sync_posix.h:42) that caml_finalise_heap may have freed
\* (sync.c:64-67, sync_posix.h:57-63) or caml_stat_destroy_pool may have
\* released
Exit_sync_and_terminate_UnlockMut(t) ==
  /\ Exit_Live
  /\ CoreStep_sat_unlock_mut(t)
  /\ Exit_err' = IF t \in Exit_tsFreed \/ Exit_pool = "destroyed"
                   THEN Exit_err \cup {"term_mutex_uaf"} ELSE Exit_err
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

\* domain.c:2405-2410 (last): caml_adopt_all_orphan_heaps, then
\* caml_finalise_heap (shared_heap.c:840-852): the custom finaliser of
\* every non-free block in the unswept pools (shared_heap.c:810-838, :760-776).
\* The terminate loop's caml_finish_major_cycle flipped the cycle and no
\* sweep followed (ledger D-15), so every custom block is finalised:
\* the condition c and the term_sync mutexes of every spawned domain.
Exit_caml_finalise_heap_Start(t) ==
  /\ Exit_Live /\ pc[t] = "t_finalise_heap" /\ dlock[S(t)] = t
  /\ Exit_fhPc = "idle"
  /\ Exit_fhPc' = "run"
  /\ Exit_fhTodo' = (IF Exit_CvWaiter /\ ~Exit_cvFreed THEN {"cv"} ELSE {})
                    \cup {d \in Thr \ {MainThr} : pc[d] # "unborn" /\ d \notin Exit_tsFreed}
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_cvWaiter, Exit_cvFreed, Exit_tsFreed, Exit_sigPc,
                 Exit_xVars, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* shared_heap.c:822-825 final_fun(Val_hp(p)) for one block
Exit_caml_finalise_heap_Custom(t, b) ==
  /\ Exit_Live /\ pc[t] = "t_finalise_heap" /\ Exit_fhPc = "run" /\ b \in Exit_fhTodo
  /\ Exit_fhTodo' = Exit_fhTodo \ {b}
  /\ IF b = "cv"
       THEN \* caml_condition_finalize (sync.c:153-156) -> sync_condvar_destroy
            \* (sync_posix.h:96-101) -> pthread_cond_destroy: glibc 2.43 waits
            \* while a waiter reference is held (__wrefs), i.e. for ever here
            IF Exit_cvWaiter
              THEN /\ Exit_fhPc' = "cond_destroy_wait"
                   /\ Exit_err' = Exit_err \cup {"cond_destroy_waiter"}
                   /\ UNCHANGED <<Exit_cvFreed, Exit_tsFreed>>
              ELSE /\ Exit_cvFreed' = TRUE
                   /\ UNCHANGED <<Exit_fhPc, Exit_err, Exit_tsFreed>>
       ELSE \* caml_mutex_finalize (sync.c:64-67) -> sync_mutex_destroy
            \* (sync_posix.h:57-63): pthread_mutex_destroy (EBUSY ignored on a
            \* locked mutex), then caml_stat_free
            /\ Exit_tsFreed' = Exit_tsFreed \cup {b}
            /\ UNCHANGED <<Exit_fhPc, Exit_err, Exit_cvFreed>>
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_cvWaiter, Exit_sigPc, Exit_xVars, Exit_aeVars, Exit_fsVars,
                 Exit_joinTgt, Exit_joinDone>>

\* domain.c:2413 caml_orphan_shared_heap; leaves the label
Exit_caml_finalise_heap_Done(t) ==
  /\ Exit_Live /\ Exit_fhPc = "run" /\ Exit_fhTodo = {}
  /\ CoreStep_t_finalise_heap(t)
  /\ Exit_fhPc' = "idle"
  /\ UNCHANGED <<Exit_procVars, Exit_cvWaiter, Exit_cvFreed, Exit_tsFreed, Exit_fhTodo,
                 Exit_sigPc, Exit_xVars, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* Condition.broadcast c by domain 0 (sync.c caml_ml_condition_broadcast): *)
(* the parked systhread leaves pthread_cond_wait and then waits for the    *)
(* master lock; its later steps are not modelled.                          *)
(***************************************************************************)
Exit_Condition_broadcast(t) ==
  /\ Exit_Live /\ t = MainThr /\ Exit_Idle(t)
  /\ Exit_cvWaiter /\ ~Exit_cvFreed
  /\ Exit_cvWaiter' = FALSE
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_cvFreed, Exit_tsFreed, Exit_fhPc, Exit_fhTodo,
                 Exit_sigPc, Exit_xVars, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* Domain.join (domain.ml:291-302): Mutex.protect term_sync.mut, then      *)
(* Condition.wait until state = Finished. Both block in a blocking section *)
(* (sync.c:120-126, :201-203). The joiner returns only after the dying     *)
(* thread unlocked term_sync at domain.c:1396.                             *)
(***************************************************************************)
Exit_Domain_join_Block(t, d) ==
  /\ Exit_Live /\ Exit_Join /\ Exit_Idle(t)
  /\ d \in Thr \ {MainThr, t}
  /\ pc[d] \notin {"unborn", "dtf_free_ml", "gone"}
  /\ ~dcFailed[d] /\ hs[d] = "none" /\ parentOf[d] = NoThr   \* Domain.spawn returned
  /\ Exit_joinTgt' = [Exit_joinTgt EXCEPT ![t] = d]
  /\ Core_ReleaseDomainLock(t, "Exit:join_wait")
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fsVars, Exit_joinDone>>

\* the result is stored (domain.c:1371) and term_sync unlocked (:1396)
Exit_Domain_join_Wake(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] = "Exit:join_wait"
  /\ pc[Exit_joinTgt[t]] \in {"dtf_free_ml", "gone"}
  /\ Core_BtEnterOcaml(t, "Exit:join_leave")
  /\ UNCHANGED Exit_vars

\* caml_leave_blocking_section: re-acquire the domain lock; join returns
Exit_Domain_join_Lock(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] = "Exit:join_leave"
  /\ Core_AcquireDomainLock(t, "none")
  /\ Exit_joinTgt' = [Exit_joinTgt EXCEPT ![t] = NoThr]
  /\ Exit_joinDone' = Exit_joinDone \cup {Exit_joinTgt[t]}
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fsVars>>

(***************************************************************************)
(* Domain.before_first_spawn / do_before_first_spawn (domain.ml:216-235)   *)
(***************************************************************************)
\* domain.ml:220-226: flag false -> chain := old_f (); f ()
\* (the raising branch :221-222 changes nothing and is omitted)
Exit_Domain_before_first_spawn(t, h) ==
  /\ Exit_Live /\ Exit_Idle(t) /\ h \in Exit_Hooks \ Exit_fsReg
  /\ ~Exit_fds
  /\ Exit_fsChain' = Append(Exit_fsChain, h)
  /\ Exit_fsReg' = Exit_fsReg \cup {h}
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fds, Exit_fsRan, Exit_fsSnap, Exit_rawSpawn, Exit_joinTgt, Exit_joinDone>>

\* Domain.spawn (domain.ml:254-255) -> do_before_first_spawn (:229-235):
\* if the flag is set, the spawn goes on to Raw.spawn (:288); otherwise
\* set the flag (:231) and run the chain (:232). The flag test and set are
\* separate, but before the first spawn only domain 0 exists.
Exit_do_before_first_spawn(t) ==
  /\ Exit_Live /\ Exit_Idle(t) /\ Exit_Hooks # {} /\ ~Exit_rawSpawn
  /\ IF Exit_fds
       THEN /\ Exit_rawSpawn' = TRUE
            /\ UNCHANGED <<Exit_fds, Exit_fsSnap>>
            /\ UNCHANGED core_vars
       ELSE /\ Exit_fds' = TRUE
            /\ Exit_fsSnap' = Exit_fsChain
            /\ Core_SetActFrame(t, Exit_MLHooks)
            /\ UNCHANGED Exit_rawSpawn
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fsChain, Exit_fsReg, Exit_fsRan, Exit_joinTgt, Exit_joinDone>>

\* domain.ml:224-225 new_f (): old_f (); f (): one hook runs
Exit_do_before_first_spawn_Hook(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] = Exit_MLHooks /\ Free(t)
  /\ Exit_fsSnap # <<>>
  /\ Exit_fsRan' = Exit_fsRan \cup {Head(Exit_fsSnap)}
  /\ Exit_fsSnap' = Tail(Exit_fsSnap)
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fds, Exit_fsChain, Exit_fsReg, Exit_rawSpawn, Exit_joinTgt, Exit_joinDone>>

\* domain.ml:234 release the chain; Domain.spawn goes on to Raw.spawn
Exit_do_before_first_spawn_Done(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] = Exit_MLHooks /\ Free(t)
  /\ Exit_fsSnap = <<>>
  /\ Exit_fsChain' = <<>>
  /\ Exit_rawSpawn' = TRUE
  /\ Core_SetActFrame(t, "none")
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fds, Exit_fsReg, Exit_fsRan, Exit_fsSnap, Exit_joinTgt, Exit_joinDone>>

\* FAULT (§3.3 asynchronous exception at a poll inside a hook, or a hook
\* raising): the running hook started, the rest of the chain is skipped;
\* no try/finally, the flag stays set (ledger D-17 A)
Exit_FaultHookRaise(t) ==
  /\ Exit_Live /\ pc[t] = "run" /\ mact[t] = Exit_MLHooks /\ Free(t)
  /\ Exit_fsSnap # <<>>
  /\ Exit_fsRan' = Exit_fsRan \cup {Head(Exit_fsSnap)}
  /\ Exit_fsSnap' = <<>>
  /\ Core_SetActFrame(t, "none")
  /\ UNCHANGED <<Exit_procVars, Exit_blkVars, Exit_sigPc, Exit_xVars, Exit_aeVars,
                 Exit_fds, Exit_fsChain, Exit_fsReg, Exit_rawSpawn, Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* An OCaml signal handler (handle_signal, signals.c:693-) runs on the     *)
(* receiving thread's alternate stack (SA_ONSTACK, signals.c:721), records *)
(* the signal and calls caml_interrupt_all_signal_safe (domain.c:1990-     *)
(* 2004); slot 0's iteration is modelled.                                  *)
(***************************************************************************)
\* FAULT (§3.3 signal arrival) on thread th; first load of the word (:1998)
Exit_FaultSignal(th) ==
  /\ Exit_Live /\ Exit_SigInstalled /\ Exit_sigPc = "idle" /\ Exit_Alive(th)
  /\ LET onFreedStack == th = MainThr /\ Exit_ss0Kernel /\ Exit_ss0Blk = "freed"
         adFreed == Exit_pool = "destroyed"   \* all_domains is a pool block (domain.c:1076)
     IN /\ Exit_err' = Exit_err \cup (IF onFreedStack THEN {"ss0_uaf_signal"} ELSE {})
                                     \cup (IF adFreed THEN {"all_domains_uaf"} ELSE {})
        \* :2002 early exit on NULL (a freed block is read as NULL, the usual case)
        /\ Exit_sigPc' = IF adFreed \/ Exit_iw0 = "null" THEN "idle" ELSE "store"
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_blkVars, Exit_xVars, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

\* domain.c:2003 interrupt_domain (:396-400) loads the word again (:398) and
\* stores CAML_UINTNAT_MAX through it (:399)
Exit_interrupt_domain ==
  /\ Exit_Live /\ Exit_sigPc = "store"
  /\ Exit_err' = Exit_err \cup (IF Exit_iw0 = "null" THEN {"iw_null_store"} ELSE {})
                          \cup (IF Exit_pool = "destroyed" THEN {"all_domains_uaf"} ELSE {})
  /\ Exit_sigPc' = "idle"
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<Exit_proc, Exit_ss0, Exit_ss0Blk, Exit_ss0Kernel, Exit_startupCount,
                 Exit_domainsExiting, Exit_pool, Exit_iw0, Exit_fdRuns>>
  /\ UNCHANGED <<Exit_blkVars, Exit_xVars, Exit_aeVars, Exit_fsVars, Exit_joinTgt, Exit_joinDone>>

(***************************************************************************)
(* Next-state relation                                                     *)
(***************************************************************************)
Exit_ThreadStep(t) ==
  \/ Exit_Stdlib_exit(t) \/ Exit_Std_exit(t)
  \/ Exit_Domain_at_exit(t) \/ Exit_body_do_at_exit(t)
  \/ Exit_do_at_exit_Call(t) \/ Exit_do_at_exit_Return(t)
  \/ Exit_Poll(t)
  \/ Exit_caml_do_exit(t)
  \/ Exit_caml_shutdown_Load(t) \/ Exit_caml_shutdown_Store(t)
  \/ Exit_caml_shutdown_NotAlone(t) \/ Exit_caml_shutdown_Alone(t)
  \/ Exit_caml_shutdown_AfterTerminate(t)
  \/ Exit_caml_free_domains_Slot0(t) \/ Exit_caml_free_domains_Rest(t)
  \/ Exit_caml_stat_destroy_pool(t)
  \/ Exit_caml_terminate_signals_Read(t) \/ Exit_caml_free_signal_stack_Disable(t)
  \/ Exit_caml_free_signal_stack_Free(t) \/ Exit_caml_terminate_signals_Null(t)
  \/ Exit_caml_do_exit_EventsDestroy(t) \/ Exit_caml_do_exit_LibcExit(t)
  \/ Exit_caml_domain_terminate_DecRunning(t)
  \/ Exit_sync_and_terminate_UnlockMut(t)
  \/ Exit_caml_finalise_heap_Start(t)
  \/ \E b \in {"cv"} \cup Thr : Exit_caml_finalise_heap_Custom(t, b)
  \/ Exit_caml_finalise_heap_Done(t)
  \/ Exit_Condition_broadcast(t)
  \/ \E d \in Thr : Exit_Domain_join_Block(t, d)
  \/ Exit_Domain_join_Wake(t) \/ Exit_Domain_join_Lock(t)
  \/ \E h \in Exit_Hooks : Exit_Domain_before_first_spawn(t, h)
  \/ Exit_do_before_first_spawn(t)
  \/ Exit_do_before_first_spawn_Hook(t) \/ Exit_do_before_first_spawn_Done(t)

Exit_Next ==
  \/ \E t \in Thr : Exit_ThreadStep(t)
  \/ Exit_interrupt_domain
  \/ Exit_ProcessEnd

Exit_Fault ==
  \/ \E t \in Thr : Exit_FaultAsyncRaise(t)
  \/ \E t \in Thr : Exit_FaultHookRaise(t)
  \/ \E th \in Thr : Exit_FaultSignal(th)

(***************************************************************************)
(* Fairness: every thread keeps taking its non-fault steps (OS scheduler); *)
(* the process end follows libc exit (glibc exit -> _exit).                *)
(***************************************************************************)
Exit_Fairness ==
  /\ \A t \in Thr : WF_Exit_FairVars(Exit_ThreadStep(t))
  /\ WF_Exit_FairVars(Exit_ProcessEnd)

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
\* Structural: only domain 0 can be alone (caml_num_domains_running never
\* drops for the main domain, domain.c:2452), so only it terminates as last
Exit_AloneIsMain ==
  \A t \in Thr : Exit_xpc[t] = "x_sd_terminate" => t = MainThr

\* Structural: caml_finalise_heap runs only inside caml_domain_terminate(true)
Exit_FinaliseOnlyLast ==
  Exit_fhPc # "idle" => \E t \in Thr : pc[t] = "t_finalise_heap" /\ lastT[t]

\* Brief §5 NoDoubleFree (D-13 B, MC-7): the alternate signal stack of the
\* main thread is freed at most once
Exit_NoDoubleFreeSigStack == "ss0_double_free" \notin Exit_err

\* Brief §5 NoUseAfterShutdown (D-13 A, C): no signal frame is pushed on the
\* freed alternate stack still registered for the main thread
Exit_NoSignalOnFreedStack == "ss0_uaf_signal" \notin Exit_err

\* D-12 A: the handler never stores through a NULL interrupt word
Exit_NoNullInterruptStore == "iw_null_store" \notin Exit_err

\* D-12 B (NoUseAfterShutdown): the handler never reads all_domains after
\* caml_stat_destroy_pool freed it
Exit_NoAllDomainsUseAfterFree == "all_domains_uaf" \notin Exit_err

\* D-14 a (NoUseAfterShutdown): while the process lives, no thread is still
\* to run free_domain_ml_values (domain.c:1463, :1149-1154: pooled roots and
\* ml_values) or to unlock term_sync (:1396) once the pool is destroyed
Exit_NoUseAfterPoolDestroy ==
  (Exit_Live /\ Exit_pool = "destroyed")
    => \A d \in Thr \ {MainThr} : pc[d] \notin {"t_return", "sat_unlock_mut", "dtf_free_ml"}

\* D-14 a, joined case only: a domain whose Domain.join returned has not
\* yet run free_domain_ml_values when the pool is destroyed
Exit_NoUseAfterPoolDestroyJoined ==
  (Exit_Live /\ Exit_pool = "destroyed")
    => \A d \in Exit_joinDone : pc[d] # "dtf_free_ml"

\* D-14 b (NoUseAfterShutdown): term_sync is never unlocked after it was
\* destroyed and freed
Exit_NoTermMutexUseAfterFree == "term_mutex_uaf" \notin Exit_err

\* D-15: pthread_cond_destroy is never called on a condition with a parked
\* waiter (glibc 2.43: it waits for ever; the process hangs in exit)
Exit_NoCondDestroyWithWaiter == "cond_destroy_waiter" \notin Exit_err

\* D-16: once the spawned body's do_at_exit returned, every callback in the
\* domain's at_exit chain has been called (domain.mli:71-72)
Exit_AtExitCallbacksRun ==
  \A t \in Thr \ {MainThr} :
    Exit_aeBodyDone[t] =>
      \A i \in 1..Len(Exit_aeChain[t]) : Exit_aeRuns[t][Exit_aeChain[t][i]] >= 1

\* Model observation (not a ledger row): a domain-local at_exit callback is
\* called at most once (Stdlib.at_exit guards its own, stdlib.ml:563-567)
Exit_AtExitOnce == \A t \in Thr, c \in Exit_Cbs : Exit_aeRuns[t][c] <= 1

\* D-17: a Domain.spawn reaches Raw.spawn only after every registered
\* before_first_spawn hook has run (domain.mli:62-69)
Exit_FirstSpawnHooksRan == Exit_rawSpawn => Exit_fsReg \subseteq Exit_fsRan

\* MC-7 sibling: concurrent caml_shutdown calls never hit the
\* startup_count check (startup_aux.c:236-238)
Exit_NoShutdownFatal == "shutdown_fatal" \notin Exit_err

\* MC-7 sibling: caml_free_domains runs at most once
Exit_FreeDomainsOnce == Exit_fdRuns <= 1
=============================================================================
