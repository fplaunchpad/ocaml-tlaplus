------------------------------ MODULE ForkChild ------------------------------
(***************************************************************************)
(* Scenario 10: systhreads state in a fork child.                          *)
(* Ledger rows D-26 .. D-29; brief §6.1 MC-10; §5                           *)
(* ChildJoinOrDestroyTerminates. Source: ocaml-specular @ bbe7532598.       *)
(*                                                                         *)
(* Parent: the systhreads of domain 0 (ForkChild_Sys) share the domain     *)
(* through the master lock (st_pthreads.h:76-151). The systhread holding   *)
(* the master lock is the one whose OCaml code Core's MainThr runs; its    *)
(* OCaml steps require Free(MainThr). Systhreads in blocking sections run  *)
(* C code without the lock: they may hold pool_mutex (memory.c:672), an    *)
(* event mutex (st_pthreads.h:210) or wait on a condition variable.        *)
(*                                                                         *)
(* Unix.fork (otherlibs/unix/fork.c:36-62) is a §3.3 fault. The child is a *)
(* separate process holding a copy of the memory with only the calling    *)
(* thread; the model keeps the parent's variables frozen from the fork on  *)
(* and uses them as the child's copy (the parent's later behaviour is not  *)
(* part of Scenario 10). Core's variables keep describing the parent; the  *)
(* child runs a single domain and needs no STW with anyone.                *)
(* Fork is refused once a domain was spawned (fork.c:39-42,                *)
(* domain.c:2193-2197), brief §3.4.                                         *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    ForkChild_Sys,          \* systhreads of domain 0 in the parent
    ForkChild_MainSys,      \* the main systhread (the program's main thread)
    ForkChild_Pooled,       \* stat pool active: OCAMLRUNPARAM=c (startup_aux.c:219-220)
                            \* or caml_startup_pooled; also enables cleanup at exit
    ForkChild_ForkerKeepsCv,\* the forking thread still references condition c
                            \* (then only a c=1 exit finalises it in the child)
    ForkChild_MaxOps        \* workload bound: operations each parent systhread
                            \* starts before the fork (wait, broadcast, join, pool)

ASSUME ForkChild_MainSys \in ForkChild_Sys
ASSUME ForkChild_Pooled \in BOOLEAN /\ ForkChild_ForkerKeepsCv \in BOOLEAN
ASSUME ForkChild_MaxOps \in Nat

ForkChild_None == "none"
ForkChild_Y == "y0"   \* a thread the child creates with Thread.create

\* states of a parent systhread
ForkChild_StSet == {
  "run",           \* holds the master lock, runs OCaml
  "ready",         \* st_masterlock_acquire waits (st_pthreads.h:127-139)
  "cond_wait",     \* in pthread_cond_wait(c) (sync.c:202)
  "join_lockwait", \* st_event_wait: pthread_mutex_lock(e->lock) blocks (st_pthreads.h:252)
  "join_locked",   \* holds e->lock (st_pthreads.h:252-258)
  "join_wait",     \* in pthread_cond_wait(e->triggered) (st_pthreads.h:255)
  "pool_op",       \* blocking section holding pool_mutex (memory.c:686-703)
  "exiting",       \* thread_detach_from_runtime after the trigger (st_stubs.c:675-683)
  "done"}          \* removed from the ring
\* program counter of the child process
ForkChild_CpcSet == {
  "none",          \* no fork yet
  "hook",          \* caml_thread_reinitialize freeing the vanished threads' infos
                   \* (st_stubs.c:478-483); each free locks pool_mutex
  "user",          \* the forking thread runs OCaml code in the child
  "fin",           \* a custom finaliser: pthread_cond_destroy in progress
  "join",          \* Thread.join: st_event_wait locking e->lock (st_pthreads.h:252)
  "join_wait",     \* st_event_wait: pthread_cond_wait loop (st_pthreads.h:254-257)
  "exit_fin",      \* exit with cleanup: caml_finalise_heap over every custom block
  "exited"}        \* the child process ended
ForkChild_ErrTags == {"ring_singleton_remove", \* st_stubs.c:446 CAMLassert fails
                      "exit_without_at_exit"}  \* last thread returns: glibc exit(0)
ForkChild_Blocks == {"cv"} \cup ForkChild_Sys  \* condition c and each thread's event

VARIABLES
    \* ---- parent (copied into the child at the fork) ----
    ForkChild_holder,   \* master lock owner (busy, st_pthreads.h:80) or "none"
    ForkChild_st,       \* state of each systhread
    ForkChild_jt,       \* thread a joiner waits for
    ForkChild_cvW,      \* waiters of condition c (glibc __wrefs references)
    ForkChild_evSt,     \* e->status of each thread's termination event (st_pthreads.h:211)
    ForkChild_evLock,   \* owner of e->lock
    ForkChild_evW,      \* waiters on e->triggered
    ForkChild_pool,     \* owner of pool_mutex (memory.c:672)
    ForkChild_forker,   \* thread that called Unix.fork, or "none"
    ForkChild_ops,      \* workload counter per systhread (bounded by ForkChild_MaxOps)
    \* ---- child ----
    ForkChild_cpc,      \* child program counter
    ForkChild_cTodo,    \* vanished threads whose info block the hook still frees
    ForkChild_cRing,    \* the child's thread ring (Active_thread list)
    ForkChild_cTgt,     \* thread joined by the child
    ForkChild_cY,       \* the child-created thread: "none" | "run" | "done"
    ForkChild_cFin,     \* custom blocks the running finalisation pass still visits
    ForkChild_cFinCur,  \* block whose finaliser is running
    ForkChild_cFinRet,  \* where finalisation returns: "user" (GC) or "exit"
    ForkChild_cFreed,   \* blocks finalised in the child
    ForkChild_cErr      \* ghost error tags

ForkChild_vars == <<ForkChild_holder, ForkChild_st, ForkChild_jt, ForkChild_cvW,
                    ForkChild_evSt, ForkChild_evLock, ForkChild_evW, ForkChild_pool,
                    ForkChild_forker, ForkChild_ops, ForkChild_cpc, ForkChild_cTodo, ForkChild_cRing,
                    ForkChild_cTgt, ForkChild_cY, ForkChild_cFin, ForkChild_cFinCur,
                    ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>
ForkChild_FairVars == <<core_vars, ForkChild_vars>>
ForkChild_parentVars == <<ForkChild_holder, ForkChild_st, ForkChild_jt, ForkChild_cvW,
                          ForkChild_evSt, ForkChild_evLock, ForkChild_evW, ForkChild_pool,
                          ForkChild_forker, ForkChild_ops>>
ForkChild_childVars == <<ForkChild_cpc, ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt,
                         ForkChild_cY, ForkChild_cFin, ForkChild_cFinCur,
                         ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

ForkChild_TypeOK ==
  /\ ForkChild_holder \in ForkChild_Sys \cup {ForkChild_None}
  /\ ForkChild_st \in [ForkChild_Sys -> ForkChild_StSet]
  /\ ForkChild_jt \in [ForkChild_Sys -> ForkChild_Sys \cup {ForkChild_None}]
  /\ ForkChild_cvW \subseteq ForkChild_Sys
  /\ ForkChild_evSt \in [ForkChild_Sys -> BOOLEAN]
  /\ ForkChild_evLock \in [ForkChild_Sys -> ForkChild_Sys \cup {ForkChild_None}]
  /\ ForkChild_evW \in [ForkChild_Sys -> SUBSET ForkChild_Sys]
  /\ ForkChild_pool \in ForkChild_Sys \cup {ForkChild_None}
  /\ ForkChild_forker \in ForkChild_Sys \cup {ForkChild_None}
  /\ ForkChild_ops \in [ForkChild_Sys -> 0..ForkChild_MaxOps]
  /\ ForkChild_cpc \in ForkChild_CpcSet
  /\ ForkChild_cTodo \subseteq ForkChild_Sys
  /\ ForkChild_cRing \subseteq ForkChild_Sys \cup {ForkChild_Y}
  /\ ForkChild_cTgt \in ForkChild_Sys \cup {ForkChild_Y, ForkChild_None}
  /\ ForkChild_cY \in {"none", "run", "done"}
  /\ ForkChild_cFin \subseteq ForkChild_Blocks
  /\ ForkChild_cFinCur \in ForkChild_Blocks \cup {ForkChild_None}
  /\ ForkChild_cFinRet \in {"user", "exit"}
  /\ ForkChild_cFreed \subseteq ForkChild_Blocks
  /\ ForkChild_cErr \subseteq ForkChild_ErrTags

ForkChild_Init ==
  /\ ForkChild_holder = ForkChild_MainSys
  /\ ForkChild_st = [x \in ForkChild_Sys |-> IF x = ForkChild_MainSys THEN "run" ELSE "ready"]
  /\ ForkChild_jt = [x \in ForkChild_Sys |-> ForkChild_None]
  /\ ForkChild_cvW = {}
  /\ ForkChild_evSt = [x \in ForkChild_Sys |-> FALSE]
  /\ ForkChild_evLock = [x \in ForkChild_Sys |-> ForkChild_None]
  /\ ForkChild_evW = [x \in ForkChild_Sys |-> {}]
  /\ ForkChild_pool = ForkChild_None
  /\ ForkChild_forker = ForkChild_None
  /\ ForkChild_ops = [x \in ForkChild_Sys |-> 0]
  /\ ForkChild_cpc = "none"
  /\ ForkChild_cTodo = {}
  /\ ForkChild_cRing = {}
  /\ ForkChild_cTgt = ForkChild_None
  /\ ForkChild_cY = "none"
  /\ ForkChild_cFin = {}
  /\ ForkChild_cFinCur = ForkChild_None
  /\ ForkChild_cFinRet = "user"
  /\ ForkChild_cFreed = {}
  /\ ForkChild_cErr = {}

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
\* x runs OCaml code on domain 0 in the parent before any fork
ForkChild_Runs(x) ==
  /\ ForkChild_forker = ForkChild_None
  /\ ForkChild_holder = x /\ ForkChild_st[x] = "run"
  /\ pc[MainThr] = "run" /\ mact[MainThr] = "none" /\ Free(MainThr)
\* C code of a parent systhread without the master lock
ForkChild_Parent == ForkChild_forker = ForkChild_None
ForkChild_SetSt(x, v) == ForkChild_st' = [ForkChild_st EXCEPT ![x] = v]
\* x starts one more workload operation
ForkChild_Op(x) ==
  /\ ForkChild_ops[x] < ForkChild_MaxOps
  /\ ForkChild_ops' = [ForkChild_ops EXCEPT ![x] = @ + 1]
\* threads that do not exist in the child
ForkChild_Vanished == ForkChild_Sys \ {ForkChild_forker}
\* waiters recorded in the condition variable of a block
ForkChild_Waiters(b) == IF b = "cv" THEN ForkChild_cvW ELSE ForkChild_evW[b]

ForkChild_UCchild == UNCHANGED ForkChild_childVars

(***************************************************************************)
(* Parent: the master lock (st_pthreads.h:127-151)                         *)
(***************************************************************************)
\* st_masterlock_acquire: a waiter takes the free lock
ForkChild_st_masterlock_acquire(x) ==
  /\ ForkChild_Parent /\ ForkChild_holder = ForkChild_None /\ ForkChild_st[x] = "ready"
  /\ ForkChild_holder' = x
  /\ ForkChild_SetSt(x, "run")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_jt, ForkChild_cvW, ForkChild_evSt, ForkChild_evLock,
                 ForkChild_evW, ForkChild_pool, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

\* FAULT (§3.3 systhread preemption): the tick thread's request is honoured
\* at a poll point, Thread.yield (st_stubs.c caml_thread_yield): release
\* and wait again
ForkChild_FaultYield(x) ==
  /\ ForkChild_Runs(x)
  /\ ForkChild_holder' = ForkChild_None
  /\ ForkChild_SetSt(x, "ready")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_jt, ForkChild_cvW, ForkChild_evSt, ForkChild_evLock,
                 ForkChild_evW, ForkChild_pool, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

(***************************************************************************)
(* Parent: Condition.wait / broadcast (sync.c:193-230)                     *)
(***************************************************************************)
\* sync.c:201-202: caml_enter_blocking_section (st_stubs.c:295-302 releases
\* the master lock) then pthread_cond_wait(c, m) (the user mutex m keeps the
\* two together for any signaller)
ForkChild_caml_ml_condition_wait(x) ==
  /\ ForkChild_Runs(x)
  /\ ForkChild_holder' = ForkChild_None
  /\ ForkChild_SetSt(x, "cond_wait")
  /\ ForkChild_cvW' = ForkChild_cvW \cup {x}
  /\ ForkChild_Op(x)
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_jt, ForkChild_evSt, ForkChild_evLock, ForkChild_evW,
                 ForkChild_pool, ForkChild_forker>> /\ ForkChild_UCchild

\* Condition.broadcast: every waiter leaves pthread_cond_wait and goes on
\* to caml_leave_blocking_section (waits for the master lock)
ForkChild_caml_ml_condition_broadcast(x) ==
  /\ ForkChild_Runs(x) /\ ForkChild_cvW # {}
  /\ ForkChild_st' = [y \in ForkChild_Sys |->
                        IF y \in ForkChild_cvW THEN "ready" ELSE ForkChild_st[y]]
  /\ ForkChild_cvW' = {}
  /\ ForkChild_Op(x)
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_jt, ForkChild_evSt, ForkChild_evLock,
                 ForkChild_evW, ForkChild_pool, ForkChild_forker>> /\ ForkChild_UCchild

(***************************************************************************)
(* Parent: Thread.join (caml_thread_join st_stubs.c:984-989 ->            *)
(* caml_threadstatus_wait :1038-1049 -> st_event_wait st_pthreads.h:249-260)*)
(***************************************************************************)
\* caml_threadstatus_wait: caml_enter_blocking_section (master lock
\* released), then st_event_wait locks e->lock (st_pthreads.h:252)
ForkChild_caml_thread_join(x, y) ==
  /\ ForkChild_Runs(x) /\ y # x
  /\ ForkChild_holder' = ForkChild_None
  /\ ForkChild_jt' = [ForkChild_jt EXCEPT ![x] = y]
  /\ ForkChild_SetSt(x, "join_lockwait")
  /\ ForkChild_Op(x)
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_cvW, ForkChild_evSt, ForkChild_evLock, ForkChild_evW,
                 ForkChild_pool, ForkChild_forker>> /\ ForkChild_UCchild

\* pthread_mutex_lock(&e->lock) (st_pthreads.h:252), also the re-lock inside
\* pthread_cond_wait after a wake-up
ForkChild_st_event_wait_Lock(x) ==
  /\ ForkChild_Parent /\ ForkChild_st[x] = "join_lockwait"
  /\ ForkChild_evLock[ForkChild_jt[x]] = ForkChild_None
  /\ ForkChild_evLock' = [ForkChild_evLock EXCEPT ![ForkChild_jt[x]] = x]
  /\ ForkChild_SetSt(x, "join_locked")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_jt, ForkChild_cvW, ForkChild_evSt,
                 ForkChild_evW, ForkChild_pool, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

\* st_pthreads.h:254-258: while (!e->status) pthread_cond_wait; unlock
ForkChild_st_event_wait_Check(x) ==
  /\ ForkChild_Parent /\ ForkChild_st[x] = "join_locked"
  /\ LET y == ForkChild_jt[x] IN
     /\ ForkChild_evLock' = [ForkChild_evLock EXCEPT ![y] = ForkChild_None]
     /\ IF ForkChild_evSt[y]
          THEN \* :258 unlock; caml_leave_blocking_section: wait for the lock
               /\ ForkChild_SetSt(x, "ready")
               /\ ForkChild_jt' = [ForkChild_jt EXCEPT ![x] = ForkChild_None]
               /\ UNCHANGED ForkChild_evW
          ELSE \* :255 pthread_cond_wait releases e->lock and waits
               /\ ForkChild_SetSt(x, "join_wait")
               /\ ForkChild_evW' = [ForkChild_evW EXCEPT ![y] = @ \cup {x}]
               /\ UNCHANGED ForkChild_jt
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_cvW, ForkChild_evSt, ForkChild_pool,
                 ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

(***************************************************************************)
(* Parent: thread termination (caml_thread_start -> thread_detach_from_    *)
(* runtime, st_stubs.c:670-684, :711-729)                                  *)
(***************************************************************************)
\* st_stubs.c:674 caml_threadstatus_terminate -> st_event_trigger
\* (st_pthreads.h:237-247): lock, status = true, unlock, broadcast
ForkChild_st_event_trigger(y) ==
  /\ ForkChild_Runs(y) /\ y # ForkChild_MainSys
  /\ ForkChild_evLock[y] = ForkChild_None
  /\ ForkChild_evSt' = [ForkChild_evSt EXCEPT ![y] = TRUE]
  /\ ForkChild_st' = [z \in ForkChild_Sys |->
                        IF z = y THEN "exiting"
                        ELSE IF z \in ForkChild_evW[y] THEN "join_lockwait"
                        ELSE ForkChild_st[z]]
  /\ ForkChild_evW' = [ForkChild_evW EXCEPT ![y] = {}]
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_jt, ForkChild_cvW, ForkChild_evLock,
                 ForkChild_pool, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

\* st_stubs.c:676-683: thread_destroy_current, thread_remove_and_free
\* (caml_thread_free_info -> caml_stat_free -> pool_mutex when pooled,
\* memory.c:764-777, :697-703), then release the master lock
ForkChild_thread_remove_and_free(y) ==
  /\ ForkChild_Parent /\ ForkChild_st[y] = "exiting" /\ ForkChild_holder = y
  /\ ForkChild_Pooled => ForkChild_pool = ForkChild_None
  /\ ForkChild_holder' = ForkChild_None
  /\ ForkChild_SetSt(y, "done")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_jt, ForkChild_cvW, ForkChild_evSt, ForkChild_evLock,
                 ForkChild_evW, ForkChild_pool, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

(***************************************************************************)
(* Parent: a pool operation in a blocking section (ledger D-28: Sys.readdir *)
(* allocates in its blocking section, sys.c:859-860 -> caml_read_directory*)
(* unix.c:126-130 (caml_stat_strdup); caml_stat_alloc_noexc              *)
(* -> link_pool_block, memory.c:686-694)                                    *)
(***************************************************************************)
ForkChild_link_pool_block_Lock(x) ==
  /\ ForkChild_Pooled /\ ForkChild_Runs(x)
  /\ ForkChild_pool = ForkChild_None
  /\ ForkChild_holder' = ForkChild_None
  /\ ForkChild_pool' = x
  /\ ForkChild_SetSt(x, "pool_op")
  /\ ForkChild_Op(x)
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_jt, ForkChild_cvW, ForkChild_evSt, ForkChild_evLock,
                 ForkChild_evW, ForkChild_forker>> /\ ForkChild_UCchild

\* memory.c:693 caml_plat_unlock(&pool_mutex); leave the blocking section
ForkChild_link_pool_block_Unlock(x) ==
  /\ ForkChild_Parent /\ ForkChild_st[x] = "pool_op"
  /\ ForkChild_pool' = ForkChild_None
  /\ ForkChild_SetSt(x, "ready")
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_jt, ForkChild_cvW, ForkChild_evSt,
                 ForkChild_evLock, ForkChild_evW, ForkChild_forker, ForkChild_ops>> /\ ForkChild_UCchild

(***************************************************************************)
(* FAULT (§3.3 Unix.fork with systhreads): caml_unix_fork (fork.c:36-62)   *)
(* holds the domain lock across fork(); the child keeps only the caller.   *)
(* fork.c:39-42 refuses when caml_domain_is_multicore (domain.c:2193-2197).*)
(* In the child: caml_atfork_child (fork.c:31-34, runtime events, not      *)
(* modelled), then caml_atfork_hook = caml_thread_reinitialize            *)
(* (st_stubs.c:645, :460-513).                                             *)
(***************************************************************************)
ForkChild_FaultFork(x) ==
  /\ ForkChild_Runs(x)
  /\ numRunning = 1 /\ btMsg[MainSlot] = "INIT"
  /\ ForkChild_forker' = x
  /\ ForkChild_cpc' = "hook"
  \* st_stubs.c:478-483: every other thread still in the ring
  /\ ForkChild_cTodo' = {y \in ForkChild_Sys \ {x} : ForkChild_st[y] # "done"}
  /\ ForkChild_cRing' = {x}
  /\ UNCHANGED core_vars
  /\ UNCHANGED <<ForkChild_holder, ForkChild_st, ForkChild_jt, ForkChild_cvW,
                 ForkChild_evSt, ForkChild_evLock, ForkChild_evW, ForkChild_pool,
                 ForkChild_ops>>
  /\ UNCHANGED <<ForkChild_cTgt, ForkChild_cY, ForkChild_cFin, ForkChild_cFinCur,
                 ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

(***************************************************************************)
(* Child process (single thread plus threads it creates)                   *)
(***************************************************************************)
ForkChild_UCparent == UNCHANGED ForkChild_parentVars

\* st_stubs.c:481 caml_thread_free_info(th) (:375-404): caml_stat_free of the
\* info block (and stack, buffers); with the pool, unlink_pool_block locks
\* pool_mutex (memory.c:697-703): blocks for ever if a vanished thread owns it
ForkChild_caml_thread_reinitialize_Free(y) ==
  /\ ForkChild_cpc = "hook" /\ y \in ForkChild_cTodo
  /\ ForkChild_Pooled => ForkChild_pool = ForkChild_None
  /\ ForkChild_cTodo' = ForkChild_cTodo \ {y}
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cpc, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFin, ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed,
                 ForkChild_cErr>>

\* st_stubs.c:484-512: ring = {forker}; caml_reset_domain_lock and acquire;
\* master lock re-initialised (busy); Tick_thread_running = 0; channel
\* mutexes re-initialised. Nothing else is reset: pool_mutex, the condition
\* variables and the event mutexes keep the parent's contents.
ForkChild_caml_thread_reinitialize_Reinit ==
  /\ ForkChild_cpc = "hook" /\ ForkChild_cTodo = {}
  /\ ForkChild_cpc' = "user"
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFin, ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed,
                 ForkChild_cErr>>

\* A GC in the child finalises an unreachable custom block (shared_heap.c
\* pool_sweep -> custom finaliser): condition c unless the forker keeps it;
\* the termination event of a vanished thread whose descriptor only the
\* vanished threads referenced (ledger D-26)
ForkChild_GcFinalise(b) ==
  /\ ForkChild_cpc = "user" /\ b \notin ForkChild_cFreed
  /\ IF b = "cv" THEN ~ForkChild_ForkerKeepsCv
                 ELSE b \in ForkChild_Vanished /\ ForkChild_cTgt # b
  /\ ForkChild_cpc' = "fin"
  /\ ForkChild_cFinCur' = b
  /\ ForkChild_cFinRet' = "user"
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFin, ForkChild_cFreed, ForkChild_cErr>>

\* caml_condition_finalize (sync.c:153-156) -> sync_condvar_destroy
\* (sync_posix.h:96-101) or caml_threadstatus_finalize (st_stubs.c:995-998)
\* -> st_event_destroy (st_pthreads.h:228-235): pthread_cond_destroy.
\* glibc 2.43 futex-waits while __wrefs is non-zero: a waiter blocked at the
\* fork left its reference in the child's copy, so the step is enabled only
\* without recorded waiters.
ForkChild_pthread_cond_destroy ==
  /\ ForkChild_cpc \in {"fin", "exit_fin"} /\ ForkChild_cFinCur # ForkChild_None
  /\ ForkChild_Waiters(ForkChild_cFinCur) = {}
  /\ ForkChild_cFreed' = ForkChild_cFreed \cup {ForkChild_cFinCur}
  /\ ForkChild_cFinCur' = ForkChild_None
  /\ ForkChild_cpc' = IF ForkChild_cpc = "fin" THEN "user" ELSE "exit_fin"
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFin, ForkChild_cFinRet, ForkChild_cErr>>

\* Thread.join y in the child (st_stubs.c:984-989 -> :1038-1049 -> st_event_wait)
ForkChild_ChildJoin(y) ==
  /\ ForkChild_cpc = "user"
  /\ \/ y \in ForkChild_Sys \ {ForkChild_forker}   \* a thread of the parent (D-27)
     \/ y = ForkChild_Y /\ ForkChild_cY # "none"     \* a thread the child created
  /\ ForkChild_cpc' = "join"
  /\ ForkChild_cTgt' = y
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cY, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* status of the event of a thread in the child
ForkChild_EvStatus(y) == IF y = ForkChild_Y THEN ForkChild_cY = "done" ELSE ForkChild_evSt[y]
ForkChild_EvLocked(y) == IF y = ForkChild_Y THEN FALSE ELSE ForkChild_evLock[y] # ForkChild_None

\* st_pthreads.h:252 pthread_mutex_lock(&e->lock): blocks for ever if a
\* vanished joiner held it at the fork; :254-258 status test
ForkChild_ChildJoin_Lock ==
  /\ ForkChild_cpc = "join" /\ ~ForkChild_EvLocked(ForkChild_cTgt)
  /\ IF ForkChild_EvStatus(ForkChild_cTgt)
       THEN /\ ForkChild_cpc' = "user"                    \* :258 unlock, return
            /\ ForkChild_cTgt' = ForkChild_None
       ELSE /\ ForkChild_cpc' = "join_wait"               \* :255 cond wait
            /\ UNCHANGED ForkChild_cTgt
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cY, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* woken by st_event_trigger's broadcast; only a thread of the child can
\* trigger (caml_threadstatus_terminate, st_stubs.c:540, :674)
ForkChild_ChildJoin_Wake ==
  /\ ForkChild_cpc = "join_wait" /\ ForkChild_EvStatus(ForkChild_cTgt)
  /\ ForkChild_cpc' = "user"
  /\ ForkChild_cTgt' = ForkChild_None
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cY, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* Thread.create in the child (caml_thread_new, st_stubs.c:795-): the
\* tick thread is created again (st_stubs.c:501-503)
ForkChild_ChildThreadCreate ==
  /\ ForkChild_cpc = "user" /\ ForkChild_cY = "none"
  /\ ForkChild_cY' = "run"
  /\ ForkChild_cRing' = ForkChild_cRing \cup {ForkChild_Y}
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cpc, ForkChild_cTodo, ForkChild_cTgt, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* the child-created thread's function returns: thread_detach_from_runtime
\* (st_stubs.c:670-684). It runs when the forker is in a blocking section
\* (join) or at a switch. If the forker has already returned
\* (ForkerReturns), the ring is {Y}: the same singleton removal (:446) and,
\* as the last thread of the process, exit(0) without OCaml at_exit
\* (caml_thread_start returns, :726-727); the child is gone (huntC fix:
\* the child process used to go on running with an empty ring).
ForkChild_ChildThreadExit ==
  /\ ForkChild_cY = "run" /\ ForkChild_cpc \in {"user", "join", "join_wait"}
  /\ ForkChild_cY' = "done"
  /\ ForkChild_cRing' = ForkChild_cRing \ {ForkChild_Y}
  /\ IF ForkChild_cRing = {ForkChild_Y}
       THEN /\ ForkChild_cpc' = "exited"
            /\ ForkChild_cErr' = ForkChild_cErr
                   \cup {"ring_singleton_remove", "exit_without_at_exit"}
       ELSE UNCHANGED <<ForkChild_cpc, ForkChild_cErr>>
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cTgt, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed>>

\* The forking thread was created by Thread.create and its function returns
\* in the child (caml_thread_start, st_stubs.c:726-727):
\* thread_detach_from_runtime -> thread_remove_and_free (st_stubs.c:441-455).
\* With a one-element ring CAMLassert(th->next != th) (:446) fails; in the
\* release runtime the info block and the current stack are freed, the
\* master lock released, and the start routine returns: the last thread of
\* the process, so glibc calls exit(0) without OCaml at_exit (ledger D-29).
ForkChild_ForkerReturns ==
  /\ ForkChild_cpc = "user" /\ ForkChild_forker # ForkChild_MainSys
  /\ LET single == ForkChild_cRing = {ForkChild_forker}
         last == ForkChild_cY # "run"
     IN /\ ForkChild_cErr' = ForkChild_cErr
                             \cup (IF single THEN {"ring_singleton_remove"} ELSE {})
                             \cup (IF last THEN {"exit_without_at_exit"} ELSE {})
        /\ ForkChild_cpc' = IF last THEN "exited" ELSE "user"
  /\ ForkChild_cRing' = ForkChild_cRing \ {ForkChild_forker}
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cTgt, ForkChild_cY, ForkChild_cFin,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed>>

\* Stdlib.exit in the child: at_exit functions run, caml_do_exit
\* (sys.c:136-213). With cleanup (pooled), caml_shutdown ->
\* caml_domain_terminate(true) -> caml_finalise_heap finalises every custom
\* block, reachable or not (domain.c:2405-2410, shared_heap.c:810-838).
ForkChild_ChildExit ==
  /\ ForkChild_cpc = "user" /\ ForkChild_forker \in ForkChild_cRing
  /\ IF ForkChild_Pooled
       THEN /\ ForkChild_cpc' = "exit_fin"
            /\ ForkChild_cFin' = ForkChild_Blocks \ ForkChild_cFreed
       ELSE /\ ForkChild_cpc' = "exited"
            /\ UNCHANGED ForkChild_cFin
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* shared_heap.c:822-825: the next custom block's finaliser starts
ForkChild_caml_finalise_heap_Next(b) ==
  /\ ForkChild_cpc = "exit_fin" /\ ForkChild_cFinCur = ForkChild_None
  /\ b \in ForkChild_cFin
  /\ ForkChild_cFin' = ForkChild_cFin \ {b}
  /\ ForkChild_cFinCur' = b
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cpc, ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt,
                 ForkChild_cY, ForkChild_cFinRet, ForkChild_cFreed, ForkChild_cErr>>

\* every block finalised: the rest of caml_shutdown and libc exit
ForkChild_caml_finalise_heap_Done ==
  /\ ForkChild_cpc = "exit_fin" /\ ForkChild_cFinCur = ForkChild_None
  /\ ForkChild_cFin = {}
  /\ ForkChild_cpc' = "exited"
  /\ UNCHANGED core_vars /\ ForkChild_UCparent
  /\ UNCHANGED <<ForkChild_cTodo, ForkChild_cRing, ForkChild_cTgt, ForkChild_cY,
                 ForkChild_cFin, ForkChild_cFinCur, ForkChild_cFinRet, ForkChild_cFreed,
                 ForkChild_cErr>>

(***************************************************************************)
(* Next-state relation                                                     *)
(***************************************************************************)
ForkChild_ParentStep(x) ==
  \/ ForkChild_st_masterlock_acquire(x)
  \/ ForkChild_caml_ml_condition_wait(x)
  \/ ForkChild_caml_ml_condition_broadcast(x)
  \/ \E y \in ForkChild_Sys : ForkChild_caml_thread_join(x, y)
  \/ ForkChild_st_event_wait_Lock(x) \/ ForkChild_st_event_wait_Check(x)
  \/ ForkChild_st_event_trigger(x) \/ ForkChild_thread_remove_and_free(x)
  \/ ForkChild_link_pool_block_Lock(x) \/ ForkChild_link_pool_block_Unlock(x)

\* the forking thread's steps in the child
ForkChild_ChildStep ==
  \/ \E y \in ForkChild_Sys : ForkChild_caml_thread_reinitialize_Free(y)
  \/ ForkChild_caml_thread_reinitialize_Reinit
  \/ \E b \in ForkChild_Blocks : ForkChild_GcFinalise(b)
  \/ ForkChild_pthread_cond_destroy
  \/ \E y \in ForkChild_Sys \cup {ForkChild_Y} : ForkChild_ChildJoin(y)
  \/ ForkChild_ChildJoin_Lock \/ ForkChild_ChildJoin_Wake
  \/ ForkChild_ChildThreadCreate
  \/ ForkChild_ForkerReturns
  \/ ForkChild_ChildExit
  \/ \E b \in ForkChild_Blocks : ForkChild_caml_finalise_heap_Next(b)
  \/ ForkChild_caml_finalise_heap_Done

ForkChild_Next ==
  \/ \E x \in ForkChild_Sys : ForkChild_ParentStep(x)
  \/ ForkChild_ChildStep
  \/ ForkChild_ChildThreadExit

ForkChild_Fault ==
  \/ \E x \in ForkChild_Sys : ForkChild_FaultFork(x)
  \/ \E x \in ForkChild_Sys : ForkChild_FaultYield(x)

(***************************************************************************)
(* Fairness (for ChildJoinOrDestroyTerminates). The child has one thread   *)
(* after the hook (st_stubs.c:478-485), plus the thread it creates; the    *)
(* OS scheduler runs a runnable thread, and the created thread gets the    *)
(* master lock whenever the forker blocks (caml_threadstatus_wait enters a *)
(* blocking section, st_stubs.c:1044-1046, which releases the master lock, *)
(* st_stubs.c:295-302, st_pthreads.h:142-151). The parent needs none.      *)
(***************************************************************************)
ForkChild_Fairness ==
  /\ WF_ForkChild_FairVars(ForkChild_ChildStep)
  /\ WF_ForkChild_FairVars(ForkChild_ChildThreadExit)

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
\* Structural: the master lock has one owner and it is the running thread
ForkChild_MasterLockConsistent ==
  \A x \in ForkChild_Sys :
    (ForkChild_st[x] \in {"run", "exiting"}) <=> (ForkChild_holder = x)
\* Structural: an event lock is held only by a joiner of that thread
ForkChild_EventLockConsistent ==
  \A y \in ForkChild_Sys : ForkChild_evLock[y] # ForkChild_None =>
     ForkChild_st[ForkChild_evLock[y]] = "join_locked" /\ ForkChild_jt[ForkChild_evLock[y]] = y
\* Structural: never fork with more than one domain (brief §3.4)
ForkChild_SingleDomainFork ==
  ForkChild_forker # ForkChild_None => \A t \in Thr \ {MainThr} : pc[t] = "unborn"

\* D-28 (MC-10): the fork hook never locks pool_mutex owned by a thread
\* that does not exist in the child
ForkChild_NoPoolLockVanished ==
  ~(ForkChild_cpc = "hook" /\ ForkChild_cTodo # {} /\ ForkChild_Pooled
    /\ ForkChild_pool \in ForkChild_Vanished)

\* D-26 (MC-10): no custom finaliser in the child destroys a condition
\* variable that still records a waiter (only vanished threads can be)
ForkChild_NoDestroyWithStaleWaiter ==
  ~(ForkChild_cpc \in {"fin", "exit_fin"} /\ ForkChild_cFinCur # ForkChild_None
    /\ ForkChild_Waiters(ForkChild_cFinCur) # {})

\* D-26, exit-time variant only (c=1: caml_finalise_heap finalises every
\* custom block, reachable or not)
ForkChild_NoExitDestroyWithStaleWaiter ==
  ~(ForkChild_cpc = "exit_fin" /\ ForkChild_cFinCur # ForkChild_None
    /\ ForkChild_Waiters(ForkChild_cFinCur) # {})

\* D-27 (MC-10): the child never waits on the event of a thread that does
\* not exist in it (never triggered) or on an event mutex a vanished
\* thread holds
ForkChild_NoJoinVanished ==
  ~(ForkChild_cpc \in {"join", "join_wait"} /\ ForkChild_cTgt \in ForkChild_Vanished
    /\ (~ForkChild_evSt[ForkChild_cTgt] \/ ForkChild_evLock[ForkChild_cTgt] # ForkChild_None))

\* D-29: thread_remove_and_free is never called on a one-element ring
\* (st_stubs.c:443-446)
ForkChild_RingNotSingletonOnRemove == "ring_singleton_remove" \notin ForkChild_cErr

\* D-29: the child never ends through the last thread returning, which
\* skips OCaml at_exit (buffered output lost, status 0)
ForkChild_ExitRunsAtExit == "exit_without_at_exit" \notin ForkChild_cErr

(***************************************************************************)
(* Liveness                                                                *)
(***************************************************************************)
ForkChild_InDestroy == ForkChild_cpc \in {"fin", "exit_fin"} /\ ForkChild_cFinCur # ForkChild_None
ForkChild_InJoinOwn == ForkChild_cpc \in {"join", "join_wait"} /\ ForkChild_cTgt = ForkChild_Y
ForkChild_InJoinVanished ==
  ForkChild_cpc \in {"join", "join_wait"} /\ ForkChild_cTgt \in ForkChild_Sys

\* D-26: every finaliser started in the child returns
ForkChild_DestroyTerminates == ForkChild_InDestroy ~> ~ForkChild_InDestroy
\* Thread.join of a thread the child created returns (expected to hold)
ForkChild_JoinOwnTerminates == ForkChild_InJoinOwn ~> ~ForkChild_InJoinOwn
\* Brief §5 ChildJoinOrDestroyTerminates: both of the above
ForkChild_ChildJoinOrDestroyTerminates ==
  ForkChild_DestroyTerminates /\ ForkChild_JoinOwnTerminates
\* D-27 (outside the brief property's premise: the thread has no
\* counterpart in the child)
ForkChild_JoinVanishedTerminates == ForkChild_InJoinVanished ~> ~ForkChild_InJoinVanished
\* D-28: the fork hook returns
ForkChild_HookTerminates == (ForkChild_cpc = "hook") ~> (ForkChild_cpc # "hook")

\* Premise reachability (vacuity checks): each must be violated
ForkChild_NeverInDestroy == ~ForkChild_InDestroy
ForkChild_NeverInJoinOwn == ~ForkChild_InJoinOwn
ForkChild_NeverInJoinVanished == ~ForkChild_InJoinVanished
ForkChild_NeverInHook == ForkChild_cpc # "hook"
=============================================================================
