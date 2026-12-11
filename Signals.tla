------------------------------- MODULE Signals -------------------------------
(***************************************************************************)
(* Scenario 8 (ledger D-18..D-22, brief §6.1 MC-8, §5                      *)
(* SignalEventuallyHandled): signal delivery and pending-action re-arming. *)
(*                                                                         *)
(* State: the recorded-signal bit vector caml_pending_signals              *)
(* (signals.c:56), the per-domain young_limit trigger (domain.c:396-404,   *)
(* :2035-2067) and action_pending flag (signals.c:333-336), per-thread     *)
(* signal masks, the kernel disposition (sigaction) and the OCaml closure  *)
(* table caml_signal_handlers (signals.c:227-233), the per-domain          *)
(* finaliser queue flags (finalise.c:145-178), and one pipe-backed         *)
(* in_channel (io.c:89-105, :391-412).                                     *)
(*                                                                         *)
(* A thread runs one Signals activity at a time (mact[t] = "Signals:busy") *)
(* and keeps its C/OCaml call stack in Signals_stk[t]: a bounded sequence  *)
(* of frames, one per modelled function. Frame kinds:                      *)
(*   alloc  caml_alloc_small_dispatch from OCaml (minor_gc.c:1047-1081)    *)
(*   dpa    caml_do_pending_actions_res (signals.c:349-391)                *)
(*   pps    caml_process_pending_signals_res (signals.c:71-116) with       *)
(*          caml_execute_signal_res inlined (signals.c:237-256)            *)
(*   H      the OCaml signal handler's code                                *)
(*   fdc    caml_final_do_calls_res (finalise.c:145-178), finaliser inlined *)
(*   raise  caml_raise (fail_nat.c:60-90)                                  *)
(*   ebs    caml_enter_blocking_section (signals.c:173-193)                *)
(*   blk    a blocking call: ebs, the system call, leave (signals.c:200-225)*)
(*   spm    caml_unix_sigprocmask (otherlibs/unix/signals.c:55-70)         *)
(*   inst   caml_install_signal_handler, Signal_handle (signals.c:736-789) *)
(*   ic     caml_ml_input_char (io.c:982-992)                              *)
(*   rf     caml_refill (io.c:391-407) with check_pending (io.c:120-134)   *)
(*          and caml_read_fd (unix.c:90-97)                                *)
(* Signal arrival (§3.3) and raising callbacks (§3.3 asynchronous          *)
(* exception at a poll point) are faults; the C signal handler only        *)
(* records (signals.c:693-703 -> :96-111).                                 *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    Signals_NSig,          \* number of modelled signals; Sig = 1..NSig, scan order
                           \* = bit order (signals.c:88-112)
    Signals_InitHandled,   \* signals whose OCaml handler (Signal_handle) was installed
                           \* before the modelled window; the others are default-ignored
                           \* (SIGCHLD, SIGURG, SIGWINCH) with Val_unit in the table
    Signals_Ops,           \* workload: subset of {"blocking","sigprocmask","install",
                           \* "input","finalise"} (APIs the program calls)
    Signals_MaxDepth       \* bound on the frame stack (nesting of handlers and polls)

Signals_Sig == 1..Signals_NSig
ASSUME Signals_NSig \in Nat \ {0}
ASSUME Signals_InitHandled \subseteq Signals_Sig
ASSUME Signals_Ops \subseteq {"blocking", "sigprocmask", "install", "input", "finalise"}
ASSUME Signals_MaxDepth \in Nat \ {0}

VARIABLES
    Signals_pend,        \* caml_pending_signals (signals.c:56): recorded, not yet processed
    Signals_kpend,       \* kernel-pending: arrived while blocked on every thread
    Signals_armed,       \* per slot: young_limit = CAML_UINTNAT_MAX set by a signal
                         \* (interrupt_domain domain.c:396-399 from :1990-2005)
    Signals_actP,        \* per slot: Caml_state->action_pending (signals.c:333-336)
    Signals_mask,        \* per thread: blocked signals (pthread_sigmask)
    Signals_disp,        \* per signal: kernel disposition, "dfl" or "handle" (sigaction)
    Signals_closure,     \* per signal: Field(caml_signal_handlers, sig): "unit" or "f"
    Signals_stk,         \* per thread: frame stack of the current activity
    Signals_unw,         \* per thread: an OCaml exception is unwinding C frames
    Signals_eintr,       \* per thread: a signal interrupted its blocked read()
    Signals_lastChan,    \* per thread: last_channel_locked = the channel (io.c:87)
    Signals_finPending,  \* per slot: finalisers in final_info->todo (finalise.c:152)
    Signals_finRunning,  \* per slot: running_finalisation_function (finalise.c:151)
    Signals_chanOwner,   \* owner of the channel mutex (io.c:91)
    Signals_buf,         \* channel buffer: unconsumed bytes, max - curr
    Signals_pipe,        \* bytes written to the pipe, not yet read
    Signals_lost,        \* ghost: buffered bytes discarded by io.c:403-405
    Signals_installOwner,\* owner of signal_install_mutex (signals.c:58)
    Signals_badCall,     \* ghost: caml_callback_res on Val_unit (signals.c:248-250)
    Signals_dropped,     \* ghost: caml_raise replaced its exception (fail_nat.c:68-72)
    Signals_maskLost     \* ghost: sigprocmask raised after changing the mask

Signals_vars == <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                  Signals_disp, Signals_closure, Signals_stk, Signals_unw, Signals_eintr,
                  Signals_lastChan, Signals_finPending, Signals_finRunning,
                  Signals_chanOwner, Signals_buf, Signals_pipe, Signals_lost,
                  Signals_installOwner, Signals_badCall, Signals_dropped,
                  Signals_maskLost>>
Signals_FairVars == <<core_vars, Signals_vars>>

\* unchanged-groups
UC_sigstate == UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP,
                           Signals_mask, Signals_disp, Signals_closure>>
UC_sigthr == UNCHANGED <<Signals_unw, Signals_eintr, Signals_lastChan>>
UC_fin == UNCHANGED <<Signals_finPending, Signals_finRunning>>
UC_chan == UNCHANGED <<Signals_chanOwner, Signals_buf, Signals_pipe, Signals_lost>>
UC_ghost == UNCHANGED <<Signals_installOwner, Signals_badCall, Signals_dropped,
                        Signals_maskLost>>

Signals_FNames == {"alloc", "dpa", "pps", "H", "fdc", "raise", "ebs", "blk", "spm",
                   "inst", "ic", "rf"}
Signals_Frame ==
  [f : Signals_FNames, pc : STRING, set : SUBSET Signals_Sig, cs : SUBSET Signals_Sig,
   cur : Nat, saved : SUBSET Signals_Sig, sig : Nat, res : {"ok", "exn"}, n : Nat,
   chg : BOOLEAN]

NF(f, l) == [f |-> f, pc |-> l, set |-> {}, cs |-> {}, cur |-> 0, saved |-> {},
             sig |-> 0, res |-> "ok", n |-> 0, chg |-> FALSE]

Signals_TypeOK ==
  /\ Signals_pend \subseteq Signals_Sig
  /\ Signals_kpend \subseteq Signals_Sig
  /\ Signals_armed \in [Slot -> BOOLEAN]
  /\ Signals_actP \in [Slot -> BOOLEAN]
  /\ Signals_mask \in [Thr -> SUBSET Signals_Sig]
  /\ Signals_disp \in [Signals_Sig -> {"dfl", "handle"}]
  /\ Signals_closure \in [Signals_Sig -> {"unit", "f"}]
  /\ Signals_stk \in [Thr -> Seq(Signals_Frame)]
  /\ Signals_unw \in [Thr -> BOOLEAN]
  /\ Signals_eintr \in [Thr -> BOOLEAN]
  /\ Signals_lastChan \in [Thr -> BOOLEAN]
  /\ Signals_finPending \in [Slot -> Nat]
  /\ Signals_finRunning \in [Slot -> BOOLEAN]
  /\ Signals_chanOwner \in Thr \cup {NoThr}
  /\ Signals_buf \in Nat /\ Signals_pipe \in Nat /\ Signals_lost \in Nat
  /\ Signals_installOwner \in Thr \cup {NoThr}
  /\ Signals_badCall \in BOOLEAN /\ Signals_dropped \in BOOLEAN
  /\ Signals_maskLost \in BOOLEAN

Signals_Init ==
  /\ Signals_pend = {}
  /\ Signals_kpend = {}
  /\ Signals_armed = [s \in Slot |-> FALSE]
  \* action_pending is set when a domain is created (domain.c:762 ->
  \* caml_reset_young_limit -> domain.c:3025), but every collected trace
  \* shows it clear at the program's first Signals step (observation; the
  \* start-up code that clears it is not identified; only
  \* caml_do_pending_actions_res clears it, signals.c:362).
  /\ Signals_actP = [s \in Slot |-> FALSE]
  /\ Signals_mask = [t \in Thr |-> {}]
  /\ Signals_disp = [g \in Signals_Sig |-> IF g \in Signals_InitHandled THEN "handle" ELSE "dfl"]
  /\ Signals_closure = [g \in Signals_Sig |-> IF g \in Signals_InitHandled THEN "f" ELSE "unit"]
  /\ Signals_stk = [t \in Thr |-> <<>>]
  /\ Signals_unw = [t \in Thr |-> FALSE]
  /\ Signals_eintr = [t \in Thr |-> FALSE]
  /\ Signals_lastChan = [t \in Thr |-> FALSE]
  /\ Signals_finPending = [s \in Slot |-> 0]
  /\ Signals_finRunning = [s \in Slot |-> FALSE]
  /\ Signals_chanOwner = NoThr
  /\ Signals_buf = 0 /\ Signals_pipe = 0 /\ Signals_lost = 0
  /\ Signals_installOwner = NoThr
  /\ Signals_badCall = FALSE /\ Signals_dropped = FALSE /\ Signals_maskLost = FALSE

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
Busy == "Signals:busy"
Depth(t) == Len(Signals_stk[t])
Top(t) == Signals_stk[t][Depth(t)]
At2(t, f, l) == Depth(t) > 0 /\ Top(t).f = f /\ Top(t).pc = l /\ ~Signals_unw[t]
Room(t, k) == Depth(t) + k <= Signals_MaxDepth

\* young_limit = CAML_UINTNAT_MAX: set by a recorded signal, or by an STW
\* interrupt (interrupt_domain writes the same word, domain.c:396-399)
YL(s) == Signals_armed[s] \/ pending[s]
\* check_pending_actions (signals.c:338-341): Caml_check_gc_interrupt ||
\* action_pending
CheckPending(s) == YL(s) \/ Signals_actP[s]

SetTopS(t, fr) == LET st == Signals_stk[t] IN
  Signals_stk' = [Signals_stk EXCEPT ![t] = [st EXCEPT ![Len(st)] = fr]]
\* replace the top frame by [fr] and call [callee]
CallS(t, fr, callee) == LET st == Signals_stk[t] IN
  Signals_stk' = [Signals_stk EXCEPT ![t] = Append([st EXCEPT ![Len(st)] = fr], callee)]
\* pop the top frame, handing result [r] to the caller frame
RetS(t, r) == LET st == Signals_stk[t] IN
  Signals_stk' = [Signals_stk EXCEPT ![t] =
                    IF Len(st) = 1 THEN <<>>
                    ELSE [SubSeq(st, 1, Len(st) - 1) EXCEPT ![Len(st) - 1].res = r]]
\* Core frame for a return: the activity ends when the last frame returns
RetCore(t) == IF Depth(t) = 1 THEN Core_SetActFrame(t, "none") ELSE UNCHANGED core_vars
RetAct(t) == IF Depth(t) = 1 THEN "none" ELSE Busy
Return(t, r) == RetS(t, r) /\ RetCore(t)

\* Next set bit at or after [from] in [cs] that is not blocked in [set]
\* (signals.c:92-98)
NextBit(cs, set, from) ==
  LET c == {j \in cs \ set : j >= from} IN
  IF c = {} THEN 0 ELSE CHOOSE j \in c : \A i \in c : j <= i

\* OS threads that exist (may receive a signal)
LiveThr == {t \in Thr : pc[t] \notin {"unborn", "gone"}}

\* Kernel: unblocking pending signals delivers them before pthread_sigmask
\* returns; handle_signal -> caml_record_signal (signals.c:96-111 via :693-703)
DeliverOnUnmask(t, newMask) ==
  LET un == {g \in Signals_kpend : g \notin newMask}
      rec == {g \in un : Signals_disp[g] = "handle"}
  IN /\ Signals_kpend' = Signals_kpend \ un
     /\ Signals_pend' = Signals_pend \cup rec
     /\ Signals_armed' = IF rec # {} THEN [s \in Slot |-> TRUE] ELSE Signals_armed

\* caml_leave_blocking_section tail (signals.c:221-222)
LeaveCheck(s) ==
  Signals_actP' = IF Signals_pend # {} THEN [Signals_actP EXCEPT ![s] = TRUE]
                  ELSE Signals_actP

\* caml_reset_young_limit (domain.c:2994-3027): young_limit := trigger by an
\* atomic exchange, then re-interrupted (:3013-3017) for a queued STW
\* interrupt (pending, Core's) or for requested GC work (requested_minor_gc,
\* requested_major_slice, a major-slice epoch behind): Signals has no state
\* for the GC requests, so the re-arm is a choice [r]; action_pending := 1
\* (:3025, caml_set_action_pending)
ResetYL(s, r) ==
  /\ Signals_armed' = [Signals_armed EXCEPT ![s] = r]
  /\ Signals_actP' = [Signals_actP EXCEPT ![s] = TRUE]

\* Re-arm on the way from C into OCaml code when action_pending is set:
\* caml_callback_res -> caml_callback_exn -> caml_update_young_limit_after_c_call
\* (callback.c:198/:206, domain.c:3041-3044) and the return of a
\* non-noalloc external through caml_c_call (RET_FROM_C_CALL, amd64.S:736-742).
\* [ap] is action_pending at that point.
ReArm(s, ap) == Signals_armed' = [Signals_armed EXCEPT ![s] = @ \/ ap]

(***************************************************************************)
(* Workload starters (thread at plain OCaml code, domain lock held)        *)
(***************************************************************************)
Idle(t) == pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ Depth(t) = 0

\* OCaml code polls: an allocation or a compiler-inserted poll point finds
\* young_limit = MAX (asmcomp/polling.ml; caml_call_gc amd64.S:626-642 ->
\* caml_garbage_collection signals_nat.c:42-89 -> caml_alloc_small_dispatch
\* minor_gc.c:1059-1062 CAML_FROM_CAML -> caml_do_pending_actions_res).
\* Guard YL: young_limit = MAX, armed (a signal, a callback/C-call re-arm,
\* a GC request) or an STW interrupt (MI-signals-5: the poll runs every
\* delayable action whatever set the trigger). (When the trigger is only an
\* STW interrupt and no delayable action is pending, Core's
\* caml_handle_gc_interrupt is the abstract form of the same poll.)
Signals_caml_alloc_small_dispatch(t) ==
  /\ Idle(t) /\ YL(S(t)) /\ Room(t, 2)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = <<NF("alloc", "a_after"), NF("dpa", "d_gc")>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* MI-signals-5: an OCaml allocation reaches the minor-heap trigger
\* (young_ptr < young_trigger: half or all of the arena used, minor_gc.c:
\* caml_alloc_small_dispatch, domain.c:3083-3100 caml_poll_gc_work) with
\* young_limit not armed: caml_garbage_collection (signals_nat.c) calls
\* caml_alloc_small_dispatch(.., CAML_FROM_CAML ..), which runs the full
\* caml_do_pending_actions_res (minor_gc.c:1059-1062) whatever set the
\* trigger. Not fair: an OCaml loop that does not allocate never reaches
\* the trigger (its polls compare young_ptr with young_limit,
\* asmcomp/polling.ml:37-46, amd64.S:675-707).
Signals_GcPoll(t) ==
  /\ Idle(t) /\ Room(t, 2)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = <<NF("alloc", "a_after"), NF("dpa", "d_gc")>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* A blocking call (e.g. Domain.join's Condition.wait, domain.ml:291-296;
\* Unix.sleep) through caml_enter_blocking_section
Signals_BlockingCall(t) ==
  /\ "blocking" \in Signals_Ops /\ Idle(t) /\ Room(t, 2)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = <<NF("blk", "k_sys"), NF("ebs", "b_check")>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* Unix.sigprocmask / Thread.sigmask (thread.ml:93) with the resulting mask
\* [m] (SIG_SETMASK form; SIG_BLOCK/SIG_UNBLOCK give some [m])
Signals_caml_unix_sigprocmask(t, m) ==
  /\ "sigprocmask" \in Signals_Ops /\ Idle(t) /\ Room(t, 2)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] =
                       <<[NF("spm", "m_mask") EXCEPT !.set = m], NF("ebs", "b_check")>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* Sys.signal g (Signal_handle f) -> caml_install_signal_handler
Signals_caml_install_signal_handler(t, g) ==
  /\ "install" \in Signals_Ops /\ Idle(t) /\ Room(t, 1)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = <<[NF("inst", "i_try") EXCEPT !.sig = g]>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* input_char ic -> caml_ml_input_char (io.c:982-992)
Signals_caml_ml_input_char(t) ==
  /\ "input" \in Signals_Ops /\ Idle(t) /\ Room(t, 1)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = <<NF("ic", "c_try")>>]
  /\ Core_SetActFrame(t, Busy)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* Environment                                                             *)
(***************************************************************************)
\* The GC of domain s moves a finalisable value to the todo list and sets
\* action_pending (finalise.c:52-78, :234-260; no young_limit arming).
\* Abstract: the GC itself is MajorGC/MinorGC's.
Signals_final_update(s) ==
  /\ "finalise" \in Signals_Ops
  /\ \E t \in Thr : S(t) = s /\ pc[t] = "run"
  /\ Signals_finPending' = [Signals_finPending EXCEPT ![s] = @ + 1]
  /\ Signals_actP' = [Signals_actP EXCEPT ![s] = TRUE]
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure, Signals_stk, Signals_finRunning>>
  /\ UC_sigthr /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* MI-signals-6: caml_reset_young_limit run for slot s by STW code, by
\* whichever thread serves the section: the minor collection's epilogue
\* for every participant (minor_gc.c:1506, in the minor callback, also the
\* minor part of a major-cycle section), and stw_handler's trailing
\* caml_poll_gc_work (domain.c:2546 -> :3156) after every section the slot
\* served as a non-leader (Core spc "h_poll"). It disarms a signal's
\* young_limit and sets action_pending. Mandatory once per participant of a
\* minor section and once per trailing poll (Core duties "Signals" in
\* CbDuties["minor"] and HPollDuty). In a finish_cycle section the number of
\* minor collections varies (the fmc minor, the cycle-end minor,
\* major_gc.c:2044), so there it stays an optional step.
Signals_GcResetYoungLimit(s) ==
  /\ \/ spc[s] \in {"s_cb", "h_cb"} /\ stwKind = "minor" /\ Core_CbDutyDone(s, "Signals")
     \/ spc[s] \in {"s_cb", "h_cb"} /\ stwKind \in ScanKinds \ {"minor"}
        /\ UNCHANGED core_vars
     \/ spc[s] = "h_poll" /\ Core_HPollDutyDone(s, "Signals")
  /\ \E r \in BOOLEAN : ResetYL(s, r)
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_mask, Signals_disp, Signals_closure,
                 Signals_stk>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* The same reset when slot s's section is served from Core's abstract
\* OCaml poll (caml_handle_gc_interrupt / an allocation's minor_once at
\* plain OCaml code: the holder's activity is "none" or "minor_once", or
\* make_finished's allocation). That poll is caml_do_pending_actions_res
\* with nothing delayable pending: after the section it clears
\* action_pending again (signals.c:362) and runs nothing, so the reset and
\* the clear together leave Signals' state as it was (the harness does not
\* trace that poll's reset, MI-signals-5/6). Discharges the duty only.
Signals_QuietPollCtx(s) ==
  /\ dlock[s] \in Thr
  /\ \/ pc[dlock[s]] = "run" /\ mact[dlock[s]] \in {"none", "minor_once"}
     \/ pc[dlock[s]] = "sat_make_finished"
Signals_GcResetYoungLimit_Quiet(s) ==
  /\ Signals_QuietPollCtx(s)
  /\ \/ spc[s] \in {"s_cb", "h_cb"} /\ stwKind = "minor" /\ Core_CbDutyDone(s, "Signals")
     \/ spc[s] = "h_poll" /\ Core_HPollDutyDone(s, "Signals")
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED Signals_stk

\* Another process writes one byte into the pipe behind the channel
Signals_PipeWrite ==
  /\ "input" \in Signals_Ops
  /\ Signals_pipe' = Signals_pipe + 1
  /\ UNCHANGED <<Signals_chanOwner, Signals_buf, Signals_lost>>
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_ghost
  /\ UNCHANGED Signals_stk /\ UNCHANGED core_vars

(***************************************************************************)
(* Faults (§3.3)                                                           *)
(***************************************************************************)
\* FAULT signal arrival: the kernel delivers [g] to thread [tg], which does
\* not block it. handle_signal (signals.c:693-703) -> caml_record_signal
\* (:96-111): atomic_fetch_or of the bit, then caml_interrupt_all_signal_safe
\* (domain.c:1990-2005) sets every initialised domain's young_limit.
\* (The fetch_or and the per-domain stores are one step: the stores only add
\* arming, so splitting them adds no lost-wake-up behaviour.) A blocked
\* read() of [tg] returns EINTR (no SA_RESTART, signals.c:721).
\* A default-ignored signal is discarded.
Signals_KernelDeliver(g, tg) ==
  /\ tg \in LiveThr /\ g \notin Signals_mask[tg]
  /\ IF Signals_disp[g] = "handle"
       THEN /\ Signals_pend' = Signals_pend \cup {g}
            /\ Signals_armed' = [s \in Slot |-> TRUE]
            /\ Signals_eintr' = [Signals_eintr EXCEPT ![tg] =
                                   @ \/ (Depth(tg) > 0 /\ Top(tg).f = "rf"
                                         /\ Top(tg).pc = "rf_sys")]
       ELSE UNCHANGED <<Signals_pend, Signals_armed, Signals_eintr>>
  /\ UNCHANGED <<Signals_kpend, Signals_actP, Signals_mask, Signals_disp, Signals_closure,
                 Signals_stk, Signals_unw, Signals_lastChan>>
  /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* FAULT signal arrival while every live thread blocks it: kernel-pending
Signals_KernelPend(g) ==
  /\ \A tg \in LiveThr : g \in Signals_mask[tg]
  /\ Signals_kpend' = Signals_kpend \cup {g}
  /\ UNCHANGED <<Signals_pend, Signals_armed, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure, Signals_stk>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* FAULT asynchronous exception: the OCaml signal handler raises
Signals_Handler_Raise(t) ==
  /\ At2(t, "H", "h_body") /\ Free(t)
  /\ Return(t, "exn")
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* FAULT asynchronous exception: the finaliser raises; finalise.c:168-170
Signals_Finaliser_Raise(t) ==
  /\ At2(t, "fdc", "fd_body") /\ Free(t)
  /\ Signals_finRunning' = [Signals_finRunning EXCEPT ![S(t)] = FALSE]
  /\ Return(t, "exn")
  /\ UNCHANGED Signals_finPending
  /\ UC_sigstate /\ UC_sigthr /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* alloc: caml_alloc_small_dispatch from OCaml (minor_gc.c:1059-1062):     *)
(* caml_get_value_or_raise(caml_do_pending_actions_res()) (fail.h:161-167) *)
(***************************************************************************)
Signals_Alloc_After(t) ==
  /\ At2(t, "alloc", "a_after") /\ Free(t)
  /\ IF Top(t).res = "ok"
       THEN Return(t, "ok")
       ELSE \* fail.h:164 caml_raise
            /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "a_raised"], NF("raise", "r_cleanup"))
            /\ UNCHANGED core_vars
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* dpa: caml_do_pending_actions_res (signals.c:349-391)                    *)
(***************************************************************************)
\* signals.c:354 caml_handle_gc_interrupt (domain.c:2160-2172): an STW
\* interrupt is served in place first (domain.c:2164-2167)
Signals_DoPending_Interrupt(t) ==
  /\ At2(t, "dpa", "d_gc") /\ pending[S(t)] /\ ~Top(t).chg
  /\ Core_PollFrame(t)
  \* chg: the interrupt was served; caml_poll_gc_work follows (domain.c:3168)
  /\ SetTopS(t, [Top(t) EXCEPT !.chg = TRUE])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                 Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* domain.c:2169 caml_poll_gc_work -> caml_reset_young_limit (domain.c:2049
\* atomic_exchange to the trigger; :2053-2058 re-interrupt only for queued
\* STW/GC requests, none here; :2066 caml_set_action_pending)
Signals_DoPending_ResetYoungLimit(t) ==
  /\ At2(t, "dpa", "d_gc") /\ Free(t) /\ (~pending[S(t)] \/ Top(t).chg)
  /\ \E r \in BOOLEAN : ResetYL(S(t), r)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "d_clear", !.chg = FALSE])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_mask, Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:362 action_pending = 0; :365 caml_process_pending_signals_res
Signals_DoPending_Clear(t) ==
  /\ At2(t, "dpa", "d_clear") /\ Free(t) /\ Room(t, 1)
  /\ Signals_actP' = [Signals_actP EXCEPT ![S(t)] = FALSE]
  /\ CallS(t, [Top(t) EXCEPT !.pc = "d_sig_ret"], NF("pps", "p_check"))
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:366 exception -> :384; :369 memprof callbacks (Memprof's, not
\* modelled); :373 caml_final_do_calls_res; :380 external interrupt (no
\* systhreads modelled: no-op); :382 return
Signals_DoPending_SigRet(t) ==
  /\ At2(t, "dpa", "d_sig_ret") /\ Free(t)
  /\ CASE Top(t).res = "exn" ->
            /\ Signals_actP' = [Signals_actP EXCEPT ![S(t)] = TRUE]   \* :389
            /\ Return(t, "exn")                                       \* :390
       [] "finalise" \in Signals_Ops ->
            /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "d_fin_ret"], NF("fdc", "fd_check"))
            /\ UNCHANGED Signals_actP /\ UNCHANGED core_vars
       [] OTHER -> Return(t, "ok") /\ UNCHANGED Signals_actP
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:374 -> :384-390, or :380-382
Signals_DoPending_FinRet(t) ==
  /\ At2(t, "dpa", "d_fin_ret") /\ Free(t)
  /\ IF Top(t).res = "exn"
       THEN Signals_actP' = [Signals_actP EXCEPT ![S(t)] = TRUE]      \* :389
       ELSE UNCHANGED Signals_actP
  /\ Return(t, Top(t).res)
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* pps: caml_process_pending_signals_res (signals.c:71-116), with          *)
(* caml_execute_signal_res (signals.c:237-256) inlined                     *)
(***************************************************************************)
\* signals.c:81-82 caml_check_pending_signals; :85 mask snapshot
Signals_ProcessSignals_Check(t) ==
  /\ At2(t, "pps", "p_check") /\ Free(t)
  /\ IF Signals_pend = {}
       THEN Return(t, "ok")
       ELSE /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_load", !.set = Signals_mask[t]])
            /\ UNCHANGED core_vars
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:89-90 curr = load; :92-98 scan for the first set, unblocked bit
Signals_ProcessSignals_Load(t) ==
  /\ At2(t, "pps", "p_load") /\ Free(t)
  /\ LET j == NextBit(Signals_pend, Top(t).set, 1) IN
     IF j = 0
       THEN Return(t, "ok")                                           \* :113-115
       ELSE /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_cas", !.cs = Signals_pend, !.cur = j])
            /\ UNCHANGED core_vars
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:99-104 compare-exchange of the whole word against [curr]
Signals_ProcessSignals_Cas(t) ==
  /\ At2(t, "pps", "p_cas") /\ Free(t)
  /\ LET fr == Top(t)  j == fr.cur IN
     IF Signals_pend = fr.cs
       THEN \* CAS succeeds: bit j cleared
            /\ Signals_pend' = fr.cs \ {j}
            /\ SetTopS(t, [fr EXCEPT !.pc = "p_block"])
            /\ UNCHANGED core_vars
       ELSE \* CAS fails, curr refreshed (:100)
            /\ UNCHANGED Signals_pend
            /\ IF Signals_pend = {} \/ NextBit(Signals_pend, fr.set, j) = 0
                 THEN Return(t, "ok")                 \* :102 / :103 and no later bit
                 ELSE /\ SetTopS(t, [fr EXCEPT !.cs = Signals_pend,
                                             !.cur = NextBit(Signals_pend, fr.set, j)])
                      /\ UNCHANGED core_vars          \* :101-103 retest / next bit
  /\ UNCHANGED <<Signals_kpend, Signals_armed, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:244-246 pthread_sigmask(SIG_BLOCK, {signo}, &sigs)
Signals_ExecuteSignal_Block(t) ==
  /\ At2(t, "pps", "p_block") /\ Free(t)
  /\ Signals_mask' = [Signals_mask EXCEPT ![t] = @ \cup {Top(t).cur}]
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_call", !.saved = Signals_mask[t]])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:248-250 handler = Field(caml_signal_handlers, signo);
\* caml_callback_res(handler, signum). On Val_unit the call loads through
\* address 1 (amd64.S:1056-1058): the process dies (ledger D-18).
Signals_ExecuteSignal_Call(t) ==
  /\ At2(t, "pps", "p_call") /\ Free(t)
  /\ IF Signals_closure[Top(t).cur] = "unit"
       THEN /\ Signals_badCall' = TRUE
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_crashed"])
       ELSE /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "p_restore"],
                     [NF("H", "h_body") EXCEPT !.sig = Top(t).cur])
            /\ UNCHANGED Signals_badCall
  \* MI-signals-4: caml_callback_res re-arms young_limit if action_pending
  /\ IF Signals_closure[Top(t).cur] = "unit" THEN UNCHANGED Signals_armed
     ELSE ReArm(S(t), Signals_actP[S(t)])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan
  /\ UNCHANGED <<Signals_installOwner, Signals_dropped, Signals_maskLost>>
  /\ UNCHANGED core_vars

\* signals.c:252-253 pthread_sigmask(SIG_SETMASK, &sigs, NULL); :106 return
\* on exception
Signals_ExecuteSignal_Restore(t) ==
  /\ At2(t, "pps", "p_restore") /\ Free(t)
  /\ Signals_mask' = [Signals_mask EXCEPT ![t] = Top(t).saved]
  /\ DeliverOnUnmask(t, Top(t).saved)
  /\ IF Top(t).res = "exn"
       THEN Return(t, "exn")
       ELSE /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_reload"])
            /\ UNCHANGED core_vars
  /\ UNCHANGED <<Signals_actP, Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:109-111 curr = load; continue at the next bit (bit j is not
\* rescanned)
Signals_ProcessSignals_Reload(t) ==
  /\ At2(t, "pps", "p_reload") /\ Free(t)
  /\ LET j == NextBit(Signals_pend, Top(t).set, Top(t).cur + 1) IN
     IF Signals_pend = {} \/ j = 0
       THEN Return(t, "ok")
       ELSE /\ SetTopS(t, [Top(t) EXCEPT !.pc = "p_cas", !.cs = Signals_pend, !.cur = j])
            /\ UNCHANGED core_vars
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* H: the OCaml signal handler's code                                      *)
(***************************************************************************)
\* The handler returns normally: caml_callback_res returns (signals.c:250)
Signals_Handler_Return(t) ==
  /\ At2(t, "H", "h_body") /\ Free(t)
  /\ Return(t, "ok")
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* The handler allocates or reaches a poll point with young_limit = MAX, or
\* its allocation reaches the minor-heap trigger (MI-signals-5)
Signals_Handler_Alloc(t) ==
  /\ At2(t, "H", "h_body") /\ Free(t) /\ Room(t, 2)
  /\ LET st == Signals_stk[t] IN
     Signals_stk' = [Signals_stk EXCEPT ![t] = st \o <<NF("alloc", "a_after"), NF("dpa", "d_gc")>>]
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* The handler reads the channel (ledger D-22 trigger)
Signals_Handler_InputChar(t) ==
  /\ "input" \in Signals_Ops
  /\ At2(t, "H", "h_body") /\ Free(t) /\ Room(t, 1)
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = Append(@, NF("ic", "c_try"))]
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

(***************************************************************************)
(* fdc: caml_final_do_calls_res (finalise.c:145-178)                       *)
(***************************************************************************)
\* finalise.c:151 re-entrancy guard; :152-163 queue empty; :164-167 take one
Signals_FinalDoCalls_Check(t) ==
  /\ At2(t, "fdc", "fd_check") /\ Free(t)
  /\ LET s == S(t) IN
     IF Signals_finRunning[s] \/ Signals_finPending[s] = 0
       THEN Return(t, "ok") /\ UC_fin
       ELSE /\ Signals_finPending' = [Signals_finPending EXCEPT ![s] = @ - 1]
            /\ Signals_finRunning' = [Signals_finRunning EXCEPT ![s] = TRUE]
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "fd_body"])
            /\ UNCHANGED core_vars
  \* finalise.c:168 caml_callback_res: re-arm if action_pending (MI-signals-4)
  /\ IF Signals_finRunning[S(t)] \/ Signals_finPending[S(t)] = 0 THEN UNCHANGED Signals_armed
     ELSE ReArm(S(t), Signals_actP[S(t)])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_chan /\ UC_ghost

\* the finaliser returns normally: finalise.c:168, loop
Signals_Finaliser_Return(t) ==
  /\ At2(t, "fdc", "fd_body") /\ Free(t)
  /\ Signals_finRunning' = [Signals_finRunning EXCEPT ![S(t)] = FALSE]
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "fd_check"])
  /\ UNCHANGED Signals_finPending
  /\ UC_sigstate /\ UC_sigthr /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* the finaliser allocates or polls with young_limit = MAX, or reaches the
\* minor-heap trigger (MI-signals-5)
Signals_Finaliser_Alloc(t) ==
  /\ At2(t, "fdc", "fd_body") /\ Free(t) /\ Room(t, 2)
  /\ LET st == Signals_stk[t] IN
     Signals_stk' = [Signals_stk EXCEPT ![t] = st \o <<NF("alloc", "a_after"), NF("dpa", "d_gc")>>]
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

(***************************************************************************)
(* raise: caml_raise (fail_nat.c:60-90)                                    *)
(***************************************************************************)
\* fail_nat.c:66 caml_channel_cleanup_on_raise (io.c:101-105)
Signals_Raise_Cleanup(t) ==
  /\ At2(t, "raise", "r_cleanup") /\ Free(t)
  /\ IF Signals_lastChan[t]
       THEN /\ Signals_chanOwner' = NoThr
            /\ Signals_lastChan' = [Signals_lastChan EXCEPT ![t] = FALSE]
       ELSE UNCHANGED <<Signals_chanOwner, Signals_lastChan>>
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "r_poll"])
  /\ UNCHANGED <<Signals_buf, Signals_pipe, Signals_lost, Signals_unw, Signals_eintr>>
  /\ UC_sigstate /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars

\* pop the raise frame and start unwinding C frames to the nearest OCaml
\* frame (caml_raise_exception, fail_nat.c:89)
ThrowS(t) == LET st == Signals_stk[t] IN
  /\ Signals_stk' = [Signals_stk EXCEPT ![t] = SubSeq(st, 1, Len(st) - 1)]
  /\ Signals_unw' = [Signals_unw EXCEPT ![t] = TRUE]

\* fail_nat.c:68 caml_process_pending_actions_with_root_res(v)
\* (signals.c:393-402): if check_pending_actions, run all actions again
Signals_Raise_Poll(t) ==
  /\ At2(t, "raise", "r_poll") /\ Free(t)
  /\ IF CheckPending(S(t))
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "r_after"], NF("dpa", "d_gc"))
            /\ UNCHANGED Signals_unw
       ELSE ThrowS(t)
  /\ UC_sigstate /\ UNCHANGED <<Signals_eintr, Signals_lastChan>>
  /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* fail_nat.c:72 v = result.data: an exception from the re-poll replaces v
\* (ledger D-21); then raise
Signals_Raise_After(t) ==
  /\ At2(t, "raise", "r_after") /\ Free(t)
  /\ Signals_dropped' = (Signals_dropped \/ Top(t).res = "exn")
  /\ ThrowS(t)
  /\ UC_sigstate /\ UNCHANGED <<Signals_eintr, Signals_lastChan>>
  /\ UC_fin /\ UC_chan
  /\ UNCHANGED <<Signals_installOwner, Signals_badCall, Signals_maskLost>>
  /\ UNCHANGED core_vars

\* Unwinding: C frames are discarded; the exception lands in the nearest
\* OCaml code: a signal handler or finaliser (which does not catch it, so
\* caml_callback_res returns it to the C caller: signals.c:250,
\* finalise.c:168-170), or the thread's OCaml code (activity ends).
Signals_Unwind(t) ==
  /\ Signals_unw[t] /\ Depth(t) > 0 /\ Free(t)
  /\ LET fr == Top(t) IN
     CASE fr.f = "H" ->
            /\ Return(t, "exn")
            /\ Signals_unw' = [Signals_unw EXCEPT ![t] = FALSE]
            /\ UC_fin /\ UNCHANGED Signals_maskLost
       [] fr.f = "fdc" ->
            /\ Signals_finRunning' = [Signals_finRunning EXCEPT ![S(t)] = FALSE]
            /\ UNCHANGED Signals_finPending
            /\ Return(t, "exn")
            /\ Signals_unw' = [Signals_unw EXCEPT ![t] = FALSE]
            /\ UNCHANGED Signals_maskLost
       [] OTHER ->
            \* a C frame; sigprocmask loses the old mask it was to return
            /\ Signals_maskLost' = (Signals_maskLost \/ (fr.f = "spm" /\ fr.chg))
            /\ RetS(t, "exn")
            /\ IF Depth(t) = 1
                 THEN Core_SetActFrame(t, "none")
                      /\ Signals_unw' = [Signals_unw EXCEPT ![t] = FALSE]
                 ELSE UNCHANGED core_vars /\ UNCHANGED Signals_unw
            /\ UC_fin
  /\ UC_sigstate /\ UNCHANGED <<Signals_eintr, Signals_lastChan>>
  /\ UC_chan /\ UNCHANGED <<Signals_installOwner, Signals_badCall, Signals_dropped>>

(***************************************************************************)
(* ebs: caml_enter_blocking_section (signals.c:173-193)                    *)
(***************************************************************************)
\* signals.c:178 check_pending_actions; :182 caml_handle_gc_interrupt (STW
\* served in place, then caml_reset_young_limit: domain.c:2049, :2066)
\* MI-races-2: the check (:178) was taken; after the section is served,
\* caml_poll_gc_work's reset and :183 follow (Check with chg)
Signals_EnterBlocking_Interrupt(t) ==
  /\ At2(t, "ebs", "b_check") /\ pending[S(t)] /\ ~Top(t).chg
  /\ Core_PollFrame(t)
  /\ SetTopS(t, [Top(t) EXCEPT !.chg = TRUE])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                 Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:178-183: no STW interrupt queued; if check_pending_actions,
\* caml_handle_gc_interrupt (:182, domain.c:2169 -> :2049/:2066) and
\* caml_process_pending_signals_res (:183); else on to the hook (:185)
Signals_EnterBlocking_Check(t) ==
  /\ At2(t, "ebs", "b_check") /\ Free(t) /\ (~pending[S(t)] \/ Top(t).chg)
  /\ IF CheckPending(S(t)) \/ Top(t).chg
       THEN \* :182 reset young_limit, set action_pending; :183 process signals
            /\ Room(t, 1)
            /\ \E r \in BOOLEAN : ResetYL(S(t), r)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "b_pps_ret", !.chg = FALSE], NF("pps", "p_check"))
       ELSE /\ SetTopS(t, [Top(t) EXCEPT !.pc = "b_hook"])
            /\ UNCHANGED <<Signals_armed, Signals_actP>>
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_mask, Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:183 caml_get_value_or_raise
Signals_EnterBlocking_SigRet(t) ==
  /\ At2(t, "ebs", "b_pps_ret") /\ Free(t)
  /\ IF Top(t).res = "exn"
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "b_raised"], NF("raise", "r_cleanup"))
       ELSE SetTopS(t, [Top(t) EXCEPT !.pc = "b_hook"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:185 caml_enter_blocking_section_hook (signals.c:154-158)
Signals_EnterBlocking_Hook(t) ==
  /\ At2(t, "ebs", "b_hook")
  /\ Core_ReleaseDomainLock(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "b_recheck"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:190 young_limit re-read without the domain lock: done, or
\* :191 leave hook and retry
Signals_EnterBlocking_Recheck(t) ==
  /\ At2(t, "ebs", "b_recheck")
  /\ IF YL(S(t))
       THEN SetTopS(t, [Top(t) EXCEPT !.pc = "b_lv_bt"]) /\ UNCHANGED core_vars
       ELSE Return(t, "ok")
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:191 caml_leave_blocking_section_hook (signals.c:160-164)
Signals_EnterBlocking_LeaveBt(t) ==
  /\ At2(t, "ebs", "b_lv_bt")
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "b_lv_acq"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:191 leave hook, second half: caml_acquire_domain_lock
\* (domain.c:2199-2204); loop back to :178
Signals_EnterBlocking_LeaveLock(t) ==
  /\ At2(t, "ebs", "b_lv_acq")
  /\ Core_AcquireDomainLock(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "b_check"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* blk: the blocking call and caml_leave_blocking_section                  *)
(***************************************************************************)
\* The system call returns (no fairness: Domain.join waits for another
\* domain, domain.ml:291-296; restarted after a handler)
Signals_BlockingCall_Return(t) ==
  /\ At2(t, "blk", "k_sys")
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "k_lv_bt"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:205 hook: caml_bt_enter_ocaml
Signals_LeaveBlocking_Bt(t) ==
  /\ At2(t, "blk", "k_lv_bt")
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "k_lv_acq"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:205 caml_acquire_domain_lock; :221-222 re-arm action_pending;
\* return to OCaml (native code does not re-arm young_limit here)
\* (the blocking primitive then returns to OCaml through caml_c_call:
\* RET_FROM_C_CALL re-arms young_limit if action_pending, amd64.S:736-742)
Signals_LeaveBlocking_Lock(t) ==
  /\ At2(t, "blk", "k_lv_acq")
  /\ Core_AcquireDomainLock(t, RetAct(t))
  /\ LeaveCheck(S(t))
  /\ RetS(t, "ok")
  /\ ReArm(S(t), Signals_pend # {} \/ Signals_actP[S(t)])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* spm: caml_unix_sigprocmask (otherlibs/unix/signals.c:55-70)             *)
(***************************************************************************)
\* :64 pthread_sigmask(how, &set, &oldset), domain lock released (:63)
Signals_Sigprocmask_Set(t) ==
  /\ At2(t, "spm", "m_mask")
  /\ Signals_mask' = [Signals_mask EXCEPT ![t] = Top(t).set]
  /\ DeliverOnUnmask(t, Top(t).set)
  \* chg: the call changed the mask (ghost; D-20 needs a changed mask whose
  \* previous value is then never returned)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "m_lv_bt", !.saved = Signals_mask[t],
                               !.chg = (Top(t).set # Signals_mask[t])])
  /\ UNCHANGED <<Signals_actP, Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* :65 caml_leave_blocking_section (signals.c:205 first half)
Signals_Sigprocmask_LeaveBt(t) ==
  /\ At2(t, "spm", "m_lv_bt")
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "m_lv_acq"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:205 second half, :221-222
Signals_Sigprocmask_LeaveLock(t) ==
  /\ At2(t, "spm", "m_lv_acq")
  /\ Core_AcquireDomainLock(t, Busy)
  /\ LeaveCheck(S(t))
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "m_ppa"])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* :67 caml_process_pending_actions (signals.c:419-423, :411-417); :68-69
\* return encode_sigset(&oldset)
Signals_Sigprocmask_ProcessPending(t) ==
  /\ At2(t, "spm", "m_ppa") /\ Free(t)
  /\ IF CheckPending(S(t))
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "m_ppa_ret"], NF("dpa", "d_gc"))
            /\ UNCHANGED core_vars
       ELSE Return(t, "ok")   \* (nothing pending: RET_FROM_C_CALL re-arms nothing)
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:421 caml_get_value_or_raise
Signals_Sigprocmask_PendingRet(t) ==
  /\ At2(t, "spm", "m_ppa_ret") /\ Free(t)
  /\ IF Top(t).res = "exn"
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "m_raised"], NF("raise", "r_cleanup"))
            /\ UNCHANGED core_vars /\ UNCHANGED Signals_armed
       ELSE Return(t, "ok") /\ ReArm(S(t), Signals_actP[S(t)])   \* RET_FROM_C_CALL
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* inst: caml_install_signal_handler, Signal_handle (signals.c:736-789)    *)
(***************************************************************************)
\* :759 caml_plat_lock_non_blocking(&signal_install_mutex): try-lock
\* (platform.h:712)
Signals_Install_TryLock(t) ==
  /\ At2(t, "inst", "i_try") /\ Free(t)
  /\ IF Signals_installOwner = NoThr
       THEN /\ Signals_installOwner' = t
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_sigaction"])
       ELSE /\ UNCHANGED Signals_installOwner
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_slow"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan
  /\ UNCHANGED <<Signals_badCall, Signals_dropped, Signals_maskLost>> /\ UNCHANGED core_vars

\* unix.c:658 caml_enter_blocking_section_no_pending
Signals_Install_SlowRelease(t) ==
  /\ At2(t, "inst", "i_slow")
  /\ Core_ReleaseDomainLock(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_wait"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* unix.c:659 pthread_mutex_lock
Signals_Install_SlowLock(t) ==
  /\ At2(t, "inst", "i_wait") /\ Signals_installOwner = NoThr
  /\ Signals_installOwner' = t
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_bt"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan
  /\ UNCHANGED <<Signals_badCall, Signals_dropped, Signals_maskLost>> /\ UNCHANGED core_vars

\* unix.c:660 caml_leave_blocking_section (signals.c:205)
Signals_Install_SlowBt(t) ==
  /\ At2(t, "inst", "i_bt")
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_acq"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

Signals_Install_SlowAcquire(t) ==
  /\ At2(t, "inst", "i_acq")
  /\ Core_AcquireDomainLock(t, Busy)
  /\ LeaveCheck(S(t))                                       \* signals.c:221-222
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_sigaction"])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* :761 caml_set_signal_action (:705-733): sigaction installs handle_signal
\* now; :762-772 oldact decides whether a result block is allocated
Signals_Install_Sigaction(t) ==
  /\ At2(t, "inst", "i_sigaction") /\ Free(t)
  /\ LET g == Top(t).sig  was == (Signals_disp[g] = "handle") IN
     /\ Signals_disp' = [Signals_disp EXCEPT ![g] = "handle"]
     /\ SetTopS(t, [Top(t) EXCEPT !.pc = IF was THEN "i_alloc" ELSE "i_store", !.chg = was])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* :770 caml_alloc_small from C: a GC point that serves only non-delayable
\* actions (minor_gc.c:1063-1067)
Signals_Install_AllocInterrupt(t) ==
  /\ At2(t, "inst", "i_alloc") /\ pending[S(t)] /\ Top(t).n = 0
  /\ Core_PollFrame(t)
  \* n = 1: the interrupt was served; caml_poll_gc_work follows (domain.c:3168)
  /\ SetTopS(t, [Top(t) EXCEPT !.n = 1])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                 Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:770 caml_alloc_small returns (no STW interrupt queued)
\* (MI-races-2: an allocation that found young_limit = MAX went through
\* caml_alloc_small_dispatch from C, minor_gc.c:1063-1067 ->
\* caml_handle_gc_interrupt -> caml_poll_gc_work -> caml_reset_young_limit)
Signals_Install_Alloc(t) ==
  /\ At2(t, "inst", "i_alloc") /\ Free(t) /\ (~pending[S(t)] \/ Top(t).n = 1)
  /\ IF Signals_armed[S(t)] \/ Top(t).n = 1
       THEN \E r \in BOOLEAN : ResetYL(S(t), r)
       ELSE UNCHANGED <<Signals_armed, Signals_actP>>
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_store", !.n = 0])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_mask, Signals_disp, Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* :776-781 caml_modify(&Field(caml_signal_handlers, sig), closure)
Signals_Install_StoreClosure(t) ==
  /\ At2(t, "inst", "i_store") /\ Free(t)
  /\ Signals_closure' = [Signals_closure EXCEPT ![Top(t).sig] = "f"]
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "i_unlock"])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_actP, Signals_mask,
                 Signals_disp>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* :783 unlock; :784 caml_process_pending_signals_res
Signals_Install_Unlock(t) ==
  /\ At2(t, "inst", "i_unlock") /\ Free(t) /\ Room(t, 1)
  /\ Signals_installOwner' = NoThr
  /\ CallS(t, [Top(t) EXCEPT !.pc = "i_pps_ret"], NF("pps", "p_check"))
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan
  /\ UNCHANGED <<Signals_badCall, Signals_dropped, Signals_maskLost>> /\ UNCHANGED core_vars

\* :784 caml_get_value_or_raise; :785 return
Signals_Install_SigRet(t) ==
  /\ At2(t, "inst", "i_pps_ret") /\ Free(t)
  /\ IF Top(t).res = "exn"
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "i_raised"], NF("raise", "r_cleanup"))
            /\ UNCHANGED core_vars /\ UNCHANGED Signals_armed
       ELSE Return(t, "ok") /\ ReArm(S(t), Signals_actP[S(t)])   \* RET_FROM_C_CALL
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

(***************************************************************************)
(* ic / rf: input_char and caml_refill on the pipe-backed channel          *)
(***************************************************************************)
\* Channel lock (caml_channel_lock io.c:89-93 -> caml_plat_lock_non_blocking):
\* try-lock, else the slow path of unix.c:655-663. [lbl] is the label after.
ChanTry(t, f, slowLbl, nextLbl) ==
  /\ At2(t, f, Top(t).pc) /\ Free(t)
  /\ IF Signals_chanOwner = NoThr
       THEN /\ Signals_chanOwner' = t
            /\ Signals_lastChan' = [Signals_lastChan EXCEPT ![t] = TRUE]   \* io.c:92
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = nextLbl])
       ELSE /\ UNCHANGED <<Signals_chanOwner, Signals_lastChan>>
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = slowLbl])
  /\ UNCHANGED <<Signals_buf, Signals_pipe, Signals_lost, Signals_unw, Signals_eintr>>
  /\ UC_sigstate /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars

Signals_InputChar_TryLock(t) ==
  /\ At2(t, "ic", "c_try") /\ ChanTry(t, "ic", "c_slow", "c_getch")
Signals_Refill_Relock(t) ==   \* io.c:132
  /\ At2(t, "rf", "rf_relock") /\ ChanTry(t, "rf", "rf_slow", "rf_read")

\* slow path, generic over the frame: release (unix.c:658), wait for the
\* mutex (:659), bt enter and re-acquire (:660, signals.c:205), :221-222,
\* then io.c:92 last_channel_locked = chan
ChanSlowRelease(t, f, l, nl) ==
  /\ At2(t, f, l)
  /\ Core_ReleaseDomainLock(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = nl])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost
ChanSlowLock(t, f, l, nl) ==
  /\ At2(t, f, l) /\ Signals_chanOwner = NoThr
  /\ Signals_chanOwner' = t
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = nl])
  /\ UNCHANGED <<Signals_buf, Signals_pipe, Signals_lost>>
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars
ChanSlowBt(t, f, l, nl) ==
  /\ At2(t, f, l)
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = nl])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost
ChanSlowAcquire(t, f, l, nl) ==
  /\ At2(t, f, l)
  /\ Core_AcquireDomainLock(t, Busy)
  /\ LeaveCheck(S(t))
  /\ Signals_lastChan' = [Signals_lastChan EXCEPT ![t] = TRUE]
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = nl])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UNCHANGED <<Signals_unw, Signals_eintr>>
  /\ UC_fin /\ UC_chan /\ UC_ghost

Signals_Chan_Slow(t) ==
  \/ ChanSlowRelease(t, "ic", "c_slow", "c_wait")
  \/ ChanSlowLock(t, "ic", "c_wait", "c_bt")
  \/ ChanSlowBt(t, "ic", "c_bt", "c_acq")
  \/ ChanSlowAcquire(t, "ic", "c_acq", "c_getch")
  \/ ChanSlowRelease(t, "rf", "rf_slow", "rf_wait")
  \/ ChanSlowLock(t, "rf", "rf_wait", "rf_bt")
  \/ ChanSlowBt(t, "rf", "rf_bt", "rf_acq")
  \/ ChanSlowAcquire(t, "rf", "rf_acq", "rf_read")

\* io.c:989 Getch (io.c:409-412): a buffered byte, or caml_refill
Signals_InputChar_Getch(t) ==
  /\ At2(t, "ic", "c_getch") /\ Free(t)
  /\ IF Signals_buf > 0
       THEN /\ Signals_buf' = Signals_buf - 1
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "c_unlock"])
       ELSE /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "c_unlock"], NF("rf", "rf_check"))
            /\ UNCHANGED Signals_buf
  /\ UNCHANGED <<Signals_chanOwner, Signals_pipe, Signals_lost>>
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars

\* io.c:990 caml_channel_unlock (io.c:95-99)
\* (then back to OCaml through caml_c_call: RET_FROM_C_CALL re-arms
\* young_limit if action_pending, amd64.S:736-742)
Signals_InputChar_Unlock(t) ==
  /\ At2(t, "ic", "c_unlock") /\ Free(t)
  /\ Signals_chanOwner' = NoThr
  /\ Signals_lastChan' = [Signals_lastChan EXCEPT ![t] = FALSE]
  /\ Return(t, "ok")
  /\ ReArm(S(t), Signals_actP[S(t)])
  /\ UNCHANGED <<Signals_buf, Signals_pipe, Signals_lost, Signals_unw, Signals_eintr>>
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_fin /\ UC_ghost

\* io.c:395 check_pending (io.c:120-134): if actions are pending, unlock the
\* channel (:129-130, a GC-managed channel)
Signals_Refill_CheckPending(t) ==
  /\ At2(t, "rf", "rf_check") /\ Free(t)
  /\ IF CheckPending(S(t))
       THEN /\ Signals_chanOwner' = NoThr
            /\ Signals_lastChan' = [Signals_lastChan EXCEPT ![t] = FALSE]
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_ppa"])
       ELSE /\ UNCHANGED <<Signals_chanOwner, Signals_lastChan>>
            /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_read"])
  /\ UNCHANGED <<Signals_buf, Signals_pipe, Signals_lost, Signals_unw, Signals_eintr>>
  /\ UC_sigstate /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars

\* io.c:131 caml_process_pending_actions (signals.c:419-423, :411-417)
Signals_Refill_ProcessPending(t) ==
  /\ At2(t, "rf", "rf_ppa") /\ Free(t)
  /\ IF CheckPending(S(t))
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "rf_ppa_ret"], NF("dpa", "d_gc"))
       ELSE SetTopS(t, [Top(t) EXCEPT !.pc = "rf_relock"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* signals.c:421 caml_get_value_or_raise
Signals_Refill_PendingRet(t) ==
  /\ At2(t, "rf", "rf_ppa_ret") /\ Free(t)
  /\ IF Top(t).res = "exn"
       THEN /\ Room(t, 1)
            /\ CallS(t, [Top(t) EXCEPT !.pc = "rf_raised"], NF("raise", "r_cleanup"))
       ELSE SetTopS(t, [Top(t) EXCEPT !.pc = "rf_relock"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

\* io.c:396 caml_read_fd (unix.c:90-97): unix.c:93 enter_blocking_section_no_pending
Signals_Refill_ReadEnter(t) ==
  /\ At2(t, "rf", "rf_read")
  /\ Core_ReleaseDomainLock(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_sys"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* unix.c:94 read(fd, channel->buff, end - buff): EINTR if a signal
\* interrupted it, otherwise blocks until the pipe has bytes and takes them
\* all (the buffer is larger than the modelled pipe contents)
Signals_Refill_ReadSyscall(t) ==
  /\ At2(t, "rf", "rf_sys")
  /\ \/ /\ Signals_eintr[t]
        /\ Signals_eintr' = [Signals_eintr EXCEPT ![t] = FALSE]
        /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_lv_bt", !.chg = TRUE])   \* EINTR
        /\ UNCHANGED Signals_pipe
     \/ /\ ~Signals_eintr[t] /\ Signals_pipe > 0
        /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_lv_bt", !.n = Signals_pipe])
        /\ Signals_pipe' = 0
        /\ UNCHANGED Signals_eintr
  /\ UNCHANGED <<Signals_chanOwner, Signals_buf, Signals_lost, Signals_unw, Signals_lastChan>>
  /\ UC_sigstate /\ UC_fin /\ UC_ghost /\ UNCHANGED core_vars

\* unix.c:95 caml_leave_blocking_section (signals.c:205)
Signals_Refill_ReadLeaveBt(t) ==
  /\ At2(t, "rf", "rf_lv_bt")
  /\ Core_BtEnterOcaml(t, Busy)
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = "rf_lv_acq"])
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* signals.c:205, :221-222; io.c:397-399 EINTR -> goto again
Signals_Refill_ReadLeaveLock(t) ==
  /\ At2(t, "rf", "rf_lv_acq")
  /\ Core_AcquireDomainLock(t, Busy)
  /\ LeaveCheck(S(t))
  /\ SetTopS(t, [Top(t) EXCEPT !.pc = IF Top(t).chg THEN "rf_check" ELSE "rf_store",
                               !.chg = FALSE])
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_armed, Signals_mask, Signals_disp,
                 Signals_closure>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost

\* io.c:403-406: offset += n; max = buff + n; curr = buff + 1; return buff[0].
\* No re-test of curr < max after the window: bytes another reader buffered
\* meanwhile (max - curr) are overwritten (ledger D-22).
Signals_Refill_Store(t) ==
  /\ At2(t, "rf", "rf_store") /\ Free(t)
  /\ Signals_lost' = Signals_lost + Signals_buf
  /\ Signals_buf' = Top(t).n - 1
  /\ Return(t, "ok")
  /\ UNCHANGED <<Signals_chanOwner, Signals_pipe>>
  /\ UC_sigstate /\ UC_sigthr /\ UC_fin /\ UC_ghost

\* A thread back in plain OCaml code with action_pending set has
\* young_limit = MAX: the C call it returned from (a primitive whose
\* allocation ran a minor collection or served an STW section, which reset
\* young_limit and set action_pending, domain.c:3025) returns through
\* caml_c_call, whose RET_FROM_C_CALL stores CAML_UINTNAT_MAX into
\* young_limit when action_pending is set (amd64.S:736-742). Core models
\* such calls abstractly; this is the store, taken after the call's last
\* Core step (no trace event: SILENT, guard tight). OCaml code never clears
\* action_pending (only caml_do_pending_actions_res, signals.c:362, does,
\* and it is a Signals activity).
Signals_CReturnReArm(t) ==
  /\ Idle(t) /\ Signals_actP[S(t)] /\ ~Signals_armed[S(t)]
  /\ ReArm(S(t), TRUE)
  /\ UNCHANGED <<Signals_pend, Signals_kpend, Signals_actP, Signals_mask, Signals_disp,
                 Signals_closure, Signals_stk>>
  /\ UC_sigthr /\ UC_fin /\ UC_chan /\ UC_ghost /\ UNCHANGED core_vars

(***************************************************************************)
(* Next, faults, fairness                                                  *)
(***************************************************************************)
\* In-flight steps of thread t (everything but starting an activity, the
\* blocking call's return, environment steps and faults)
Signals_ThreadStep0(t) ==
  \/ Signals_Alloc_After(t)
  \/ Signals_DoPending_Interrupt(t) \/ Signals_DoPending_ResetYoungLimit(t)
  \/ Signals_DoPending_Clear(t) \/ Signals_DoPending_SigRet(t)
  \/ Signals_DoPending_FinRet(t)
  \/ Signals_ProcessSignals_Check(t) \/ Signals_ProcessSignals_Load(t)
  \/ Signals_ProcessSignals_Cas(t) \/ Signals_ExecuteSignal_Block(t)
  \/ Signals_ExecuteSignal_Call(t) \/ Signals_ExecuteSignal_Restore(t)
  \/ Signals_ProcessSignals_Reload(t)
  \/ Signals_Handler_Return(t) \/ Signals_Handler_Alloc(t) \/ Signals_Handler_InputChar(t)
  \/ Signals_FinalDoCalls_Check(t) \/ Signals_Finaliser_Return(t)
  \/ Signals_Finaliser_Alloc(t)
  \/ Signals_Raise_Cleanup(t) \/ Signals_Raise_Poll(t) \/ Signals_Raise_After(t)
  \/ Signals_Unwind(t)
  \/ Signals_EnterBlocking_Interrupt(t) \/ Signals_EnterBlocking_Check(t)
  \/ Signals_EnterBlocking_SigRet(t) \/ Signals_EnterBlocking_Hook(t)
  \/ Signals_EnterBlocking_Recheck(t) \/ Signals_EnterBlocking_LeaveBt(t)
  \/ Signals_EnterBlocking_LeaveLock(t)
  \/ Signals_LeaveBlocking_Bt(t) \/ Signals_LeaveBlocking_Lock(t)
  \/ Signals_Sigprocmask_Set(t) \/ Signals_Sigprocmask_LeaveBt(t)
  \/ Signals_Sigprocmask_LeaveLock(t) \/ Signals_Sigprocmask_ProcessPending(t)
  \/ Signals_Sigprocmask_PendingRet(t)
  \/ Signals_Install_TryLock(t) \/ Signals_Install_SlowRelease(t)
  \/ Signals_Install_SlowLock(t) \/ Signals_Install_SlowBt(t)
  \/ Signals_Install_SlowAcquire(t) \/ Signals_Install_Sigaction(t)
  \/ Signals_Install_AllocInterrupt(t) \/ Signals_Install_Alloc(t)
  \/ Signals_Install_StoreClosure(t) \/ Signals_Install_Unlock(t)
  \/ Signals_Install_SigRet(t)
  \/ Signals_InputChar_TryLock(t) \/ Signals_Chan_Slow(t)
  \/ Signals_InputChar_Getch(t) \/ Signals_InputChar_Unlock(t)
  \/ Signals_Refill_CheckPending(t) \/ Signals_Refill_ProcessPending(t)
  \/ Signals_Refill_PendingRet(t) \/ Signals_Refill_Relock(t)
  \/ Signals_Refill_ReadEnter(t) \/ Signals_Refill_ReadSyscall(t)
  \/ Signals_Refill_ReadLeaveBt(t) \/ Signals_Refill_ReadLeaveLock(t)
  \/ Signals_Refill_Store(t)
  \/ Signals_CReturnReArm(t)
\* No Signals step runs while the thread is inside a
\* caml_empty_minor_heaps_once called from its Signals activity (Core's
\* mact "minor_once@Signals:busy", MinorOnceCallers); Core restores Busy at its end.
Signals_ThreadStep(t) == mact[t] # MinorOnceAct(Busy) /\ Signals_ThreadStep0(t)


\* Starting an activity (workload) and the blocking call's return
Signals_Start(t) ==
  \/ Signals_caml_alloc_small_dispatch(t)
  \/ Signals_GcPoll(t)
  \/ Signals_BlockingCall(t)
  \/ \E m \in SUBSET Signals_Sig : Signals_caml_unix_sigprocmask(t, m)
  \/ \E g \in Signals_Sig : Signals_caml_install_signal_handler(t, g)
  \/ Signals_caml_ml_input_char(t)
  \/ Signals_BlockingCall_Return(t)

Signals_Env == \/ \E s \in Slot : Signals_final_update(s) \/ Signals_GcResetYoungLimit(s)
                                    \/ Signals_GcResetYoungLimit_Quiet(s)
               \/ Signals_PipeWrite

Signals_Next ==
  \/ \E t \in Thr : Signals_ThreadStep(t) \/ Signals_Start(t)
  \/ Signals_Env

Signals_FaultDeliver == \E g \in Signals_Sig :
                          \/ \E tg \in Thr : Signals_KernelDeliver(g, tg)
                          \/ Signals_KernelPend(g)
Signals_FaultRaise == \E t \in Thr : Signals_Handler_Raise(t) \/ Signals_Finaliser_Raise(t)
Signals_Fault == Signals_FaultDeliver \/ Signals_FaultRaise

\* Fairness: a started activity runs on (WF on in-flight steps); OCaml code
\* with young_limit = MAX reaches a poll point (the compiler inserts polls in
\* loops and function prologues, asmcomp/polling.ml; allocation checks
\* young_limit, caml_alloc1 amd64.S:644-650). Not fair: starting other activities, the
\* blocking call's return, environment, faults.
\* The young-limit reset is a duty of the minor callback and of
\* stw_handler's trailing poll (Core cbTodo): the callback always runs it
\* (caml_empty_minor_heap_promote -> caml_reset_young_limit,
\* minor_gc.c:730; stw_handler -> caml_poll_gc_work -> caml_reset_young_limit,
\* domain.c:1728, :2157), and the section cannot end before it (Core
\* requires cbTodo[s] = {}). Enabled continuously while the duty is pending.
Signals_ResetDuty(s) == "Signals" \in cbTodo[s] /\ Signals_GcResetYoungLimit(s)
Signals_Fairness ==
  /\ \A t \in Thr : /\ WF_Signals_FairVars(Signals_ThreadStep(t))
                    /\ WF_Signals_FairVars(Signals_caml_alloc_small_dispatch(t))
  /\ \A s \in Slot : WF_Signals_FairVars(Signals_ResetDuty(s))
  \* RET_FROM_C_CALL's store (amd64.S:710-713, 736-742) happens on every
  \* return from a C call with action_pending set; Core's abstract C calls
  \* (blocking section, caml_empty_minor_heaps_once) end at Idle without it,
  \* so the store is a separate step that a thread looping through such
  \* calls leaves enabled only intermittently: SF.
  /\ \A t \in Thr : SF_Signals_FairVars(Signals_CReturnReArm(t))

(***************************************************************************)
(* Invariants and properties                                               *)
(***************************************************************************)
\* Structural: a thread is in a Signals activity iff it has frames
Signals_BusyIffFrames ==
  \A t \in Thr : (Depth(t) > 0) <=> (mact[t] \in {Busy, MinorOnceAct(Busy)})
\* Structural: last_channel_locked names the channel only for its owner
Signals_LastChanOwned ==
  \A t \in Thr : Signals_lastChan[t] => Signals_chanOwner = t
\* Structural: the frame stack stays within its bound
Signals_DepthBounded == \A t \in Thr : Depth(t) <= Signals_MaxDepth

\* D-18: no OCaml handler call on a Val_unit slot
Signals_HandlerIsClosure == ~Signals_badCall

\* D-19, MC-8 (safety form of brief §5 SignalEventuallyHandled, the contract
\* of signals.c:317-320): a thread running plain OCaml code that does not
\* block some recorded signal has young_limit or action_pending armed.
Signals_PendingSignalArmed ==
  \A t \in Thr :
    ( /\ pc[t] = "run" /\ mact[t] = "none" /\ S(t) # NoSlot /\ dlock[S(t)] = t
      /\ \E g \in Signals_pend : g \notin Signals_mask[t] )
    => (YL(S(t)) \/ Signals_actP[S(t)])

\* D-20 (unix.mli:1198 "[sigprocmask] returns the set of previously blocked
\* signals"): sigprocmask never ends by an exception after changing the mask
Signals_SigprocmaskReturnsOld == ~Signals_maskLost

\* D-21: caml_raise never replaces the exception it was asked to raise
Signals_AsyncExnNotDropped == ~Signals_dropped

\* D-22: no buffered byte is discarded by caml_refill
Signals_NoBytesLost == Signals_lost = 0

\* Brief §5 SignalEventuallyHandled (Liveness): a recorded signal that some
\* thread able to run OCaml code does not block is eventually processed.
Signals_Runnable(t) ==
  /\ pc[t] = "run" /\ S(t) # NoSlot
  /\ mact[t] \notin {"blocked", "leaving"}
  /\ ~(Depth(t) > 0 /\ Top(t).f = "blk")
Signals_Deliverable(g) == \E t \in Thr : Signals_Runnable(t) /\ g \notin Signals_mask[t]
Signals_SignalEventuallyHandled ==
  \A g \in Signals_Sig : (g \in Signals_pend /\ Signals_Deliverable(g)) ~> (g \notin Signals_pend)
=============================================================================
