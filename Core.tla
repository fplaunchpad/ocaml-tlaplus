-------------------------------- MODULE Core --------------------------------
(***************************************************************************)
(* Shared core of the OCaml 5 runtime model (ocaml-specular @ bbe7532598).  *)
(*                                                                         *)
(* Owns: domain lifecycle (domain_create, domain_thread_func,              *)
(* caml_domain_spawn, caml_domain_terminate), the STW protocol             *)
(* (caml_try_run_on_all_domains_with_spin_work, stw_handler), the domain    *)
(* lock and the backup thread, and the generic blocking section.           *)
(*                                                                         *)
(* Composition rules (frozen; every subsystem module follows them):        *)
(*  - Subsystem modules EXTEND Core; base.tla EXTENDS all of them.         *)
(*  - Every module-level name outside Core carries the module's prefix.    *)
(*  - The order of lifecycle labels belongs to Core (NextLabel below).     *)
(*    A label whose owner (LabelOwner) is an enabled module is advanced    *)
(*    only by that module's action, which must conjoin the Core frame      *)
(*    operator CoreStep_<label> (it sets every Core variable).             *)
(*    Otherwise Core's own abstract step (Core_DefaultStep) advances it.   *)
(*  - An STW callback of kind k: on entry (Core_CallbackEnter) Core sets  *)
(*    cbTodo[s] = CbDuties[k] \cap Enabled; each module in it runs its     *)
(*    steps while spc[s] = "s_cb"/"h_cb" and ends with Core_CbDutyDone.    *)
(*    Core_CallbackFinish leaves the callback once cbTodo[s] = {}.         *)
(*  - Core actions leave module variables alone; base.tla adds the         *)
(*    UNCHANGED frame of every other module to each module's actions.      *)
(*                                                                         *)
(* Threads (Thr) are OS threads that run a domain; slots (Slot) are        *)
(* dom_internal entries (runtime/domain.c:185-201). A slot may be reused   *)
(* by a new thread while the previous thread is still tearing down         *)
(* (runtime/domain.c:2380-2387), so the two are distinct.                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Slot,          \* dom_internal slots, caml_params->max_domains
    Thr,           \* domain threads (the main thread and spawned ones)
    MainThr,       \* the thread that runs domain 0
    MainSlot,      \* slot of domain 0
    NoThr,         \* model value: no thread
    NoSlot,        \* model value: no slot
    BT,            \* model value: "the backup thread of this slot" (lock owner)
    Enabled,       \* set of enabled subsystem module names
    MaxStwDepth    \* bound on nested STW calls from stw_handler's trailing poll

ASSUME MainThr \in Thr /\ MainSlot \in Slot
ASSUME MaxStwDepth \in Nat \ {0}

(* STW callback kinds and their call sites.                                *)
(* minor: caml_try_empty_minor_heap_on_all_domains, minor_gc.c:1005-1019    *)
(* major_slice: caml_poll_gc_work async request, domain.c:2148-2155         *)
(* finish_cycle: caml_finish_major_cycle, major_gc.c:2573-2584              *)
(* complete_phase: caml_try_run_on_all_domains(&stw_try_complete_gc_phase) *)
(*   from a non-STW major slice (major_gc.c major_collection_slice), sync  *)
(* re_create / re_teardown: runtime_events.c:483, :245                      *)
StwKinds == {"minor", "major_slice", "finish_cycle", "complete_phase", "re_create",
             "re_teardown"}
\* sync argument of each call site (domain.c:1958-1980, minor_gc.c:1014)
SyncKinds == {"minor", "finish_cycle", "complete_phase", "re_create", "re_teardown"}
\* Callbacks that scan per-domain GC state of participants (roots, memprof
\* tables, heap): minor GC (minor_gc.c:567-569), cycle end/compaction
\* (major_gc.c:2033, :2067-2068).
ScanKinds == {"minor", "finish_cycle"}
\* Modules with work inside each callback kind (who visits what):
\* minor: promotion and young roots (minor_gc.c:567-569), memprof young hooks
\*   (memprof.c caml_memprof_after_minor_gc / scan roots);
\* finish_cycle: cycle end, ephemerons, finalisers (major_gc.c:2041-2068),
\*   memprof after-major hook (major_gc.c:2033), compaction stack scan
\*   (shared_heap.c:1122-1126, :1502);
\* major_slice: stw_global_major_slice (domain.c:2085-2100).
\* Signals (MI-signals-6): every participant's minor collection ends in
\*   caml_reset_young_limit (caml_empty_minor_heap_promote, minor_gc.c:730).
CbDuties == [k \in StwKinds |->
              CASE k = "minor" -> {"MinorGC", "Memprof", "Signals"}
                [] k = "major_slice" -> {"MajorGC"}
                [] k = "complete_phase" -> {"MajorGC"}
                [] k = "finish_cycle" -> {"MajorGC", "Memprof", "Fibers"}
                [] OTHER -> {"RuntimeEvents"}]

(* backup_thread_msg values, domain.c:154-157 *)
BtMsgs == {"INIT", "ENTERING_OCAML", "IN_BLOCKING", "TERMINATE"}

(***************************************************************************)
(* Lifecycle labels of a domain thread, in source order.                   *)
(***************************************************************************)
CreateLabels == <<
  "dc_lock",          \* domain.c:816  caml_plat_lock_blocking(&all_domains_lock)
  "dc_check_leader",  \* domain.c:823-842 wait for STW sections to end
  "dc_cond_wait",     \* domain.c:827  caml_plat_wait(all_domains_cond)
  "dc_cond_woken",    \* domain.c:827  woken by the broadcast, re-taking all_domains_lock
  "dc_susp_wait",     \* domain.c:830-834 suspend STW requests, wait
  "dc_susp_woken",    \* domain.c:833  woken by the broadcast, re-taking all_domains_lock
  "dc_park",          \* domain.c:844-847 park_next_stopped_domain
  "dc_alloc_state",   \* domain.c:863-872 domain state calloc
  "dc_dlock",         \* domain.c:878  caml_plat_lock_blocking(&d->domain_lock)
  "dc_init_running",  \* domain.c:883-901 caml_num_domains_running++, interrupt word
  "dc_init_memprof",  \* domain.c:906-909 caml_memprof_new_domain
  "dc_init_tables",   \* domain.c:930-933 caml_alloc_minor_tables
  "dc_init_heap",     \* domain.c:935-938 caml_init_shared_heap
  "dc_init_major",    \* domain.c:940-942 caml_init_major_gc
  "dc_init_arena",    \* domain.c:944-946 allocate_minor_heap_arena
  "dc_init_roots",    \* domain.c:948-949 register dls_root
  "dc_init_stack",    \* domain.c:951-964 stack cache, main stack
  "dc_activate",      \* domain.c:968-1015 running = 1, activate_parked_domain
  "dc_unlock"         \* domain.c:1042-1044 unlock all_domains_lock
>>
CreateFailLabels == <<
  "dcf_remove_root",   \* domain.c:1017-1019
  "dcf_free_arena",    \* domain.c:1020
  "dcf_teardown_major",\* domain.c:1021-1022
  "dcf_orphan_heap",   \* domain.c:1023-1026
  "dcf_free_tables",   \* domain.c:1027-1029
  "dcf_memprof_delete",\* domain.c:1030-1031
  "dcf_unlock_dlock",  \* domain.c:1032-1034
  "dcf_dec_running",   \* domain.c:1036
  "dcf_stop_parked"    \* domain.c:1038-1039
>>
ThreadLabels == <<
  "dtf_handshake_fail",\* domain.c:1417-1419
  "dtf_handshake",     \* domain.c:1421-1423 handshake_success
  "dtf_install_bt",    \* domain.c:1429-1433 install_backup_thread_exn
  "dtf_ev_spawn",      \* domain.c:1437 CAML_EV_LIFECYCLE(EV_DOMAIN_SPAWN)
  "dtf_init_hook",     \* domain.c:1439-1443 caml_domain_initialize_hook_exn
  "run",               \* domain.c:1445-1449 the domain's OCaml function
  "sat_make_finished", \* domain.c:1384 make_finished (allocates: poll point)
  "sat_sync_result",   \* domain.c:1385, :1365-1373 sync_result
  "sat_sync_locked",   \* unix.c:661-664 slow path done: term_sync held (huntA)
  "sat_unlock_mut",    \* domain.c:1396 caml_plat_unlock(mut)
  "dtf_free_ml",       \* domain.c:1453-1463 free_domain_ml_values
  "gone"
>>
TermLabels == <<
  "t_start",             \* domain.c:2277-2283 terminating = 1, stop hook
  "t_finish_sweeping",   \* domain.c:2286
  "t_empty_minor",       \* domain.c:2288 caml_empty_minor_heaps_once
  "t_empty_minor_wait",  \* minor_gc.c:1036-1039 loop until a minor cycle started
  "t_finish_major_cycle",\* domain.c:2292-2293 (last only)
  "t_finish_marking",    \* domain.c:2295
  "t_orphan_ephe",       \* domain.c:2299
  "t_orphan_final",      \* domain.c:2300
  "t_check_last",        \* domain.c:2306-2314
  "t_check_done",        \* domain.c:2318-2319
  "t_orphan_heap",       \* domain.c:2324
  "t_lock",              \* domain.c:2329 caml_plat_lock_blocking(&all_domains_lock)
  "t_check_interrupts",  \* domain.c:2341-2364 leave the STW set
  "t_unlock",            \* domain.c:2365
  "t_destroy_events",    \* domain.c:2368-2375 (last only)
  "t_memprof_delete",    \* domain.c:2392
  "t_remove_roots",      \* domain.c:2394-2395
  "t_free_infos",        \* domain.c:2396-2400
  "t_finalise_heap",     \* domain.c:2405-2414 (last only)
  "t_free_heap",         \* domain.c:2415-2439
  "t_terminate_bt",      \* domain.c:2444
  "t_unlock_dlock",      \* domain.c:2445
  "t_dec_running",       \* domain.c:2452-2453
  "t_return"             \* back in the caller of caml_domain_terminate
>>
SeqSet(sq) == {sq[i] : i \in 1..Len(sq)}
Labels == {"unborn"} \cup SeqSet(CreateLabels) \cup SeqSet(CreateFailLabels)
          \cup SeqSet(ThreadLabels) \cup SeqSet(TermLabels)
          \cup {"main_exit"}  \* MainThr: owned by the Exit module

(* Labels whose step belongs to a subsystem module when that module is     *)
(* enabled. Core runs an abstract step for them otherwise.                 *)
LabelOwner(l) ==
  CASE l \in {"dc_init_memprof", "dcf_memprof_delete", "t_memprof_delete"} -> "Memprof"
    [] l \in {"dc_init_major", "dcf_teardown_major", "t_finish_sweeping",
              "t_finish_marking", "t_orphan_ephe", "t_orphan_final",
              "t_check_done", "t_finish_major_cycle"} -> "MajorGC"
    [] l \in {"dc_init_roots", "dcf_remove_root", "t_remove_roots",
              "dtf_free_ml"} -> "MinorGC"
    [] l \in {"t_finalise_heap", "sat_unlock_mut", "t_dec_running"} -> "Exit"
    [] l \in {"dtf_ev_spawn", "t_destroy_events"} -> "RuntimeEvents"
    [] OTHER -> "Core"
ModuleOwned(l) == LabelOwner(l) # "Core" /\ LabelOwner(l) \in Enabled

(* STW sub-program counter of a slot (run by whichever thread holds the    *)
(* slot's domain lock: the main thread or the backup thread).              *)
SpcLabels == {
  "idle",
  "s_try",          \* domain.c:1843 stw_leader read (outside all_domains_lock)
  "s_try_lock",     \* domain.c:1844 the read found no leader: caml_plat_try_lock
  "s_locked",       \* domain.c:1849-1867 leader check / suspended under lock
  "s_wait_susp",    \* domain.c:1861 caml_plat_wait(requests_suspended_cond)
  "s_susp_woken",   \* domain.c:1861 woken by the broadcast at :838, re-taking the lock
  "s_interrupt",    \* domain.c:1870-1915 claim, set up, interrupt all
  "s_unlock",       \* domain.c:1932
  "s_barrier",      \* domain.c:1935-1937 stw_api_barrier (arrive)
  "s_barrier_wait", \* domain.c:1658-1688 stw_wait_for_running
  "s_cb0",          \* about to call handler(...)
  "s_cb",           \* domain.c:1942-1943 handler(...)
  "s_dec",          \* domain.c:1951 decrement_stw_domains_still_processing
  "s_clear_leader", \* domain.c:1646-1653 last one clears stw_leader
  "s_fail",         \* domain.c:1845/1853 caml_handle_incoming_interrupts, return 0
  "s_ret0",         \* return 0
  "s_ret1",         \* domain.c:1955 return 1
  "h_arrive",       \* domain.c:1705-1707 stw_api_barrier from stw_handler
  "h_barrier_wait", \* domain.c:1658-1688
  "h_cb0",          \* about to call stw_request.callback(...)
  "h_cb",           \* domain.c:1712-1716 stw_request.callback(...)
  "h_dec",          \* domain.c:1721
  "h_clear_leader", \* domain.c:1646-1653
  "h_poll",         \* domain.c:1728 caml_poll_gc_work (owned by MajorGC)
  "h_ret"           \* back to handle_incoming's caller
}
SpcOwner(l) == IF l = "h_poll" THEN "MajorGC" ELSE "Core"

VARIABLES
    \* per thread
    pc,            \* lifecycle label
    mact,          \* mutator activity at pc = "run" ("none" = plain OCaml code)
    slotOf,        \* slot held by the thread, or NoSlot
    parentOf,      \* spawning thread, or NoThr
    hs,            \* handshake status: "none","starting","started","failed" (domain.c:1161-1168)
    dcFailed,      \* domain_create failed (domain_self == NULL, domain.c:1417)
    lastT,         \* argument [last] of caml_domain_terminate
    stwsWaited,    \* domain.c:821 stws_waited (0 = not yet waited)
    finished,      \* domain.c:2274 local [finished] of caml_domain_terminate
    \* per slot
    region,        \* stw_domains region: "stopped","parked","active" (domain.c:248-267)
    running,       \* interruptor.running (domain.c:168)
    terminating,   \* interruptor.terminating (domain.c:169)
    pending,       \* interruptor.interrupt_pending (domain.c:175)
    dlock,         \* domain_lock owner: a thread, BT, or NoThr (domain.c:194)
    btMsg,         \* backup_thread_msg (domain.c:193)
    btAlive,       \* ghost: a backup thread of this slot exists (domain.c:1257 created it,
                   \* :1226 it has not exited yet)
    spc,           \* STW sub-pc
    skind,         \* kind requested by this slot's current try
    sstack,        \* return points of nested STW entries
    sres,          \* last result of caml_try_run_on_all_domains_*: TRUE = ran
    cbTodo,        \* modules that still have work in this slot's current callback
    scanOwned,     \* per-domain heap-referencing state not yet handed over
    minorSince,    \* a minor cycle started since this slot's caml_empty_minor_heaps_once began
    evSpawned,     \* EV_DOMAIN_SPAWN emitted for the slot's current occupant
    \* global
    stwLeader,     \* domain.c:240 stw_leader (a slot or NoSlot)
    adl,           \* holder of all_domains_lock (domain.c:238): a slot (code run by
                   \* the slot's lock holder), a thread without a slot (domain_create), or NoSlot
    stwSuspended,  \* domain.c:241
    stwKind,       \* stw_request.callback
    stwSync,       \* should_sync of the current section (domain.c:1887)
    stwParticipants, \* stw_request.participating (domain.c:1910-1912)
    stillProc,     \* stw_request.num_domains_still_processing (domain.c:212)
    barrierArrived,  \* stw_request.domains_still_running arrivals
    barrierReleased, \* stw_request.domains_still_running released
    numRunning,    \* caml_num_domains_running (domain.c:246)
    evUnpaired     \* ghost: an EV_DOMAIN_TERMINATE was emitted with no EV_DOMAIN_SPAWN

core_thread_vars == <<pc, mact, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
core_slot_vars == <<region, running, terminating, pending, dlock, btMsg, btAlive,
                    scanOwned, minorSince, evSpawned>>
core_stw_vars == <<spc, skind, sstack, sres, cbTodo, stwLeader, adl, stwSuspended,
                   stwKind, stwSync, stwParticipants, stillProc,
                   barrierArrived, barrierReleased>>
core_misc_vars == <<numRunning, evUnpaired>>
core_vars == <<core_thread_vars, core_slot_vars, core_stw_vars, core_misc_vars>>

ScanState == {"heap", "memprof"}

Core_TypeOK ==
  /\ pc \in [Thr -> Labels]
  /\ mact \in [Thr -> STRING]
  /\ slotOf \in [Thr -> Slot \cup {NoSlot}]
  /\ parentOf \in [Thr -> Thr \cup {NoThr}]
  /\ hs \in [Thr -> {"none", "starting", "started", "failed"}]
  /\ dcFailed \in [Thr -> BOOLEAN]
  /\ lastT \in [Thr -> BOOLEAN]
  /\ stwsWaited \in [Thr -> 0..3]
  /\ finished \in [Thr -> BOOLEAN]
  /\ region \in [Slot -> {"stopped", "parked", "active"}]
  /\ running \in [Slot -> BOOLEAN]
  /\ terminating \in [Slot -> BOOLEAN]
  /\ pending \in [Slot -> BOOLEAN]
  /\ dlock \in [Slot -> Thr \cup {BT, NoThr}]
  /\ btMsg \in [Slot -> BtMsgs]
  /\ btAlive \in [Slot -> BOOLEAN]
  /\ spc \in [Slot -> SpcLabels]
  /\ skind \in [Slot -> StwKinds \cup {"none"}]
  /\ sstack \in [Slot -> Seq(SpcLabels)]
  /\ sres \in [Slot -> BOOLEAN]
  /\ cbTodo \in [Slot -> SUBSET {"MinorGC", "MajorGC", "Memprof", "Fibers", "RuntimeEvents",
                                  "Signals"}]
  /\ scanOwned \in [Slot -> SUBSET ScanState]
  /\ minorSince \in [Slot -> BOOLEAN]
  /\ evSpawned \in [Slot -> BOOLEAN]
  /\ stwLeader \in Slot \cup {NoSlot}
  /\ adl \in Slot \cup Thr \cup {NoSlot}
  /\ stwSuspended \in Nat
  /\ stwKind \in StwKinds \cup {"none"}
  /\ stwSync \in BOOLEAN
  /\ stwParticipants \subseteq Slot
  /\ stillProc \in Nat
  /\ barrierArrived \subseteq Slot
  /\ barrierReleased \in BOOLEAN
  /\ numRunning \in Nat
  /\ evUnpaired \in BOOLEAN

Core_Init ==
  /\ pc = [t \in Thr |-> IF t = MainThr THEN "run" ELSE "unborn"]
  /\ mact = [t \in Thr |-> "none"]
  /\ slotOf = [t \in Thr |-> IF t = MainThr THEN MainSlot ELSE NoSlot]
  /\ parentOf = [t \in Thr |-> NoThr]
  /\ hs = [t \in Thr |-> "none"]
  /\ dcFailed = [t \in Thr |-> FALSE]
  /\ lastT = [t \in Thr |-> FALSE]
  /\ stwsWaited = [t \in Thr |-> 0]
  /\ finished = [t \in Thr |-> FALSE]
  /\ region = [s \in Slot |-> IF s = MainSlot THEN "active" ELSE "stopped"]
  /\ running = [s \in Slot |-> s = MainSlot]
  /\ terminating = [s \in Slot |-> FALSE]
  /\ pending = [s \in Slot |-> FALSE]
  /\ dlock = [s \in Slot |-> IF s = MainSlot THEN MainThr ELSE NoThr]
  /\ btMsg = [s \in Slot |-> "INIT"]
  /\ btAlive = [s \in Slot |-> FALSE]
  /\ spc = [s \in Slot |-> "idle"]
  /\ skind = [s \in Slot |-> "none"]
  /\ sstack = [s \in Slot |-> <<>>]
  /\ sres = [s \in Slot |-> FALSE]
  /\ cbTodo = [s \in Slot |-> {}]
  /\ scanOwned = [s \in Slot |-> IF s = MainSlot THEN ScanState ELSE {}]
  /\ minorSince = [s \in Slot |-> FALSE]
  /\ evSpawned = [s \in Slot |-> FALSE]
  /\ stwLeader = NoSlot
  /\ adl = NoSlot
  /\ stwSuspended = 0
  /\ stwKind = "none"
  /\ stwSync = FALSE
  /\ stwParticipants = {}
  /\ stillProc = 0
  /\ barrierArrived = {}
  /\ barrierReleased = TRUE   \* CAML_PLAT_BARRIER_INITIALIZER (domain.c:227) is released
  /\ numRunning = 1
  /\ evUnpaired = FALSE

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
S(t) == slotOf[t]
Goto(t, l) == pc' = [pc EXCEPT ![t] = l]
SetAct(t, a) == mact' = [mact EXCEPT ![t] = a]
\* t holds its domain lock and no STW code is running on its slot
Free(t) == S(t) # NoSlot /\ dlock[S(t)] = t /\ spc[S(t)] = "idle"
At(t, l) == pc[t] = l
ActiveSlots == {s \in Slot : region[s] = "active"}

UC_thread_but_pc == UNCHANGED <<mact, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
UC_slot == UNCHANGED core_slot_vars
UC_stw == UNCHANGED core_stw_vars
UC_misc == UNCHANGED core_misc_vars

\* advance a thread one label, nothing else changes in Core
CoreAdvance(t, l) == Goto(t, l) /\ UC_thread_but_pc /\ UC_slot /\ UC_stw /\ UC_misc

(***************************************************************************)
(* STW entry API for modules.                                              *)
(* Core_StwCall(s, k, ret): start caml_try_run_on_all_domains_* of kind k  *)
(*   on slot s; when it is done spc[s] returns to ret and sres[s] tells    *)
(*   whether this slot led the section. Only spc/skind/sstack change.      *)
(* Core_HandleIncomingStart(s): handle_incoming (domain.c:421-431) when    *)
(*   pending[s]; changes spc/sstack/pending only.                          *)
(***************************************************************************)
Core_StwCall(s, k, ret) ==
  /\ Len(sstack[s]) < MaxStwDepth
  /\ spc' = [spc EXCEPT ![s] = "s_try"]
  /\ skind' = [skind EXCEPT ![s] = k]
  /\ sstack' = [sstack EXCEPT ![s] = <<ret>> \o @]

HandlerEntry == IF barrierReleased THEN "h_cb0" ELSE "h_arrive"

\* domain.c:423-428: interruptor_set_handled, then stw_handler
Core_HandleIncomingStart(s, ret) ==
  /\ pending[s]
  /\ Len(sstack[s]) < MaxStwDepth
  /\ pending' = [pending EXCEPT ![s] = FALSE]
  /\ spc' = [spc EXCEPT ![s] = HandlerEntry]
  /\ sstack' = [sstack EXCEPT ![s] = <<ret>> \o @]

\* Frame for module actions that only call Core_StwCall
Core_StwCallFrame(t, s, k, ret) ==
  /\ Core_StwCall(s, k, ret)
  /\ UNCHANGED <<sres, cbTodo, stwLeader, adl, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UNCHANGED core_thread_vars /\ UC_slot /\ UC_misc

\* Frame for module poll points: service an interrupt in place
Core_PollFrame(t) ==
  /\ Free(t)
  /\ Core_HandleIncomingStart(S(t), "idle")
  /\ UNCHANGED <<skind, sres, cbTodo, stwLeader, adl, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UNCHANGED core_thread_vars
  /\ UNCHANGED <<region, running, terminating, dlock, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_misc

(***************************************************************************)
(* STW protocol: caml_try_run_on_all_domains_with_spin_work (leader path)  *)
(***************************************************************************)
UC_stw_globals == UNCHANGED <<cbTodo, stwLeader, adl, stwSuspended, stwKind, stwSync,
                              stwParticipants, stillProc, barrierArrived,
                              barrierReleased>>
UC_stw_globals_but_todo == UNCHANGED <<stwLeader, adl, stwSuspended, stwKind, stwSync,
                                       stwParticipants, stillProc, barrierArrived,
                                       barrierReleased>>
UC_nonstw == UNCHANGED core_thread_vars /\ UC_slot /\ UC_misc
\* Duties of stw_handler's trailing caml_poll_gc_work (spc "h_poll",
\* domain.c:1728): it always ends in caml_reset_young_limit (domain.c:2157),
\* Signals' step (MI-signals-6). Registered in cbTodo[s] whenever spc[s]
\* becomes "h_poll": after the decrement, and on the return from a nested
\* section called from the poll (the reset is the poll's last statement, so
\* it follows every nested section). Leaving the poll needs cbTodo[s] = {}.
HPollDuty == {"Signals"} \cap Enabled
PollDutyAt(l) == IF l = "h_poll" THEN HPollDuty ELSE {}
\* at s_ret1/s_ret0/h_ret cbTodo[s] = {} already; the return restores the
\* duty of the label it returns to
PopTodo(s) == cbTodo' = [cbTodo EXCEPT ![s] = PollDutyAt(Head(sstack[s]))]

\* domain.c:1843-1847 reads stw_leader outside all_domains_lock and then
\* try-locks: two accesses (MI-races-1). A leader may claim and unlock
\* between them; StwLocked_Leader then finds it (:1851-1855).
\* StwTry_Read: the read finds no leader.
StwTry_Read(s) ==
  /\ spc[s] = "s_try" /\ stwLeader = NoSlot
  /\ spc' = [spc EXCEPT ![s] = "s_try_lock"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

\* :1843-1847 the read finds a leader, or the try-lock fails: handle
\* interrupts, return 0. From s_try the step is the read and the try-lock
\* with nothing in between (traces of builds before s4-core4 report both
\* accesses in one event); a leader whose claim is not yet matched holds
\* all_domains_lock, so a read that saw it is explained by adl # NoSlot.
StwTry_Lose(s) ==
  /\ \/ spc[s] = "s_try" /\ (stwLeader # NoSlot \/ adl # NoSlot)
     \/ spc[s] = "s_try_lock" /\ adl # NoSlot
  /\ spc' = [spc EXCEPT ![s] = "s_fail"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

\* :1844 the try-lock succeeds (from s_try: read and try-lock back to back)
StwTry_Lock(s) ==
  /\ \/ spc[s] = "s_try" /\ stwLeader = NoSlot
     \/ spc[s] = "s_try_lock"
  /\ adl = NoSlot
  /\ adl' = s
  /\ spc' = [spc EXCEPT ![s] = "s_locked"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1851-1855: a leader appeared meanwhile: unlock, handle, return 0
StwLocked_Leader(s) ==
  /\ spc[s] = "s_locked" /\ stwLeader # NoSlot
  /\ adl' = NoSlot
  /\ spc' = [spc EXCEPT ![s] = "s_fail"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1860-1863: requests suspended by domain_create: wait (releases lock)
StwLocked_Suspended(s) ==
  /\ spc[s] = "s_locked" /\ stwLeader = NoSlot /\ stwSuspended > 0
  /\ adl' = NoSlot
  /\ spc' = [spc EXCEPT ![s] = "s_wait_susp"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1861: caml_plat_wait returns: woken by the broadcast at :838
\* (domain_create_SuspWake moved the slot to s_susp_woken), it has re-taken
\* the lock; :1863 continue re-checks stw_leader and the suspension
\* (another domain may have claimed or suspended in between).
StwWaitSusp_Wake(s) ==
  /\ spc[s] = "s_susp_woken" /\ adl = NoSlot
  /\ adl' = s
  /\ spc' = [spc EXCEPT ![s] = "s_locked"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1870-1915: claim stw_leader, set up stw_request, reset the
\* barrier if should_sync, leader_setup, interrupt every other participant.
\* All of this happens under all_domains_lock, so it is one step.
StwClaimAndInterrupt(s) ==
  /\ spc[s] = "s_locked" /\ stwLeader = NoSlot /\ stwSuspended = 0
  /\ LET k == skind[s]
         parts == ActiveSlots
         sync == k \in SyncKinds /\ Cardinality(parts) > 1
     IN /\ stwLeader' = s
        /\ stwKind' = k
        /\ stwParticipants' = parts
        /\ stillProc' = Cardinality(parts)
        /\ stwSync' = sync
        /\ barrierArrived' = IF sync THEN {} ELSE barrierArrived
        /\ barrierReleased' = IF sync THEN FALSE ELSE barrierReleased
        /\ pending' = [x \in Slot |-> IF x \in parts /\ x # s THEN TRUE ELSE pending[x]]
  /\ spc' = [spc EXCEPT ![s] = "s_unlock"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, adl, stwSuspended>>
  /\ UNCHANGED core_thread_vars
  /\ UNCHANGED <<region, running, terminating, dlock, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_misc

\* domain.c:1932
StwUnlock(s) ==
  /\ spc[s] = "s_unlock"
  /\ adl' = NoSlot
  /\ spc' = [spc EXCEPT ![s] = IF stwSync THEN "s_barrier" ELSE "s_cb0"]
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1690-1700 stw_api_barrier: arrive; the last arrival releases
BarrierArrive(s, waitLbl, cbLbl) ==
  /\ LET arr == barrierArrived \cup {s}
         last == arr = stwParticipants
     IN /\ barrierArrived' = arr
        /\ barrierReleased' = (barrierReleased \/ last)
        /\ spc' = [spc EXCEPT ![s] = IF last THEN cbLbl ELSE waitLbl]

StwBarrier(s) ==
  /\ spc[s] = "s_barrier"
  /\ BarrierArrive(s, "s_barrier_wait", "s_cb0")
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc>>
  /\ UC_nonstw

\* domain.c:1658-1688: spin or block until released
BarrierPass(s, waitLbl, cbLbl) ==
  /\ spc[s] = waitLbl /\ barrierReleased
  /\ spc' = [spc EXCEPT ![s] = cbLbl]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

\* Callback start bookkeeping: the minor callback's first participant bumps
\* caml_minor_cycles_started (minor_gc.c:926-928).
MinorStarted == IF stwKind = "minor" THEN [x \in Slot |-> TRUE] ELSE minorSince

\* Entering the callback (domain.c:1942 / :1712): every enabled module with
\* work in this kind of callback is registered in cbTodo[s].
Core_CallbackEnter(s) ==
  /\ spc[s] \in {"s_cb0", "h_cb0"}
  /\ minorSince' = MinorStarted
  /\ cbTodo' = [cbTodo EXCEPT ![s] = CbDuties[stwKind] \cap Enabled]
  /\ spc' = [spc EXCEPT ![s] = IF @ = "s_cb0" THEN "s_cb" ELSE "h_cb"]
  /\ UNCHANGED <<skind, sstack, sres, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UNCHANGED core_thread_vars
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive, scanOwned,
                 evSpawned>>
  /\ UC_misc

\* Frame a module conjoins to the step that ends its work in the callback.
Core_CbDutyDone(s, m) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ m \in cbTodo[s]
  /\ cbTodo' = [cbTodo EXCEPT ![s] = @ \ {m}]
  /\ UNCHANGED <<spc, skind, sstack, sres, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UNCHANGED core_thread_vars /\ UC_slot /\ UC_misc

\* The callback returns once no module has work left in it.
Core_CallbackFinish(s) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ cbTodo[s] = {}
  /\ spc' = [spc EXCEPT ![s] = IF @ = "s_cb" THEN "s_dec" ELSE "h_dec"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

\* domain.c:1638-1654 decrement_stw_domains_still_processing
StwDecrement(s, decLbl, clearLbl, doneLbl) ==
  /\ spc[s] = decLbl
  /\ stillProc' = stillProc - 1
  /\ spc' = [spc EXCEPT ![s] = IF stillProc = 1 THEN clearLbl ELSE doneLbl]
  /\ cbTodo' = [cbTodo EXCEPT ![s] = PollDutyAt(spc'[s])]
  /\ UNCHANGED <<skind, sstack, sres, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, barrierArrived, barrierReleased>>
  /\ UC_nonstw

\* domain.c:1648-1652: lock, clear stw_leader, broadcast all_domains_cond,
\* unlock. The broadcast (:1650) wakes every domain_create waiting on the
\* condition (:827, :833); each then waits for all_domains_lock (MI-races-1).
CondWoken(l) == CASE l = "dc_cond_wait" -> "dc_cond_woken"
                  [] l = "dc_susp_wait" -> "dc_susp_woken"
                  [] OTHER -> l
StwClearLeader(s, clearLbl, doneLbl) ==
  /\ spc[s] = clearLbl /\ adl = NoSlot
  /\ stwLeader' = NoSlot
  /\ stwKind' = "none"
  /\ spc' = [spc EXCEPT ![s] = doneLbl]
  /\ cbTodo' = [cbTodo EXCEPT ![s] = PollDutyAt(doneLbl)]
  /\ pc' = [t \in Thr |-> CondWoken(pc[t])]
  /\ UNCHANGED <<skind, sstack, sres, adl, stwSuspended, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc

Pop(s, res) ==
  /\ spc' = [spc EXCEPT ![s] = Head(sstack[s])]
  /\ sstack' = [sstack EXCEPT ![s] = Tail(@)]
  /\ sres' = [sres EXCEPT ![s] = res]
  /\ PopTodo(s)

\* domain.c:1955 return 1
StwReturn1(s) ==
  /\ spc[s] = "s_ret1"
  /\ Pop(s, TRUE)
  /\ UNCHANGED skind /\ UC_stw_globals_but_todo /\ UC_nonstw

\* domain.c:1845/1853: caml_handle_incoming_interrupts, then return 0
StwFail_Handle(s) ==
  /\ spc[s] = "s_fail"
  /\ pending[s]
  /\ Len(sstack[s]) < MaxStwDepth
  /\ pending' = [pending EXCEPT ![s] = FALSE]
  /\ spc' = [spc EXCEPT ![s] = HandlerEntry]
  /\ sstack' = [sstack EXCEPT ![s] = <<"s_ret0">> \o @]
  /\ UNCHANGED <<skind, sres>> /\ UC_stw_globals
  /\ UNCHANGED core_thread_vars
  /\ UNCHANGED <<region, running, terminating, dlock, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_misc

StwFail_NoInterrupt(s) ==
  /\ spc[s] = "s_fail"
  /\ ~pending[s] \/ Len(sstack[s]) >= MaxStwDepth
  /\ spc' = [spc EXCEPT ![s] = "s_ret0"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

StwReturn0(s) ==
  /\ spc[s] = "s_ret0"
  /\ Pop(s, FALSE)
  /\ UNCHANGED skind /\ UC_stw_globals_but_todo /\ UC_nonstw

(* stw_handler, domain.c:1702-1729 *)
HandlerArrive(s) ==
  /\ spc[s] = "h_arrive"
  /\ IF barrierReleased
       THEN /\ spc' = [spc EXCEPT ![s] = "h_cb0"]      \* domain.c:1705 already released
            /\ UNCHANGED <<barrierArrived, barrierReleased>>
       ELSE BarrierArrive(s, "h_barrier_wait", "h_cb0")
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc>>
  /\ UC_nonstw

\* domain.c:1728 caml_poll_gc_work: abstract no-op unless MajorGC owns it
Core_HandlerPollAbstract(s) ==
  /\ spc[s] = "h_poll" /\ cbTodo[s] = {}
  /\ "MajorGC" \notin Enabled
  /\ spc' = [spc EXCEPT ![s] = "h_ret"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

\* Frame for the step that ends a module's duty in stw_handler's trailing
\* caml_poll_gc_work (HPollDuty)
Core_HPollDutyDone(s, m) ==
  /\ spc[s] = "h_poll" /\ m \in cbTodo[s]
  /\ cbTodo' = [cbTodo EXCEPT ![s] = @ \ {m}]
  /\ UNCHANGED <<spc, skind, sstack, sres, stwLeader, adl, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc, barrierArrived, barrierReleased>>
  /\ UNCHANGED core_thread_vars /\ UC_slot /\ UC_misc

\* Frame for MajorGC's h_poll step(s) that end the trailing poll
Core_HandlerPollDone(s) ==
  /\ spc[s] = "h_poll" /\ cbTodo[s] = {}
  /\ spc' = [spc EXCEPT ![s] = "h_ret"]
  /\ UNCHANGED <<skind, sstack, sres>> /\ UC_stw_globals /\ UC_nonstw

HandlerReturn(s) ==
  /\ spc[s] = "h_ret"
  /\ spc' = [spc EXCEPT ![s] = Head(sstack[s])]
  /\ sstack' = [sstack EXCEPT ![s] = Tail(@)]
  /\ PopTodo(s)
  /\ UNCHANGED <<skind, sres>> /\ UC_stw_globals_but_todo /\ UC_nonstw

\* All STW steps of slot s; they need the slot's domain lock holder to run,
\* which is implicit: spc # "idle" only while that holder is inside.
\* Named instances (one per code path) for tracing.
stw_LeaderBarrierPass(s) == BarrierPass(s, "s_barrier_wait", "s_cb0")   \* domain.c:1658-1688
stw_HandlerBarrierPass(s) == BarrierPass(s, "h_barrier_wait", "h_cb0")  \* domain.c:1658-1688
stw_LeaderDecrement(s) == StwDecrement(s, "s_dec", "s_clear_leader", "s_ret1")   \* domain.c:1951
stw_HandlerDecrement(s) == StwDecrement(s, "h_dec", "h_clear_leader", "h_poll")  \* domain.c:1721
stw_LeaderClearLeader(s) == StwClearLeader(s, "s_clear_leader", "s_ret1")  \* domain.c:1646-1653
stw_HandlerClearLeader(s) == StwClearLeader(s, "h_clear_leader", "h_poll") \* domain.c:1646-1653

\* All STW steps of slot s; they run on the thread holding the slot's domain
\* lock, which is implicit: spc # "idle" only while that holder is inside.
StwStep(s) ==
  \/ StwTry_Read(s) \/ StwTry_Lose(s) \/ StwTry_Lock(s) \/ StwLocked_Leader(s)
  \/ StwLocked_Suspended(s) \/ StwWaitSusp_Wake(s) \/ StwClaimAndInterrupt(s)
  \/ StwUnlock(s) \/ StwBarrier(s) \/ stw_LeaderBarrierPass(s)
  \/ Core_CallbackEnter(s) \/ Core_CallbackFinish(s)
  \/ stw_LeaderDecrement(s) \/ stw_LeaderClearLeader(s)
  \/ StwReturn1(s) \/ StwFail_Handle(s) \/ StwFail_NoInterrupt(s) \/ StwReturn0(s)
  \/ HandlerArrive(s) \/ stw_HandlerBarrierPass(s)
  \/ stw_HandlerDecrement(s) \/ stw_HandlerClearLeader(s)
  \/ Core_HandlerPollAbstract(s)
  \/ HandlerReturn(s)

(***************************************************************************)
(* Poll points of plain mutator code and of the backup thread              *)
(***************************************************************************)
\* caml_handle_gc_interrupt (domain.c:2160-2169) at a poll point of OCaml code,
\* or in the spawn handshake loop (domain.c:1534-1538), or in make_finished's
\* allocation (domain.c:1384).
caml_handle_gc_interrupt(t) ==
  /\ \/ pc[t] = "run" /\ mact[t] \in {"none", "spawn_wait"}
     \/ pc[t] = "sat_make_finished"
  /\ Core_PollFrame(t)

\* backup_thread_func, domain.c:1185-1196: in a blocking section, try-lock
\* the domain lock and handle the interrupt
backup_thread_func_Serve(s) ==
  /\ btAlive[s]
  /\ btMsg[s] = "IN_BLOCKING" /\ pending[s] /\ dlock[s] = NoThr
  /\ spc[s] = "idle"
  /\ Len(sstack[s]) < MaxStwDepth
  /\ dlock' = [dlock EXCEPT ![s] = BT]
  /\ pending' = [pending EXCEPT ![s] = FALSE]
  /\ spc' = [spc EXCEPT ![s] = HandlerEntry]
  /\ sstack' = [sstack EXCEPT ![s] = <<"idle">> \o @]
  /\ UNCHANGED <<skind, sres>> /\ UC_stw_globals
  /\ UNCHANGED core_thread_vars
  /\ UNCHANGED <<region, running, terminating, btMsg, btAlive, scanOwned, minorSince, evSpawned>>
  /\ UC_misc

\* domain.c:1194
backup_thread_func_Unlock(s) ==
  /\ btAlive[s]
  /\ dlock[s] = BT /\ spc[s] = "idle"
  /\ dlock' = [dlock EXCEPT ![s] = NoThr]
  /\ UNCHANGED core_thread_vars /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>

\* domain.c:1182, :1225-1226: told to terminate, store BT_INIT and exit
backup_thread_func_Exit(s) ==
  /\ btAlive[s]
  /\ btMsg[s] = "TERMINATE" /\ dlock[s] # BT
  /\ btMsg' = [btMsg EXCEPT ![s] = "INIT"]
  /\ btAlive' = [btAlive EXCEPT ![s] = FALSE]
  /\ UNCHANGED core_thread_vars /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, scanOwned,
                 minorSince, evSpawned>>

(***************************************************************************)
(* Generic blocking section of a mutator (signals.c:173-221, :154-164)     *)
(***************************************************************************)
\* Frames for modules that enter or leave a blocking section on their own
\* path (e.g. caml_plat_lock_non_blocking_actual, unix.c:655-663).
\* caml_enter_blocking_section_hook default (signals.c:154-158):
\* caml_bt_exit_ocaml (domain.c:2224-2236) then caml_release_domain_lock
\* (domain.c:2217-2222). Moves the thread's activity to [act].
Core_ReleaseDomainLock(t, act) ==
  /\ Free(t)
  /\ btMsg' = [btMsg EXCEPT ![S(t)] = IF @ # "INIT" THEN "IN_BLOCKING" ELSE @]
  /\ dlock' = [dlock EXCEPT ![S(t)] = NoThr]
  /\ SetAct(t, act)
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, btAlive, scanOwned, minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* caml_leave_blocking_section_hook default (signals.c:160-164), first half:
\* caml_bt_enter_ocaml (domain.c:2206-2215)
Core_BtEnterOcaml(t, act) ==
  /\ S(t) # NoSlot /\ dlock[S(t)] # t
  /\ btMsg' = [btMsg EXCEPT ![S(t)] = IF @ # "INIT" THEN "ENTERING_OCAML" ELSE @]
  /\ SetAct(t, act)
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* second half: caml_acquire_domain_lock (domain.c:2199-2204), blocking
Core_AcquireDomainLock(t, act) ==
  /\ S(t) # NoSlot /\ dlock[S(t)] = NoThr
  /\ dlock' = [dlock EXCEPT ![S(t)] = t]
  /\ SetAct(t, act)
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* Frame for a module step that only changes the thread's activity
Core_SetActFrame(t, act) ==
  /\ SetAct(t, act)
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* Generic blocking section of plain mutator code (a blocking system call).
\* Pending-action processing at entry (signals.c:176-185) is the Signals
\* module's.
caml_enter_blocking_section(t) ==
  /\ pc[t] = "run" /\ mact[t] = "none"
  /\ Core_ReleaseDomainLock(t, "blocked")

caml_leave_blocking_section_BtEnter(t) ==
  /\ pc[t] = "run" /\ mact[t] = "blocked"
  /\ Core_BtEnterOcaml(t, "leaving")

caml_leave_blocking_section_Lock(t) ==
  /\ pc[t] = "run" /\ mact[t] = "leaving"
  /\ Core_AcquireDomainLock(t, "none")

\* Frame for the Exit module: a thread calls caml_domain_terminate(last)
\* (domain.c:2270) from mutator code (e.g. the main domain at exit).
Core_CallTerminateFrame(t, last) ==
  /\ pc[t] = "run" /\ Free(t)
  /\ lastT' = [lastT EXCEPT ![t] = last]
  /\ Goto(t, "t_start")
  /\ SetAct(t, "none")
  /\ UNCHANGED <<slotOf, parentOf, hs, dcFailed, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

(***************************************************************************)
(* Allocation-triggered minor collection from mutator code                 *)
(* caml_poll_gc_work -> caml_empty_minor_heaps_once (domain.c:2135-2139,   *)
(* minor_gc.c:1024-1042)                                                    *)
(***************************************************************************)
\* Callers: mutator code (pc "run": an allocation's caml_poll_gc_work, also
\* in OCaml code of an at_exit callback, mact "Exit:ml", MI-exitfork-4; in a
\* Domain.before_first_spawn hook, mact "Exit:ml_hooks": do_before_first_spawn
\* stdlib/domain.ml:229-235 runs OCaml code that may call Gc.minor or
\* allocate; in a Signals activity, mact "Signals:busy": the dpa's
\* caml_handle_gc_interrupt -> caml_poll_gc_work, domain.c:2160-2172, and
\* handler/finaliser bodies are OCaml code) and,
\* when MajorGC is off, Core's abstract t_finish_marking (caml_finish_marking
\* -> empty_mark_stack, major_gc.c:2599-2603, MI-4). The activity during the
\* call remembers the caller's activity (MinorOnceAct) and restores it.
MinorOnceCallers == {"none", "Exit:ml", "Exit:ml_hooks", "Signals:busy"}
MinorOnceAct(a) == IF a = "none" THEN "minor_once" ELSE "minor_once@" \o a
MinorOnceActs == {MinorOnceAct(a) : a \in MinorOnceCallers}
MinorOnceRet(m) == CHOOSE a \in MinorOnceCallers : MinorOnceAct(a) = m
MinorOnceAt(t) ==
  \/ pc[t] = "run" /\ mact[t] \in MinorOnceCallers
  \/ pc[t] = "t_finish_marking" /\ ~ModuleOwned("t_finish_marking") /\ mact[t] = "none"
caml_empty_minor_heaps_once_Start(t) ==
  /\ MinorOnceAt(t) /\ Free(t)
  /\ minorSince' = [minorSince EXCEPT ![S(t)] = FALSE]
  /\ Core_StwCall(S(t), "minor", "idle")
  /\ SetAct(t, MinorOnceAct(mact[t]))
  /\ UNCHANGED <<sres>> /\ UC_stw_globals
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive, scanOwned, evSpawned>>
  /\ UC_misc

\* minor_gc.c:1038-1039: loop until a minor cycle has started
caml_empty_minor_heaps_once_Loop(t) ==
  /\ pc[t] \in {"run", "t_finish_marking"} /\ mact[t] \in MinorOnceActs /\ Free(t)
  /\ IF minorSince[S(t)]
       THEN /\ SetAct(t, MinorOnceRet(mact[t]))
            /\ UNCHANGED <<spc, skind, sstack>>
       ELSE /\ Core_StwCall(S(t), "minor", "idle")
            /\ UNCHANGED mact
  /\ UNCHANGED <<sres>> /\ UC_stw_globals
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_misc

(***************************************************************************)
(* caml_domain_spawn (domain.c:1488-1557), run by the parent thread p      *)
(***************************************************************************)
\* Trace decoding of thread and slot ids. A trace names threads and slots by
\* integers (-1 = none); Trace.cfg overrides these two operators
\* (DecThr <- TrDecThr, DecSlot <- TrDecSlot) to map them to the model values
\* of Thr and Slot. Modules' decoding operators use them for every thread or
\* slot id they read from a trace. Unused by Spec and MCSpec.
DecThr(x) == IF x = -1 THEN NoThr ELSE x
DecSlot(x) == IF x = -1 THEN NoSlot ELSE x

\* MODEL BOUND (no code counterpart): Thr is the finite pool of threads the
\* model can create; a parent starts Domain.spawn only while an unborn thread
\* is left that no other parent mid-spawn will take, so pool exhaustion never
\* shows up as a parent stuck in spawn_create (a false liveness stutter).
SpawnAvail ==
  Cardinality({c \in Thr : pc[c] = "unborn"})
    > Cardinality({q \in Thr : mact[q] \in {"spawn_reg", "spawn_create"}})

\* domain.c:1495-1497: refused during shutdown (Exit module); domain.c:1506-1510
\* install the parent's backup thread first
caml_domain_spawn_InstallBt(p) ==
  /\ pc[p] = "run" /\ mact[p] = "none" /\ Free(p)
  /\ SpawnAvail
  /\ btMsg[S(p)] = "INIT"
  /\ btMsg' = [btMsg EXCEPT ![S(p)] = "ENTERING_OCAML"]   \* domain.c:1256
  /\ btAlive' = [btAlive EXCEPT ![S(p)] = TRUE]            \* domain.c:1257
  /\ SetAct(p, "spawn_reg")
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, dlock, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

caml_domain_spawn_Begin(p) ==
  /\ pc[p] = "run" /\ mact[p] = "none" /\ Free(p)
  /\ SpawnAvail
  /\ btMsg[S(p)] # "INIT"
  /\ SetAct(p, "spawn_reg")
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* FAULT (§3.3 thread-creation failure): parent's backup thread fails
\* domain.c:1257-1265, :1509 raise. [bug] MI-1: install_backup_thread_exn
\* stores BT_ENTERING_OCAML before caml_plat_thread_create (:1256) and does
\* not restore BT_INIT on failure (:1264), so backup_thread_running (:416)
\* stays true with no backup thread: the next spawn skips the install
\* (:1507) and nobody serves this domain's interrupts while it blocks.
caml_domain_spawn_BtFail(p) ==
  /\ pc[p] = "run" /\ mact[p] = "none" /\ Free(p)
  /\ SpawnAvail
  /\ btMsg[S(p)] = "INIT"
  /\ btMsg' = [btMsg EXCEPT ![S(p)] = "ENTERING_OCAML"]
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UNCHANGED core_thread_vars /\ UC_stw /\ UC_misc

\* domain.c:1515-1518 init_domain_ml_values registers callback and term_sync
\* as generational global roots: owned by MinorGC (roots); abstract here.
caml_domain_spawn_Register_Abstract(p) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_reg" /\ Free(p)
  /\ "MinorGC" \notin Enabled
  /\ SetAct(p, "spawn_create")
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* Frame used by MinorGC for its own registration step
Core_SpawnRegisterFrame(p) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_reg" /\ Free(p)
  /\ SetAct(p, "spawn_create")
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1520 caml_plat_thread_create: child thread c starts at domain_create
caml_domain_spawn_Create(p, c) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_create" /\ Free(p)
  /\ pc[c] = "unborn"
  /\ pc' = [pc EXCEPT ![c] = "dc_lock"]
  /\ parentOf' = [parentOf EXCEPT ![c] = p]
  /\ hs' = [hs EXCEPT ![c] = "starting"]
  /\ mact' = [mact EXCEPT ![p] = "spawn_wait", ![c] = "none"]
  /\ UNCHANGED <<slotOf, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* FAULT (§3.3): domain thread creation fails, domain.c:1521-1525
\* (free_domain_ml_values then raise; the roots part is MinorGC's)
caml_domain_spawn_CreateFail(p) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_create" /\ Free(p)
  /\ SetAct(p, "none")
  /\ UNCHANGED <<pc, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1534-1545: handshake done (polling is caml_handle_gc_interrupt)
caml_domain_spawn_Handshake(p, c) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_wait" /\ Free(p)
  /\ parentOf[c] = p /\ hs[c] \in {"started", "failed"}
  /\ SetAct(p, IF hs[c] = "started" THEN "none" ELSE "spawn_join")
  /\ parentOf' = [parentOf EXCEPT ![c] = NoThr]
  /\ hs' = [hs EXCEPT ![c] = IF hs[c] = "failed" THEN "failed" ELSE "none"]
  /\ UNCHANGED <<pc, slotOf, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1550-1553: caml_plat_thread_join(th) holding the domain lock,
\* not servicing interrupts, then failwith
caml_domain_spawn_Join(p, c) ==
  /\ pc[p] = "run" /\ mact[p] = "spawn_join" /\ Free(p)
  /\ hs[c] = "failed" /\ pc[c] = "gone"
  /\ SetAct(p, "none")
  /\ hs' = [hs EXCEPT ![c] = "none"]
  /\ UNCHANGED <<pc, slotOf, parentOf, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

(***************************************************************************)
(* domain_create (domain.c:804-1045), run by the new thread t              *)
(***************************************************************************)
\* A thread may take a lifecycle step unless STW code is running on its slot
\* under the domain lock it holds.
Runnable(t) == IF S(t) # NoSlot /\ dlock[S(t)] = t THEN spc[S(t)] = "idle" ELSE TRUE



domain_create_Lock(t) ==
  /\ At(t, "dc_lock") /\ adl = NoSlot
  /\ adl' = t
  /\ Goto(t, "dc_check_leader")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc
  /\ UNCHANGED <<spc, skind, sstack, sres, cbTodo, stwLeader, stwSuspended, stwKind,
                 stwSync, stwParticipants, stillProc, barrierArrived, barrierReleased>>

UC_stw_but_adl == UNCHANGED <<spc, skind, sstack, sres, cbTodo, stwLeader, stwSuspended,
                              stwKind, stwSync, stwParticipants, stillProc,
                              barrierArrived, barrierReleased>>

\* domain.c:823: no STW section in progress
domain_create_NoLeader(t) ==
  /\ At(t, "dc_check_leader") /\ stwLeader = NoSlot
  /\ CoreAdvance(t, "dc_park")

\* domain.c:824-827: first wait on all_domains_cond (releases the lock)
domain_create_CondWait(t) ==
  /\ At(t, "dc_check_leader") /\ stwLeader # NoSlot /\ stwsWaited[t] = 0
  /\ adl' = NoSlot
  /\ stwsWaited' = [stwsWaited EXCEPT ![t] = 1]
  /\ Goto(t, "dc_cond_wait")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, dcFailed, lastT, finished>>
  /\ UC_slot /\ UC_misc /\ UC_stw_but_adl

\* domain.c:827 caml_plat_wait returns: woken by the broadcast at :1650
\* (StwClearLeader moved t to dc_cond_woken), it has re-taken
\* all_domains_lock. A leader may have claimed a new section in between
\* (MI-races-1): the loop at :823 then sees it and suspends.
domain_create_CondWake(t) ==
  /\ At(t, "dc_cond_woken") /\ adl = NoSlot
  /\ adl' = t
  /\ Goto(t, "dc_check_leader")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc /\ UC_stw_but_adl

\* domain.c:828-834: suspend new STW requests and wait for the current one
domain_create_Suspend(t) ==
  /\ At(t, "dc_check_leader") /\ stwLeader # NoSlot /\ stwsWaited[t] # 0
  /\ adl' = NoSlot
  /\ stwSuspended' = stwSuspended + 1
  /\ Goto(t, "dc_susp_wait")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc
  /\ UNCHANGED <<spc, skind, sstack, sres, cbTodo, stwLeader, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>

\* domain.c:833-840: woken by the broadcast at :1650 (dc_susp_woken), the
\* lock re-taken and no leader (:833 while: no section can be claimed while
\* stw_requests_suspended > 0, :1860, so the loop never waits twice);
\* un-suspend; the last one broadcasts requests_suspended_cond (:838), which
\* wakes every slot waiting at :1861 (s_wait_susp -> s_susp_woken).
domain_create_SuspWake(t) ==
  /\ At(t, "dc_susp_woken") /\ stwLeader = NoSlot /\ adl = NoSlot
  /\ adl' = t
  /\ stwSuspended' = stwSuspended - 1
  /\ spc' = IF stwSuspended = 1
              THEN [x \in Slot |-> IF spc[x] = "s_wait_susp" THEN "s_susp_woken" ELSE spc[x]]
              ELSE spc
  /\ Goto(t, "dc_park")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc
  /\ UNCHANGED <<skind, sstack, sres, cbTodo, stwLeader, stwKind, stwSync,
                 stwParticipants, stillProc, barrierArrived, barrierReleased>>

\* domain.c:844, :325-333 park_next_stopped_domain
domain_create_Park(t, s) ==
  /\ At(t, "dc_park") /\ region[s] = "stopped"
  /\ region' = [region EXCEPT ![s] = "parked"]
  /\ slotOf' = [slotOf EXCEPT ![t] = s]
  /\ Goto(t, "dc_alloc_state")
  /\ UNCHANGED <<mact, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<running, terminating, pending, dlock, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* domain.c:326-327, :846-847: no free slot -> domain_parking_failure
domain_create_ParkFail(t) ==
  /\ At(t, "dc_park") /\ \A s \in Slot : region[s] # "stopped"
  /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
  /\ Goto(t, "dc_unlock")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

domain_create_AllocState(t) ==
  /\ At(t, "dc_alloc_state")
  /\ CoreAdvance(t, "dc_dlock")

\* FAULT (§3.3 malloc failure): domain.c:865-868 -> domain_state_init_failure
domain_create_AllocStateFail(t) ==
  /\ At(t, "dc_alloc_state")
  /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
  /\ Goto(t, "dcf_stop_parked")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:874-878: blocks while a terminating previous occupant of the slot
\* still holds its domain lock (released at domain.c:2445)
domain_create_DomainLock(t) ==
  /\ At(t, "dc_dlock") /\ dlock[S(t)] = NoThr
  /\ dlock' = [dlock EXCEPT ![S(t)] = t]
  /\ Goto(t, "dc_init_running")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>

\* domain.c:883 atomic_fetch_add(&caml_num_domains_running, 1); :895-901
domain_create_InitRunning(t) ==
  /\ At(t, "dc_init_running")
  /\ numRunning' = numRunning + 1
  /\ Goto(t, "dc_init_memprof")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_stw /\ UNCHANGED evUnpaired

\* ---- Core frames for module-owned creation labels ----
\* domain.c:906-909 caml_memprof_new_domain; failure -> init_memprof_failure
CoreStep_dc_init_memprof(t, ok) ==
  /\ At(t, "dc_init_memprof") /\ Runnable(t)
  /\ IF ok
       THEN /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \cup {"memprof"}]
            /\ Goto(t, "dc_init_tables")
            /\ UNCHANGED dcFailed
       ELSE /\ UNCHANGED scanOwned
            /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
            /\ Goto(t, "dcf_unlock_dlock")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* domain.c:930-933 caml_alloc_minor_tables; failure -> alloc_minor_tables_failure
domain_create_InitTables(t, ok) ==
  /\ At(t, "dc_init_tables")
  /\ IF ok THEN /\ Goto(t, "dc_init_heap") /\ UNCHANGED dcFailed
           ELSE /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
                /\ Goto(t, "dcf_memprof_delete")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:935-938 caml_init_shared_heap; failure -> init_shared_heap_failure
domain_create_InitHeap(t, ok) ==
  /\ At(t, "dc_init_heap")
  /\ IF ok THEN /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \cup {"heap"}]
                /\ Goto(t, "dc_init_major") /\ UNCHANGED dcFailed
           ELSE /\ UNCHANGED scanOwned
                /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
                /\ Goto(t, "dcf_free_tables")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* domain.c:940-942 caml_init_major_gc; failure -> init_major_gc_failure
CoreStep_dc_init_major(t, ok) ==
  /\ At(t, "dc_init_major") /\ Runnable(t)
  /\ IF ok THEN /\ Goto(t, "dc_init_arena") /\ UNCHANGED dcFailed
           ELSE /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
                /\ Goto(t, "dcf_orphan_heap")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:944-946 allocate_minor_heap_arena; failure -> allocate_minor_heap_arena_failure
domain_create_InitArena(t, ok) ==
  /\ At(t, "dc_init_arena")
  /\ IF ok THEN /\ Goto(t, "dc_init_roots") /\ UNCHANGED dcFailed
           ELSE /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
                /\ Goto(t, "dcf_teardown_major")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:948-949 register dls_root as a generational global root
CoreStep_dc_init_roots(t) ==
  /\ At(t, "dc_init_roots") /\ Runnable(t)
  /\ CoreAdvance(t, "dc_init_stack")

\* domain.c:951-964 stack cache and main stack; failure -> create_stack_cache_failure
domain_create_InitStack(t, ok) ==
  /\ At(t, "dc_init_stack")
  /\ IF ok THEN /\ Goto(t, "dc_activate") /\ UNCHANGED dcFailed
           ELSE /\ dcFailed' = [dcFailed EXCEPT ![t] = TRUE]
                /\ Goto(t, "dcf_remove_root")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:968 running = 1; :1014 activate_parked_domain
domain_create_Activate(t) ==
  /\ At(t, "dc_activate")
  /\ running' = [running EXCEPT ![S(t)] = TRUE]
  /\ region' = [region EXCEPT ![S(t)] = "active"]
  /\ evSpawned' = [evSpawned EXCEPT ![S(t)] = FALSE]
  /\ Goto(t, "dc_unlock")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<terminating, pending, dlock, btMsg, btAlive, scanOwned, minorSince>>

\* domain.c:1042-1044 caml_plat_unlock(&all_domains_lock)
domain_create_Unlock(t) ==
  /\ At(t, "dc_unlock") /\ adl = t
  /\ adl' = NoSlot
  /\ Goto(t, IF dcFailed[t] THEN "dtf_handshake_fail" ELSE "dtf_handshake")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc /\ UC_stw_but_adl

\* ---- failure unwinding (domain.c:1017-1039) ----
CoreStep_dcf_remove_root(t) ==       \* domain.c:1019
  /\ At(t, "dcf_remove_root") /\ Runnable(t)
  /\ CoreAdvance(t, "dcf_free_arena")
domain_create_FreeArena(t) ==        \* domain.c:1020
  /\ At(t, "dcf_free_arena")
  /\ CoreAdvance(t, "dcf_teardown_major")
CoreStep_dcf_teardown_major(t) ==    \* domain.c:1022
  /\ At(t, "dcf_teardown_major") /\ Runnable(t)
  /\ CoreAdvance(t, "dcf_orphan_heap")
domain_create_OrphanHeap(t) ==       \* domain.c:1024-1026
  /\ At(t, "dcf_orphan_heap")
  /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \ {"heap"}]
  /\ Goto(t, "dcf_free_tables")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>
domain_create_FreeTables(t) ==       \* domain.c:1028-1029
  /\ At(t, "dcf_free_tables")
  /\ CoreAdvance(t, "dcf_memprof_delete")
CoreStep_dcf_memprof_delete(t) ==    \* domain.c:1031
  /\ At(t, "dcf_memprof_delete") /\ Runnable(t)
  /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \ {"memprof"}]
  /\ Goto(t, "dcf_unlock_dlock")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>
domain_create_UnlockDomainLock(t) == \* domain.c:1033-1034
  /\ At(t, "dcf_unlock_dlock")
  /\ dlock' = [dlock EXCEPT ![S(t)] = NoThr]
  /\ Goto(t, "dcf_dec_running")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
domain_create_DecRunning(t) ==       \* domain.c:1036
  /\ At(t, "dcf_dec_running")
  /\ numRunning' = numRunning - 1
  /\ Goto(t, "dcf_stop_parked")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_stw /\ UNCHANGED evUnpaired
domain_create_StopParked(t) ==       \* domain.c:1039, :335-340
  /\ At(t, "dcf_stop_parked")
  /\ region' = [region EXCEPT ![S(t)] = "stopped"]
  /\ slotOf' = [slotOf EXCEPT ![t] = NoSlot]
  /\ Goto(t, "dc_unlock")
  /\ UNCHANGED <<mact, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<running, terminating, pending, dlock, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

(***************************************************************************)
(* domain_thread_func (domain.c:1400-1465) and sync_and_terminate          *)
(***************************************************************************)
\* domain.c:1418 handshake_failure: parent's loop sees Dom_failed
domain_thread_func_HandshakeFail(t) ==
  /\ At(t, "dtf_handshake_fail")
  /\ hs' = [hs EXCEPT ![t] = "failed"]
  /\ Goto(t, "dtf_free_ml")
  /\ UNCHANGED <<mact, slotOf, parentOf, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1423 handshake_success: the domain is an STW participant
domain_thread_func_Handshake(t) ==
  /\ At(t, "dtf_handshake") /\ Runnable(t)
  /\ hs' = [hs EXCEPT ![t] = "started"]
  /\ Goto(t, "dtf_install_bt")
  /\ UNCHANGED <<mact, slotOf, parentOf, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1429, :1241-1256: waits for a previous backup thread of the slot
\* to reach BT_INIT, then installs one
domain_thread_func_InstallBt(t) ==
  /\ At(t, "dtf_install_bt") /\ Runnable(t)
  /\ btMsg[S(t)] = "INIT"
  /\ btMsg' = [btMsg EXCEPT ![S(t)] = "ENTERING_OCAML"]
  /\ btAlive' = [btAlive EXCEPT ![S(t)] = TRUE]
  /\ Goto(t, "dtf_ev_spawn")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, scanOwned,
                 minorSince, evSpawned>>

\* FAULT (§3.3): backup thread creation fails, domain.c:1257-1265, :1430-1432
\* -> sync_and_terminate without EV_DOMAIN_SPAWN (ledger D-3). [bug] MI-1:
\* the slot keeps BT_ENTERING_OCAML (:1256, :1264) with no backup thread.
domain_thread_func_InstallBtFail(t) ==
  /\ At(t, "dtf_install_bt") /\ Runnable(t)
  /\ btMsg[S(t)] = "INIT"
  /\ btMsg' = [btMsg EXCEPT ![S(t)] = "ENTERING_OCAML"]
  /\ Goto(t, "sat_make_finished")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btAlive, scanOwned,
                 minorSince, evSpawned>>

\* domain.c:1437 CAML_EV_LIFECYCLE(EV_DOMAIN_SPAWN)
CoreStep_dtf_ev_spawn(t) ==
  /\ At(t, "dtf_ev_spawn") /\ Runnable(t)
  /\ evSpawned' = [evSpawned EXCEPT ![S(t)] = TRUE]
  /\ Goto(t, "dtf_init_hook")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 scanOwned, minorSince>>

\* domain.c:1439-1449
domain_thread_func_InitHook(t) ==
  /\ At(t, "dtf_init_hook") /\ Runnable(t)
  /\ CoreAdvance(t, "run")

\* FAULT (§3.3 domain termination at any point): the domain's function
\* returns or raises, domain.c:1449-1450
domain_thread_func_Finish(t) ==
  /\ At(t, "run") /\ t # MainThr /\ mact[t] = "none" /\ Free(t)
  /\ CoreAdvance(t, "sat_make_finished")

\* domain.c:1384 make_finished allocates: an interrupt makes it poll first
sync_and_terminate_MakeFinished(t) ==
  /\ At(t, "sat_make_finished") /\ Free(t) /\ ~pending[S(t)]
  /\ CoreAdvance(t, "sat_sync_result")

\* MI-5: sync_result takes the term_sync mutex with caml_plat_lock_non_blocking
\* (domain.c:1365); when the try-lock fails (a joiner holds it), unix.c:658-666
\* enters a blocking section, locks, and leaves it: the backup thread may
\* serve this domain meanwhile (caml_enter_blocking_section_no_pending,
\* signals.c:154-164 default hooks).
sync_result_EnterBlocking(t) ==
  /\ At(t, "sat_sync_result") /\ mact[t] = "none"
  /\ Core_ReleaseDomainLock(t, "sync_blocked")
sync_result_BtEnter(t) ==
  /\ At(t, "sat_sync_result") /\ mact[t] = "sync_blocked"
  /\ Core_BtEnterOcaml(t, "sync_leaving")
\* huntA (Case B, S2_live_2d lasso): the slow path runs once per call
\* (unix.c:655-662: one blocking lock, then the mutex is held), so the
\* thread leaves it at sat_sync_locked, where only the fast-path step below
\* (storing the result) is enabled; before, it was back at sat_sync_result
\* with mact "none" and could take the slow path again forever.
sync_result_Lock(t) ==
  /\ At(t, "sat_sync_result") /\ mact[t] = "sync_leaving"
  /\ S(t) # NoSlot /\ dlock[S(t)] = NoThr
  /\ dlock' = [dlock EXCEPT ![S(t)] = t]
  /\ SetAct(t, "none")
  /\ Goto(t, "sat_sync_locked")
  /\ UNCHANGED <<slotOf, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

\* domain.c:1385, :1365-1373 sync_result (term_sync mutex taken, result stored)
sync_and_terminate_SyncResult(t) ==
  /\ pc[t] \in {"sat_sync_result", "sat_sync_locked"} /\ Free(t) /\ mact[t] = "none"
  /\ lastT' = [lastT EXCEPT ![t] = FALSE]
  /\ Goto(t, "t_start")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, dcFailed, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

\* domain.c:1396 caml_plat_unlock(mut)
CoreStep_sat_unlock_mut(t) ==
  /\ At(t, "sat_unlock_mut")
  /\ CoreAdvance(t, "dtf_free_ml")

\* domain.c:1463 free_domain_ml_values (roots removed: MinorGC)
CoreStep_dtf_free_ml(t) ==
  /\ At(t, "dtf_free_ml")
  /\ slotOf' = [slotOf EXCEPT ![t] = NoSlot]
  /\ Goto(t, "gone")
  /\ UNCHANGED <<mact, parentOf, hs, dcFailed, lastT, stwsWaited, finished>>
  /\ UC_slot /\ UC_stw /\ UC_misc

(***************************************************************************)
(* caml_domain_terminate (domain.c:2270-2454)                              *)
(***************************************************************************)
\* domain.c:2277-2283
caml_domain_terminate_Start(t) ==
  /\ At(t, "t_start") /\ Free(t)
  /\ terminating' = [terminating EXCEPT ![S(t)] = TRUE]
  /\ finished' = [finished EXCEPT ![t] = FALSE]
  /\ Goto(t, "t_finish_sweeping")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited>>
  /\ UNCHANGED <<region, running, pending, dlock, btMsg, btAlive, scanOwned, minorSince, evSpawned>>
  /\ UC_stw /\ UC_misc

CoreStep_t_finish_sweeping(t) ==     \* domain.c:2286
  /\ At(t, "t_finish_sweeping") /\ Free(t)
  /\ CoreAdvance(t, "t_empty_minor")

\* MI-4: with MajorGC off, the abstract caml_finish_sweeping /
\* caml_finish_marking still serve interrupts: caml_handle_incoming_interrupts
\* between sweep chunks (major_gc.c:2644) and in empty_mark_stack (:2605).
Core_TermStepInterrupt(t) ==
  /\ pc[t] \in {"t_finish_sweeping", "t_finish_marking"} /\ ~ModuleOwned(pc[t])
  /\ mact[t] = "none"
  /\ Core_PollFrame(t)

\* domain.c:2288 caml_empty_minor_heaps_once (minor_gc.c:1026-1037)
caml_domain_terminate_EmptyMinor(t) ==
  /\ At(t, "t_empty_minor") /\ Free(t)
  /\ minorSince' = [minorSince EXCEPT ![S(t)] = FALSE]
  /\ Core_StwCall(S(t), "minor", "idle")
  /\ Goto(t, "t_empty_minor_wait")
  /\ UNCHANGED sres /\ UC_stw_globals
  /\ UC_thread_but_pc /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive, scanOwned, evSpawned>>

\* minor_gc.c:1038-1039
caml_domain_terminate_EmptyMinorLoop(t) ==
  /\ At(t, "t_empty_minor_wait") /\ Free(t)
  /\ IF minorSince[S(t)]
       THEN /\ Goto(t, IF lastT[t] THEN "t_finish_major_cycle" ELSE "t_finish_marking")
            /\ UNCHANGED <<spc, skind, sstack>>
       ELSE /\ Core_StwCall(S(t), "minor", "idle")
            /\ UNCHANGED pc
  /\ UNCHANGED sres /\ UC_stw_globals
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc

CoreStep_t_finish_major_cycle(t) ==  \* domain.c:2293 (last only)
  /\ At(t, "t_finish_major_cycle") /\ Free(t)
  /\ CoreAdvance(t, "t_finish_marking")
CoreStep_t_finish_marking(t) ==      \* domain.c:2295
  /\ At(t, "t_finish_marking") /\ Free(t) /\ mact[t] = "none"
  /\ CoreAdvance(t, "t_orphan_ephe")
CoreStep_t_orphan_ephe(t) ==         \* domain.c:2299
  /\ At(t, "t_orphan_ephe") /\ Free(t)
  /\ CoreAdvance(t, "t_orphan_final")
CoreStep_t_orphan_final(t) ==        \* domain.c:2300
  /\ At(t, "t_orphan_final") /\ Free(t)
  /\ CoreAdvance(t, "t_check_last")

\* domain.c:2306-2314: the last domain leaves the loop
caml_domain_terminate_CheckLast(t) ==
  /\ At(t, "t_check_last") /\ Free(t)
  /\ CoreAdvance(t, IF lastT[t] THEN "t_destroy_events" ELSE "t_check_done")

\* domain.c:2318-2319 marking_and_sweeping_done
CoreStep_t_check_done(t, done) ==
  /\ At(t, "t_check_done") /\ Free(t)
  /\ CoreAdvance(t, IF done THEN "t_orphan_heap" ELSE "t_finish_sweeping")

\* domain.c:2324 caml_orphan_shared_heap
caml_domain_terminate_OrphanHeap(t) ==
  /\ At(t, "t_orphan_heap") /\ Free(t)
  /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \ {"heap"}]
  /\ Goto(t, "t_lock")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>

\* domain.c:2329
caml_domain_terminate_Lock(t) ==
  /\ At(t, "t_lock") /\ Free(t) /\ adl = NoSlot
  /\ adl' = S(t)
  /\ Goto(t, "t_check_interrupts")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc /\ UC_stw_but_adl

\* domain.c:2341-2364: no interrupt queued: leave the STW participant set
caml_domain_terminate_LeaveStw(t) ==
  /\ At(t, "t_check_interrupts") /\ Free(t) /\ ~pending[S(t)]
  /\ finished' = [finished EXCEPT ![t] = TRUE]
  /\ terminating' = [terminating EXCEPT ![S(t)] = FALSE]
  /\ running' = [running EXCEPT ![S(t)] = FALSE]
  /\ region' = [region EXCEPT ![S(t)] = "stopped"]        \* stop_active_domain :2348
  /\ evUnpaired' = (evUnpaired \/ ~evSpawned[S(t)])        \* EV_DOMAIN_TERMINATE :2363
  /\ Goto(t, "t_unlock")
  /\ UNCHANGED <<mact, slotOf, parentOf, hs, dcFailed, lastT, stwsWaited>>
  /\ UNCHANGED <<pending, dlock, btMsg, btAlive, scanOwned, minorSince, evSpawned>>
  /\ UC_stw /\ UNCHANGED numRunning

\* domain.c:2341: an interrupt is queued: run another loop iteration
caml_domain_terminate_Retry(t) ==
  /\ At(t, "t_check_interrupts") /\ Free(t) /\ pending[S(t)]
  /\ CoreAdvance(t, "t_unlock")

\* domain.c:2365
caml_domain_terminate_Unlock(t) ==
  /\ At(t, "t_unlock") /\ adl = S(t)
  /\ adl' = NoSlot
  /\ Goto(t, IF finished[t] THEN "t_memprof_delete" ELSE "t_finish_sweeping")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_misc /\ UC_stw_but_adl

CoreStep_t_destroy_events(t) ==      \* domain.c:2368-2375 (last)
  /\ At(t, "t_destroy_events") /\ Free(t)
  /\ CoreAdvance(t, "t_memprof_delete")

\* domain.c:2392 caml_memprof_delete_domain: tables handed to the orphan list
CoreStep_t_memprof_delete(t) ==
  /\ At(t, "t_memprof_delete") /\ dlock[S(t)] = t
  /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = @ \ {"memprof"}]
  /\ Goto(t, "t_remove_roots")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>

CoreStep_t_remove_roots(t) ==        \* domain.c:2394-2395
  /\ At(t, "t_remove_roots") /\ dlock[S(t)] = t
  /\ CoreAdvance(t, "t_free_infos")

caml_domain_terminate_FreeInfos(t) ==  \* domain.c:2396-2400
  /\ At(t, "t_free_infos") /\ dlock[S(t)] = t
  /\ CoreAdvance(t, IF lastT[t] THEN "t_finalise_heap" ELSE "t_free_heap")

CoreStep_t_finalise_heap(t) ==       \* domain.c:2405-2414 (last)
  /\ At(t, "t_finalise_heap") /\ dlock[S(t)] = t
  /\ CoreAdvance(t, "t_free_heap")

caml_domain_terminate_FreeHeap(t) == \* domain.c:2415-2439
  /\ At(t, "t_free_heap") /\ dlock[S(t)] = t
  /\ scanOwned' = [scanOwned EXCEPT ![S(t)] = {}]
  /\ Goto(t, "t_terminate_bt")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btMsg, btAlive,
                 minorSince, evSpawned>>

\* domain.c:2444, :1270-1282 terminate_backup_thread
caml_domain_terminate_StopBt(t) ==
  /\ At(t, "t_terminate_bt") /\ dlock[S(t)] = t
  /\ btMsg' = [btMsg EXCEPT ![S(t)] = IF @ # "INIT" THEN "TERMINATE" ELSE @]
  /\ Goto(t, "t_unlock_dlock")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, dlock, btAlive, scanOwned,
                 minorSince, evSpawned>>

\* domain.c:2445
caml_domain_terminate_UnlockDomainLock(t) ==
  /\ At(t, "t_unlock_dlock") /\ dlock[S(t)] = t
  /\ dlock' = [dlock EXCEPT ![S(t)] = NoThr]
  /\ Goto(t, "t_dec_running")
  /\ UC_thread_but_pc /\ UC_stw /\ UC_misc
  /\ UNCHANGED <<region, running, terminating, pending, btMsg, btAlive, scanOwned,
                 minorSince, evSpawned>>

\* domain.c:2452-2453
CoreStep_t_dec_running(t) ==
  /\ At(t, "t_dec_running")
  /\ numRunning' = IF lastT[t] THEN numRunning ELSE numRunning - 1
  /\ Goto(t, "t_return")
  /\ UC_thread_but_pc /\ UC_slot /\ UC_stw /\ UNCHANGED evUnpaired

\* return to sync_and_terminate (domain.c:1390) or to the exit path
caml_domain_terminate_Return(t) ==
  /\ At(t, "t_return")
  /\ CoreAdvance(t, IF t = MainThr THEN "main_exit" ELSE "sat_unlock_mut")

(***************************************************************************)
(* Abstract steps for module-owned labels whose module is not enabled      *)
(***************************************************************************)
Core_DefaultStep(t) ==
  /\ ~ModuleOwned(pc[t])
  /\ \/ CoreStep_dc_init_memprof(t, TRUE)
     \/ CoreStep_dc_init_major(t, TRUE)
     \/ CoreStep_dc_init_roots(t)
     \/ CoreStep_dcf_remove_root(t)
     \/ CoreStep_dcf_teardown_major(t)
     \/ CoreStep_dcf_memprof_delete(t)
     \/ CoreStep_dtf_ev_spawn(t)
     \/ CoreStep_sat_unlock_mut(t)
     \/ CoreStep_dtf_free_ml(t)
     \/ CoreStep_t_finish_sweeping(t)
     \/ CoreStep_t_finish_major_cycle(t)
     \/ CoreStep_t_finish_marking(t)
     \/ CoreStep_t_orphan_ephe(t)
     \/ CoreStep_t_orphan_final(t)
     \/ CoreStep_t_check_done(t, TRUE)
     \/ CoreStep_t_destroy_events(t)
     \/ CoreStep_t_memprof_delete(t)
     \/ CoreStep_t_remove_roots(t)
     \/ CoreStep_t_finalise_heap(t)
     \/ CoreStep_t_dec_running(t)

\* FAULT (§3.3 malloc failure) at module-owned creation labels, abstract form
\* (No dc_init_memprof branch: caml_memprof_new_domain allocates with the
\* raising caml_stat_alloc, memprof.c:1328, so its NULL return and
\* domain_create's init_memprof_failure unwind, domain.c:906-909, are dead
\* code; the failure crashes the process instead, MI-3, Memprof_FaultNewDomain.)
Core_DefaultFault(t) ==
  /\ ~ModuleOwned(pc[t])
  /\ CoreStep_dc_init_major(t, FALSE)

(***************************************************************************)
(* Next-state relation of Core                                             *)
(***************************************************************************)
Core_ThreadStep(t) ==
  \/ domain_create_Lock(t) \/ domain_create_NoLeader(t)
  \/ domain_create_CondWait(t) \/ domain_create_CondWake(t)
  \/ domain_create_Suspend(t) \/ domain_create_SuspWake(t)
  \/ \E s \in Slot : domain_create_Park(t, s)
  \/ domain_create_ParkFail(t)
  \/ domain_create_AllocState(t) \/ domain_create_DomainLock(t)
  \/ domain_create_InitRunning(t)
  \/ domain_create_InitTables(t, TRUE) \/ domain_create_InitHeap(t, TRUE)
  \/ domain_create_InitArena(t, TRUE) \/ domain_create_InitStack(t, TRUE)
  \/ domain_create_Activate(t) \/ domain_create_Unlock(t)
  \/ domain_create_FreeArena(t) \/ domain_create_OrphanHeap(t)
  \/ domain_create_FreeTables(t) \/ domain_create_UnlockDomainLock(t)
  \/ domain_create_DecRunning(t) \/ domain_create_StopParked(t)
  \/ domain_thread_func_HandshakeFail(t) \/ domain_thread_func_Handshake(t)
  \/ domain_thread_func_InstallBt(t) \/ domain_thread_func_InitHook(t)
  \/ sync_and_terminate_MakeFinished(t) \/ sync_and_terminate_SyncResult(t)
  \/ sync_result_EnterBlocking(t) \/ sync_result_BtEnter(t) \/ sync_result_Lock(t)
  \/ Core_TermStepInterrupt(t)
  \/ caml_domain_terminate_Start(t)
  \/ caml_domain_terminate_EmptyMinor(t) \/ caml_domain_terminate_EmptyMinorLoop(t)
  \/ caml_domain_terminate_CheckLast(t) \/ caml_domain_terminate_OrphanHeap(t)
  \/ caml_domain_terminate_Lock(t) \/ caml_domain_terminate_LeaveStw(t)
  \/ caml_domain_terminate_Retry(t) \/ caml_domain_terminate_Unlock(t)
  \/ caml_domain_terminate_FreeInfos(t) \/ caml_domain_terminate_FreeHeap(t)
  \/ caml_domain_terminate_StopBt(t) \/ caml_domain_terminate_UnlockDomainLock(t)
  \/ caml_domain_terminate_Return(t)
  \/ Core_DefaultStep(t)
  \* mutator-level
  \/ caml_handle_gc_interrupt(t)
  \/ caml_enter_blocking_section(t)
  \/ caml_leave_blocking_section_BtEnter(t)
  \/ caml_leave_blocking_section_Lock(t)
  \/ caml_empty_minor_heaps_once_Start(t)
  \/ caml_empty_minor_heaps_once_Loop(t)
  \/ caml_domain_spawn_InstallBt(t)
  \/ caml_domain_spawn_Begin(t)
  \/ caml_domain_spawn_Register_Abstract(t)
  \/ \E c \in Thr : caml_domain_spawn_Create(t, c)
  \/ \E c \in Thr : caml_domain_spawn_Handshake(t, c)
  \/ \E c \in Thr : caml_domain_spawn_Join(t, c)

\* Steps the code always continues with once enabled (used for weak
\* fairness in liveness checks): every lifecycle step, the STW protocol,
\* servicing an interrupt at a poll point (the compiler inserts poll points
\* in every loop and allocation, domain.c:109-112; caml_handle_gc_interrupt
\* domain.c:2160-2172), returning from a blocking call, and the spawn
\* handshake once begun. Starting optional mutator work (spawning, a
\* blocking call, a forced minor GC) is not included.
Core_ProgressStep(t) ==
  /\ ~(pc[t] = "run" /\ mact[t] = "none")
  /\ Core_ThreadStep(t)
Core_PollStep(t) == caml_handle_gc_interrupt(t)

Core_SlotStep(s) ==
  \/ StwStep(s)
  \/ backup_thread_func_Serve(s)
  \/ backup_thread_func_Unlock(s)
  \/ backup_thread_func_Exit(s)

Core_Next ==
  \/ \E t \in Thr : Core_ThreadStep(t)
  \/ \E s \in Slot : Core_SlotStep(s)

(* Fault actions (§3.3), bounded by the MC layer *)
Core_FaultSpawnBt(t) == caml_domain_spawn_BtFail(t)              \* thread creation
Core_FaultSpawnThread(t) == caml_domain_spawn_CreateFail(t)      \* thread creation
Core_FaultInstallBt(t) == domain_thread_func_InstallBtFail(t)    \* thread creation
Core_FaultMalloc(t) ==                                           \* malloc failure
  \/ domain_create_AllocStateFail(t)
  \/ domain_create_InitTables(t, FALSE) \/ domain_create_InitHeap(t, FALSE)
  \/ domain_create_InitArena(t, FALSE) \/ domain_create_InitStack(t, FALSE)
  \/ Core_DefaultFault(t)
Core_FaultTerminate(t) == domain_thread_func_Finish(t)           \* domain termination

Core_Fault ==
  \E t \in Thr :
    \/ Core_FaultSpawnBt(t) \/ Core_FaultSpawnThread(t) \/ Core_FaultInstallBt(t)
    \/ Core_FaultMalloc(t) \/ Core_FaultTerminate(t)

(***************************************************************************)
(* Invariants owned by Core                                                *)
(***************************************************************************)
\* Structural: at most one STW leader, participants were active when it began
Core_LeaderConsistent ==
  stwLeader # NoSlot => (stwKind # "none" /\ stwLeader \in stwParticipants)

\* Structural: active region <=> running (check_stw_domains, domain.c:273-290;
\* DEBUG check at domain.c:1897-1906)
Core_ActiveIsRunning == \A s \in Slot : (region[s] = "active") = running[s]

\* Brief §5 StwVisitsAllOwnedState (Scenario 1, ledger D-2, MC-1): while a
\* scanning STW callback runs, every slot still holding heap-referencing
\* per-domain state is a participant of that section.
StwVisitsAllOwnedState ==
  (\E x \in Slot : spc[x] \in {"s_cb", "h_cb"}) /\ stwKind \in ScanKinds
    => \A s \in Slot : scanOwned[s] # {} => s \in stwParticipants

\* MI-1 [bug] (Scenario 1): backup_thread_running(di) (domain.c:414-417,
\* msg != BT_INIT) is how the runtime decides that a backup thread serves
\* the domain while it blocks (caml_domain_spawn :1507, install :1241,
\* caml_bt_exit_ocaml): it must mean that such a thread exists.
BtRunningMeansThread == \A s \in Slot : btMsg[s] # "INIT" => btAlive[s]

\* Brief §5 LifecycleEventsBalanced, domain part (Scenario 1, ledger D-3):
\* runtime_events.mli:48-51 pairs EV_DOMAIN_SPAWN and EV_DOMAIN_TERMINATE
DomainEventsPaired == ~evUnpaired
=============================================================================
