------------------------------ MODULE NonBlock ------------------------------
(***************************************************************************)
(* Scenario 3 (ledger D-6, brief §6.1 MC-3, §5 NoGcInsideNoGcRegion):      *)
(* a runtime lock that releases the domain lock where the caller assumes   *)
(* no GC.                                                                  *)
(*                                                                         *)
(* caml_plat_lock_non_blocking (runtime/caml/platform.h:710-716):          *)
(*   if (!caml_plat_try_lock(m)) caml_plat_lock_non_blocking_actual(m);   *)
(* caml_plat_lock_non_blocking_actual (runtime/unix.c:655-663):            *)
(*   caml_enter_blocking_section_no_pending();   (signals.c:195-198)       *)
(*   pthread_mutex_lock(m);                                                *)
(*   caml_leave_blocking_section();              (signals.c:200-225)       *)
(* While the thread waits, its domain lock is free, so the backup thread   *)
(* (domain.c:1185-1196) serves an STW request on the thread's slot: a      *)
(* minor GC (or a cycle start / compaction) scans and moves the thread's   *)
(* stack and young values.                                                 *)
(*                                                                         *)
(* The call sites are modelled as caller kinds (constant NonBlock_Kinds).  *)
(* Each kind names the mutex it takes and whether the caller holds an      *)
(* unrooted value, or sits at a call site without a frame descriptor,      *)
(* across the call (code reading, cited per kind below). The model makes   *)
(* the GC-during-wait reachable or not; the per-site rootedness is a code  *)
(* fact recorded in NonBlock_Unrooted.                                     *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    NonBlock_Kinds      \* caller kinds enabled in this run (subset of NonBlock_AllKinds)

(* All modelled call sites of caml_plat_lock_non_blocking (and the same    *)
(* try-lock-then-blocking-section pattern of Mutex.lock), at bbe7532598.   *)
NonBlock_AllKinds == {
  \* caml_named_value (callback.c:423-434) callers
  "bound_nodescr",   \* caml_exception_array_bound_error fail_nat.c:154-167 from
                     \* caml_array_bound_error_asm (fail_nat.c:170-180), reached by
                     \* the shared call to caml_ml_array_bound_error (amd64.S:1363-1371)
                     \* whose return address has no frame descriptor (no -g,
                     \* amd64/power/s390x): fiber.c:295-297 dereferences NULL
  "bound_descr",     \* same path with -g, or arm64/riscv: descriptor with an empty
                     \* live set, the frame's live values are neither scanned nor
                     \* updated (stale root)
  "unix_error",      \* caml_unix_error unixsupport_unix.c:291-306: CAMLparam0 (:293),
                     \* [cmdarg] unregistered, read at :306 after the lookup at :300
  "fatal_uncaught",  \* caml_fatal_uncaught_exception printexc.c:139-154: [exn]
                     \* unrooted across the lookup at :144, passed on at :154
  "intern_rec",      \* intern.c:797-798: lookup in the middle of intern_rec, with
                     \* half-built blocks and raw [dest] pointers live (latent:
                     \* only when Debugger.function_placeholder is registered)
  "register_named",  \* caml_register_named_value callback.c:387-420: CAMLparam2
                     \* (:389), [name] reset at :395 and re-read from [vname]: safe
  "lookup_rooted",   \* lookups whose callers hold no unrooted value: fiber.c:761
                     \* (caml_make_unhandled_effect_exn roots [effect], CAMLparam1
                     \* :781), printexc.c:125 (only a C string live),
                     \* startup_aux.c:227 (no value live): safe
  \* other caml_plat_lock_non_blocking sites
  "channel",         \* caml_channel_lock io.c:89-93, called from every io.c channel
                     \* primitive (:659, :736, :781, ..., :1116), extern.c:1035,
                     \* intern.c:1092, md5.c:53, and re-taken in check_pending
                     \* io.c:132: every caller roots its values with CAMLparamN
                     \* and holds only the malloc'd [struct channel *]: safe
  "term_sync",       \* sync_result domain.c:1355-1376: CAMLparam2(term_sync, res)
                     \* (:1357), the mutex pointer is malloc'd (domain.c:1137,
                     \* sync.h:34): safe
  \* same pattern, not caml_plat_lock_non_blocking
  "ocaml_mutex"      \* Mutex.lock = caml_ml_mutex_lock sync.c:114-128 (try-lock,
                     \* then caml_enter_blocking_section): CAMLparam1(wrapper), the
                     \* caller is OCaml code with a frame descriptor. Used by Dynlink
                     \* (dynlink_common.ml:94, byte/dynlink.ml:107), Event
                     \* (event.ml:84, :163), Domain.join (domain.ml:291-296): safe
}

ASSUME NonBlock_Kinds \subseteq NonBlock_AllKinds

NonBlock_Locks == {"named_value", "channel", "term_sync", "ocaml_mutex"}

\* The mutex each caller kind takes
NonBlock_LockOf(k) ==
  CASE k = "channel" -> "channel"
    [] k = "term_sync" -> "term_sync"
    [] k = "ocaml_mutex" -> "ocaml_mutex"
    [] OTHER -> "named_value"            \* callback.c:370 named_value_lock

\* Caller holds an unrooted value or sits at a call site without frame
\* descriptor across the lock (citations in NonBlock_AllKinds)
NonBlock_Unrooted(k) ==
  k \in {"bound_nodescr", "bound_descr", "unix_error", "fatal_uncaught", "intern_rec"}

\* Process-wide lookup caches checked before the lookup:
\* fail_nat.c:156-157/:165 (also filled by the C-side caml_array_bound_error,
\* fail.c:143-146), unixsupport_unix.c:298-304
NonBlock_CacheOf(k) ==
  CASE k \in {"bound_nodescr", "bound_descr"} -> "bound"
    [] k = "unix_error" -> "unix"
    [] OTHER -> "none"

\* The critical section contains a GC point: channel primitives poll in
\* check_pending (io.c:120-134) and block in caml_read_fd/caml_write_fd
\* (unix.c:90-118); a term_sync holder keeps the mutex across
\* caml_domain_terminate (domain.c:1385-1396); OCaml code between Mutex.lock
\* and Mutex.unlock polls. The named_value_lock critical sections
\* (callback.c:394-418, :425-433) contain none.
NonBlock_CritPoll(k) == k \in {"channel", "term_sync", "ocaml_mutex"}

\* STW callbacks that scan (and may move) a participant's stack and young
\* values: Core's ScanKinds (minor GC minor_gc.c:567-569, cycle start and
\* compaction major_gc.c:2033-2068, shared_heap.c:1122-1126)
NonBlock_DangerKinds == ScanKinds

VARIABLES
    NonBlock_owner,   \* owner of each modelled mutex (pthread mutex state)
    NonBlock_kind,    \* caller kind of the thread's current call, or "none"
    NonBlock_noGc,    \* thread is inside its caller's no-GC region
    NonBlock_cache    \* filled lookup caches (fail_nat.c:156, unixsupport_unix.c:289)

NonBlock_vars == <<NonBlock_owner, NonBlock_kind, NonBlock_noGc, NonBlock_cache>>
NonBlock_FairVars == <<core_vars, NonBlock_vars>>

NonBlock_TypeOK ==
  /\ NonBlock_owner \in [NonBlock_Locks -> Thr \cup {NoThr}]
  /\ NonBlock_kind \in [Thr -> NonBlock_AllKinds \cup {"none"}]
  /\ NonBlock_noGc \in [Thr -> BOOLEAN]
  /\ NonBlock_cache \subseteq {"bound", "unix"}

NonBlock_Init ==
  /\ NonBlock_owner = [l \in NonBlock_Locks |-> NoThr]
  /\ NonBlock_kind = [t \in Thr |-> "none"]
  /\ NonBlock_noGc = [t \in Thr |-> FALSE]
  /\ NonBlock_cache = {}

(* mact values of this module (the sub-pc of a thread inside a call) *)
\* "NonBlock:slow"   try-lock failed, about to enter the blocking section
\* "NonBlock:wait"   domain lock released, blocked in pthread_mutex_lock
\* "NonBlock:bt"     mutex taken, about to run caml_bt_enter_ocaml
\* "NonBlock:acq"    caml_bt_enter_ocaml done, blocking on the domain lock
\* "NonBlock:locked" mutex and domain lock held (critical section)
NonBlock_Acts == {"NonBlock:slow", "NonBlock:wait", "NonBlock:bt", "NonBlock:acq",
                  "NonBlock:locked"}

(***************************************************************************)
(* Actions                                                                 *)
(***************************************************************************)
\* The caller reaches the lock with the domain lock held (platform.h:101-103)
\* and tries it: caml_plat_try_lock (platform.h:712, :688-697). Callers with
\* a process-wide cache only get here while the cache is empty
\* (fail_nat.c:155-157, unixsupport_unix.c:298-299).
NonBlock_TryLock(t, k) ==
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ k \in NonBlock_Kinds
  /\ NonBlock_CacheOf(k) \notin NonBlock_cache
  /\ NonBlock_kind' = [NonBlock_kind EXCEPT ![t] = k]
  /\ NonBlock_noGc' = [NonBlock_noGc EXCEPT ![t] = NonBlock_Unrooted(k)]
  /\ LET l == NonBlock_LockOf(k) IN
     IF NonBlock_owner[l] = NoThr
       THEN \* platform.h:712 try-lock succeeds
            /\ NonBlock_owner' = [NonBlock_owner EXCEPT ![l] = t]
            /\ Core_SetActFrame(t, "NonBlock:locked")
       ELSE \* platform.h:712 EBUSY -> caml_plat_lock_non_blocking_actual
            /\ UNCHANGED NonBlock_owner
            /\ Core_SetActFrame(t, "NonBlock:slow")
  /\ UNCHANGED NonBlock_cache

\* unix.c:658 caml_enter_blocking_section_no_pending -> hook
\* caml_enter_blocking_section_default (signals.c:154-158): caml_bt_exit_ocaml
\* (domain.c:2224-2236) then caml_release_domain_lock (domain.c:2217-2222).
\* (For "ocaml_mutex", sync.c:123 calls the full caml_enter_blocking_section,
\* whose pending-action processing (signals.c:176-184) is the Signals module's.)
NonBlock_EnterBlocking(t) ==
  /\ mact[t] = "NonBlock:slow"
  /\ Core_ReleaseDomainLock(t, "NonBlock:wait")
  /\ UNCHANGED NonBlock_vars

\* unix.c:659 pthread_mutex_lock(m): blocks until the holder unlocks
NonBlock_MutexLock(t) ==
  /\ mact[t] = "NonBlock:wait"
  /\ LET l == NonBlock_LockOf(NonBlock_kind[t]) IN
     /\ NonBlock_owner[l] = NoThr
     /\ NonBlock_owner' = [NonBlock_owner EXCEPT ![l] = t]
  /\ Core_SetActFrame(t, "NonBlock:bt")
  /\ UNCHANGED <<NonBlock_kind, NonBlock_noGc, NonBlock_cache>>

\* unix.c:660 caml_leave_blocking_section -> hook (signals.c:160-164) first
\* half: caml_bt_enter_ocaml (domain.c:2206-2215)
NonBlock_LeaveBtEnter(t) ==
  /\ mact[t] = "NonBlock:bt"
  /\ Core_BtEnterOcaml(t, "NonBlock:acq")
  /\ UNCHANGED NonBlock_vars

\* second half: caml_acquire_domain_lock (domain.c:2199-2204), blocking
\* while the backup thread holds the domain lock (domain.c:1191-1193).
\* (signals.c:221-222 sets action_pending if a signal is pending: Signals'.)
NonBlock_LeaveAcquire(t) ==
  /\ mact[t] = "NonBlock:acq"
  /\ Core_AcquireDomainLock(t, "NonBlock:locked")
  /\ UNCHANGED NonBlock_vars

\* A GC point inside the critical section (NonBlock_CritPoll): an STW
\* interrupt is served in place, mutex still held (Core_PollFrame).
NonBlock_CriticalPoll(t) ==
  /\ mact[t] = "NonBlock:locked"
  /\ NonBlock_CritPoll(NonBlock_kind[t])
  /\ Core_PollFrame(t)
  /\ UNCHANGED NonBlock_vars

\* Unlock and return to the caller (callback.c:419/:430/:434, io.c:97,
\* sync.c:136); the caller then leaves its no-GC region (fail_nat.c:165-166
\* raise; unixsupport_unix.c:304-306; printexc.c:154; intern.c:799-) and a
\* caching caller stores the cache (fail_nat.c:165, unixsupport_unix.c:304).
NonBlock_Unlock(t) ==
  /\ mact[t] = "NonBlock:locked" /\ Free(t)
  /\ LET k == NonBlock_kind[t] IN
     /\ NonBlock_owner' = [NonBlock_owner EXCEPT ![NonBlock_LockOf(k)] = NoThr]
     /\ NonBlock_cache' = IF NonBlock_CacheOf(k) = "none" THEN NonBlock_cache
                          ELSE NonBlock_cache \cup {NonBlock_CacheOf(k)}
  /\ NonBlock_kind' = [NonBlock_kind EXCEPT ![t] = "none"]
  /\ NonBlock_noGc' = [NonBlock_noGc EXCEPT ![t] = FALSE]
  /\ Core_SetActFrame(t, "none")

NonBlock_ThreadStep(t) ==
  \/ NonBlock_EnterBlocking(t)
  \/ NonBlock_MutexLock(t)
  \/ NonBlock_LeaveBtEnter(t)
  \/ NonBlock_LeaveAcquire(t)
  \/ NonBlock_CriticalPoll(t)
  \/ NonBlock_Unlock(t)

NonBlock_Next ==
  \E t \in Thr :
    \/ \E k \in NonBlock_Kinds : NonBlock_TryLock(t, k)
    \/ NonBlock_ThreadStep(t)

NonBlock_Fault == FALSE

\* Weak fairness on the in-flight steps of a call (a started call runs to
\* its end when it can); none on starting a call (workload).
NonBlock_Fairness == \A t \in Thr : WF_NonBlock_FairVars(NonBlock_ThreadStep(t))

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
\* Brief §5 NoGcInsideNoGcRegion (Scenario 3, ledger D-6, MC-3): no STW
\* callback that scans or moves a participant's stack and young values
\* runs on the slot of a thread that is inside its caller's no-GC region.
NonBlock_NoGcInsideNoGcRegion ==
  \A t \in Thr :
    ~ ( /\ NonBlock_noGc[t]
        /\ S(t) # NoSlot
        /\ spc[S(t)] \in {"s_cb", "h_cb"}
        /\ stwKind \in NonBlock_DangerKinds )

\* Structural: a mutex is owned only by a thread past its pthread_mutex_lock
\* for that mutex
NonBlock_OwnerConsistent ==
  \A l \in NonBlock_Locks :
    NonBlock_owner[l] # NoThr =>
      /\ NonBlock_LockOf(NonBlock_kind[NonBlock_owner[l]]) = l
      /\ mact[NonBlock_owner[l]] \in {"NonBlock:bt", "NonBlock:acq", "NonBlock:locked"}

\* Structural (platform.h:81-114 lock rule): a thread waits on the mutex only
\* without its domain lock
NonBlock_WaitWithoutDomainLock ==
  \A t \in Thr :
    mact[t] \in {"NonBlock:wait", "NonBlock:bt", "NonBlock:acq"} =>
      (S(t) # NoSlot /\ dlock[S(t)] # t)

\* Structural: a thread is in a call iff its activity belongs to this module
NonBlock_KindConsistent ==
  \A t \in Thr : (NonBlock_kind[t] # "none") <=> (mact[t] \in NonBlock_Acts)
=============================================================================
