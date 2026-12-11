---------------------------- MODULE RuntimeEvents ----------------------------
(***************************************************************************)
(* Scenario 11: runtime-events ring lifecycle and consumers                *)
(* (ocaml-specular @ bbe7532598). Ledger rows D-30, D-31; brief MC-11;     *)
(* brief section 5 LifecycleEventsBalanced (pause/resume part; Core's      *)
(* DomainEventsPaired covers the spawn/terminate pairing) and              *)
(* CursorEventuallyValid.                                                  *)
(*                                                                         *)
(* Producer: the domain threads of Core. Mutator activities (prefix        *)
(* "RuntimeEvents:") run Runtime_events.start / pause / resume; the STW    *)
(* callbacks of kinds "re_create" / "re_teardown" (Core CbDuties) run the  *)
(* create and teardown bodies behind Caml_global_barrier_if_final; the     *)
(* lifecycle labels dtf_ev_spawn and t_destroy_events are owned here.      *)
(* Consumer: an external monitor process (its own actor, no domain lock,   *)
(* no STW) that maps <pid>.events, snapshots the header once and polls.    *)
(*                                                                         *)
(* The file is one path (<dir>/<pid>.events, runtime_events.c:268-289).    *)
(* It is either absent, created with size 0 (open O_CREAT, :358-359, no    *)
(* O_TRUNC), sized (ftruncate :366; zero-filled when new), or unlinked     *)
(* (teardown with remove_file, :184-186). A consumer mapping outlives an   *)
(* unlink (it maps the inode). A file left by an earlier process with the  *)
(* same pid (killed, or OCAML_RUNTIME_EVENTS_PRESERVE, :126-131) is        *)
(* reopened in place: RuntimeEvents_StaleFile.                             *)
(*                                                                         *)
(* Abstractions: write_to_ring (:560-702) is one step that appends one     *)
(* event to the writer's ring and publishes ring_tail (:701-702); ring     *)
(* overwrite (head advance, :656-677) is not modelled (the workload is far *)
(* below ring capacity), so ring_head stays 0 and lost-event reports do    *)
(* not occur. The header is written in three groups of stores; a          *)
(* consumer snapshot (:279, a struct copy) sees the groups written so far. *)
(* User-event name registration (:435-440) is not modelled.                *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    RuntimeEvents_MaxOps,     \* Runtime_events.start/pause/resume calls (workload)
    RuntimeEvents_Preserve,   \* OCAML_RUNTIME_EVENTS_PRESERVE set (:126-131)
    RuntimeEvents_StaleFile   \* <pid>.events left by an earlier process exists

ASSUME RuntimeEvents_MaxOps \in Nat
ASSUME RuntimeEvents_Preserve \in BOOLEAN /\ RuntimeEvents_StaleFile \in BOOLEAN

RuntimeEvents_EvKinds == {"old", "start", "stop", "pause", "resume", "spawn", "fork"}
RuntimeEvents_Act(k) == "RuntimeEvents:" \o k

VARIABLES
    \* producer globals (runtime_events.c:119-120, :98-101)
    RuntimeEvents_enabled,   \* runtime_events_enabled
    RuntimeEvents_paused,    \* runtime_events_paused
    RuntimeEvents_mapped,    \* current_metadata != NULL (this process's mapping)
    \* the file as the consumer can see it
    RuntimeEvents_fstate,    \* "absent","empty","sized","unlinked"
    RuntimeEvents_hdr,       \* header groups written: 0 none, 1 :389-390,
                             \* 2 :391-395, 3 :396-404 (complete)
    RuntimeEvents_ring,      \* per slot: ring data, a sequence of event kinds
    RuntimeEvents_tail,      \* per slot: ring_tail (runtime_events.h:231-237)
    \* STW callbacks: Caml_global_barrier_if_final (domain.h:246-261,
    \* domain.c:1577-1631), keyed by slot
    RuntimeEvents_cbPc,      \* per slot: step inside the callback
    RuntimeEvents_bArr,      \* slots arrived at the global barrier
    RuntimeEvents_bSense,    \* barrier sense
    RuntimeEvents_mySense,   \* per slot: sense seen at arrival
    \* mutator activities and the destroy loop
    RuntimeEvents_tpc,       \* per thread: step
    RuntimeEvents_ops,       \* API calls made (workload counter)
    \* the external consumer (runtime_events_consumer.c)
    RuntimeEvents_cSt,       \* "none","mapped","open"
    RuntimeEvents_cSnap,     \* cursor->metadata: header groups in the snapshot
    RuntimeEvents_cPos,      \* per slot: cursor->current_positions
    RuntimeEvents_cRes,      \* result of the last read_poll: "none","ok","corrupt"
    \* ghosts
    RuntimeEvents_annState,  \* ring state announced by the last ring lifecycle
                             \* event written: "off","active","paused"
    RuntimeEvents_reused,    \* this process reopened an existing file (:358-359)
    RuntimeEvents_cLastOld,  \* the consumer's last delivered event was an earlier process's
    RuntimeEvents_cStale,    \* it delivered such an event after the file was reopened
    RuntimeEvents_cSkip,     \* it delivered a new event with new events before it unread
    RuntimeEvents_badTd,     \* a teardown ran with no mapping
    RuntimeEvents_badWrite   \* write_to_ring ran with no mapping

RuntimeEvents_vars == <<RuntimeEvents_enabled, RuntimeEvents_paused, RuntimeEvents_mapped,
    RuntimeEvents_fstate, RuntimeEvents_hdr, RuntimeEvents_ring, RuntimeEvents_tail,
    RuntimeEvents_cbPc, RuntimeEvents_bArr, RuntimeEvents_bSense, RuntimeEvents_mySense,
    RuntimeEvents_tpc, RuntimeEvents_ops,
    RuntimeEvents_cSt, RuntimeEvents_cSnap, RuntimeEvents_cPos, RuntimeEvents_cRes,
    RuntimeEvents_annState, RuntimeEvents_reused, RuntimeEvents_cLastOld, RuntimeEvents_cStale,
    RuntimeEvents_cSkip, RuntimeEvents_badTd, RuntimeEvents_badWrite>>
RuntimeEvents_FairVars == <<core_vars, RuntimeEvents_vars>>

RuntimeEvents_CbLabels == {"arrive", "wait",
  "cr_open", "cr_trunc", "cr_hdr1", "cr_hdr2", "cr_hdr3", "cr_rings",
  "cr_enable", "cr_unpause", "cr_start_ev", "td_unmap", "td_disable", "release"}
RuntimeEvents_BodyLabels == RuntimeEvents_CbLabels \ {"arrive", "wait", "release"}
RuntimeEvents_TLabels == {"idle", "st_try", "st_wait",
  "pa_cas", "pa_lc", "pa_write", "rs_cas", "rs_lc", "rs_write", "de_try", "de_wait"}

RuntimeEvents_OldRing(s) == IF RuntimeEvents_StaleFile /\ s = MainSlot
                            THEN <<"old", "old">> ELSE <<>>

RuntimeEvents_TypeOK ==
  /\ RuntimeEvents_enabled \in BOOLEAN /\ RuntimeEvents_paused \in BOOLEAN
  /\ RuntimeEvents_mapped \in BOOLEAN
  /\ RuntimeEvents_fstate \in {"absent", "empty", "sized", "unlinked"}
  /\ RuntimeEvents_hdr \in 0..3
  /\ RuntimeEvents_ring \in [Slot -> Seq(RuntimeEvents_EvKinds)]
  /\ RuntimeEvents_tail \in [Slot -> Nat]
  /\ RuntimeEvents_cbPc \in [Slot -> RuntimeEvents_CbLabels]
  /\ RuntimeEvents_bArr \subseteq Slot
  /\ RuntimeEvents_bSense \in BOOLEAN
  /\ RuntimeEvents_mySense \in [Slot -> BOOLEAN]
  /\ RuntimeEvents_tpc \in [Thr -> RuntimeEvents_TLabels]
  /\ RuntimeEvents_ops \in 0..RuntimeEvents_MaxOps
  /\ RuntimeEvents_cSt \in {"none", "mapped", "open"}
  /\ RuntimeEvents_cSnap \in 0..3
  /\ RuntimeEvents_cPos \in [Slot -> Nat]
  /\ RuntimeEvents_cRes \in {"none", "ok", "corrupt"}
  /\ RuntimeEvents_annState \in {"off", "active", "paused"}
  /\ RuntimeEvents_reused \in BOOLEAN /\ RuntimeEvents_cLastOld \in BOOLEAN
  /\ RuntimeEvents_cStale \in BOOLEAN /\ RuntimeEvents_cSkip \in BOOLEAN
  /\ RuntimeEvents_badTd \in BOOLEAN /\ RuntimeEvents_badWrite \in BOOLEAN

RuntimeEvents_Init ==
  /\ RuntimeEvents_enabled = FALSE /\ RuntimeEvents_paused = FALSE
  /\ RuntimeEvents_mapped = FALSE
  /\ RuntimeEvents_fstate = IF RuntimeEvents_StaleFile THEN "sized" ELSE "absent"
  /\ RuntimeEvents_hdr = IF RuntimeEvents_StaleFile THEN 3 ELSE 0
  /\ RuntimeEvents_ring = [s \in Slot |-> RuntimeEvents_OldRing(s)]
  /\ RuntimeEvents_tail = [s \in Slot |-> Len(RuntimeEvents_OldRing(s))]
  /\ RuntimeEvents_cbPc = [s \in Slot |-> "arrive"]
  /\ RuntimeEvents_bArr = {} /\ RuntimeEvents_bSense = FALSE
  /\ RuntimeEvents_mySense = [s \in Slot |-> FALSE]
  /\ RuntimeEvents_tpc = [t \in Thr |-> "idle"]
  /\ RuntimeEvents_ops = 0
  /\ RuntimeEvents_cSt = "none" /\ RuntimeEvents_cSnap = 0
  /\ RuntimeEvents_cPos = [s \in Slot |-> 0]
  /\ RuntimeEvents_cRes = "none"
  /\ RuntimeEvents_annState = "off"
  /\ RuntimeEvents_reused = FALSE /\ RuntimeEvents_cLastOld = FALSE
  /\ RuntimeEvents_cStale = FALSE /\ RuntimeEvents_cSkip = FALSE
  /\ RuntimeEvents_badTd = FALSE /\ RuntimeEvents_badWrite = FALSE

(***************************************************************************)
(* Frames and helpers                                                      *)
(***************************************************************************)
RuntimeEvents_UC_prod == UNCHANGED <<RuntimeEvents_enabled, RuntimeEvents_paused, RuntimeEvents_mapped>>
RuntimeEvents_UC_file == UNCHANGED <<RuntimeEvents_fstate, RuntimeEvents_hdr, RuntimeEvents_ring,
                          RuntimeEvents_tail>>
RuntimeEvents_UC_cb == UNCHANGED <<RuntimeEvents_cbPc, RuntimeEvents_bArr, RuntimeEvents_bSense,
                        RuntimeEvents_mySense>>
RuntimeEvents_UC_thr == UNCHANGED <<RuntimeEvents_tpc, RuntimeEvents_ops>>
RuntimeEvents_UC_cons == UNCHANGED <<RuntimeEvents_cSt, RuntimeEvents_cSnap, RuntimeEvents_cPos,
                          RuntimeEvents_cRes, RuntimeEvents_cLastOld, RuntimeEvents_cStale,
                          RuntimeEvents_cSkip>>
RuntimeEvents_UC_ghost == UNCHANGED <<RuntimeEvents_annState, RuntimeEvents_reused,
                           RuntimeEvents_badTd, RuntimeEvents_badWrite>>

\* ring_is_active (:507-511)
RuntimeEvents_Active == RuntimeEvents_enabled /\ ~RuntimeEvents_paused

\* write_to_ring (:560-702) of event e by domain s (Caml_state->id): one step
RuntimeEvents_Write(s, e) ==
  /\ RuntimeEvents_ring' = [RuntimeEvents_ring EXCEPT ![s] =
        IF RuntimeEvents_tail[s] < Len(@) THEN [@ EXCEPT ![RuntimeEvents_tail[s] + 1] = e]
        ELSE Append(@, e)]
  /\ RuntimeEvents_tail' = [RuntimeEvents_tail EXCEPT ![s] = @ + 1]
  /\ RuntimeEvents_badWrite' = (RuntimeEvents_badWrite \/ ~RuntimeEvents_mapped)
  /\ UNCHANGED <<RuntimeEvents_fstate, RuntimeEvents_hdr, RuntimeEvents_reused>>

RuntimeEvents_Go(t, l) == RuntimeEvents_tpc' = [RuntimeEvents_tpc EXCEPT ![t] = l]
RuntimeEvents_CbGo(s, l) == RuntimeEvents_cbPc' = [RuntimeEvents_cbPc EXCEPT ![s] = l]

\* a thread of the domain may run mutator C code (holds the domain lock,
\* no STW on its slot)
RuntimeEvents_Mut(t) == pc[t] = "run" /\ Free(t)

(***************************************************************************)
(* caml_runtime_events_start (:481-485), from Runtime_events.start         *)
(***************************************************************************)
\* :482 while (!enabled)
RuntimeEvents_start_Check(t) ==
  /\ RuntimeEvents_Mut(t) /\ mact[t] = "none" /\ RuntimeEvents_tpc[t] = "idle"
  /\ RuntimeEvents_ops < RuntimeEvents_MaxOps
  /\ ~RuntimeEvents_enabled
  /\ RuntimeEvents_ops' = RuntimeEvents_ops + 1
  /\ RuntimeEvents_Go(t, "st_try")
  /\ Core_SetActFrame(t, RuntimeEvents_Act("start"))
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* :483 caml_try_run_on_all_domains(&stw_create_runtime_events, ...)
RuntimeEvents_start_TryRun(t) ==
  /\ RuntimeEvents_Mut(t) /\ RuntimeEvents_tpc[t] = "st_try"
  /\ Core_StwCallFrame(t, S(t), "re_create", "idle")
  /\ RuntimeEvents_Go(t, "st_wait")
  /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* returned from the try (led it or served another): :482 re-check
RuntimeEvents_start_Loop(t) ==
  /\ RuntimeEvents_Mut(t) /\ RuntimeEvents_tpc[t] = "st_wait"
  /\ IF RuntimeEvents_enabled
       THEN /\ RuntimeEvents_Go(t, "idle")
            /\ Core_SetActFrame(t, "none")
       ELSE /\ RuntimeEvents_Go(t, "st_try")
            /\ UNCHANGED core_vars
  /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

(***************************************************************************)
(* caml_runtime_events_pause (:487-495) and _resume (:497-505)             *)
(***************************************************************************)
\* :488 / :498 if (!enabled) return
RuntimeEvents_pause_Check(t) ==
  /\ RuntimeEvents_Mut(t) /\ mact[t] = "none" /\ RuntimeEvents_tpc[t] = "idle"
  /\ RuntimeEvents_ops < RuntimeEvents_MaxOps
  /\ RuntimeEvents_enabled
  /\ RuntimeEvents_ops' = RuntimeEvents_ops + 1
  /\ RuntimeEvents_Go(t, "pa_cas")
  /\ Core_SetActFrame(t, RuntimeEvents_Act("pause"))
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

RuntimeEvents_resume_Check(t) ==
  /\ RuntimeEvents_Mut(t) /\ mact[t] = "none" /\ RuntimeEvents_tpc[t] = "idle"
  /\ RuntimeEvents_ops < RuntimeEvents_MaxOps
  /\ RuntimeEvents_enabled
  /\ RuntimeEvents_ops' = RuntimeEvents_ops + 1
  /\ RuntimeEvents_Go(t, "rs_cas")
  /\ Core_SetActFrame(t, RuntimeEvents_Act("resume"))
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* return to plain mutator code
RuntimeEvents_Done(t) ==
  /\ RuntimeEvents_Go(t, "idle")
  /\ Core_SetActFrame(t, "none")

\* :492 CAS(paused, 0 -> 1); :502 CAS(paused, 1 -> 0)
RuntimeEvents_cas(t, from, to, next) ==
  /\ RuntimeEvents_Mut(t) /\ RuntimeEvents_tpc[t] = from
  /\ IF RuntimeEvents_paused = ~to
       THEN /\ RuntimeEvents_paused' = to
            /\ RuntimeEvents_Go(t, next)
            /\ UNCHANGED core_vars
       ELSE /\ UNCHANGED RuntimeEvents_paused
            /\ RuntimeEvents_Done(t)
  /\ UNCHANGED <<RuntimeEvents_enabled, RuntimeEvents_mapped, RuntimeEvents_ops>>
  /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

RuntimeEvents_pause_Cas(t) == RuntimeEvents_cas(t, "pa_cas", TRUE, "pa_lc")
RuntimeEvents_resume_Cas(t) == RuntimeEvents_cas(t, "rs_cas", FALSE, "rs_lc")

\* :493 / :503 caml_ev_lifecycle: :716 if (ring_is_active ()) (:507-511)
RuntimeEvents_lc(t, from, next) ==
  /\ RuntimeEvents_Mut(t) /\ RuntimeEvents_tpc[t] = from
  /\ IF RuntimeEvents_Active
       THEN /\ RuntimeEvents_Go(t, next) /\ UNCHANGED core_vars
       ELSE RuntimeEvents_Done(t)                  \* event not written
  /\ RuntimeEvents_UC_prod /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

RuntimeEvents_pause_Lifecycle(t) == RuntimeEvents_lc(t, "pa_lc", "pa_write")
RuntimeEvents_resume_Lifecycle(t) == RuntimeEvents_lc(t, "rs_lc", "rs_write")

\* :717 write_to_ring(EV_LIFECYCLE, EV_RING_PAUSE / EV_RING_RESUME)
RuntimeEvents_wr(t, from, e, ann) ==
  /\ RuntimeEvents_Mut(t) /\ RuntimeEvents_tpc[t] = from
  /\ RuntimeEvents_Write(S(t), e)
  /\ RuntimeEvents_annState' = ann
  /\ RuntimeEvents_Done(t)
  /\ RuntimeEvents_UC_prod /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ UNCHANGED RuntimeEvents_badTd

RuntimeEvents_pause_Write(t) == RuntimeEvents_wr(t, "pa_write", "pause", "paused")
RuntimeEvents_resume_Write(t) == RuntimeEvents_wr(t, "rs_write", "resume", "active")

(***************************************************************************)
(* Lifecycle label dtf_ev_spawn: domain.c:1437                             *)
(* CAML_EV_LIFECYCLE(EV_DOMAIN_SPAWN): ring_is_active check and the write  *)
(* in one step (a pause between them only delays an event, which           *)
(* runtime_events.h:202-205 allows: "all other domains soon").             *)
(***************************************************************************)
RuntimeEvents_dtf_ev_spawn(t) ==
  /\ CoreStep_dtf_ev_spawn(t)
  /\ IF RuntimeEvents_Active
       THEN /\ RuntimeEvents_Write(S(t), "spawn")
       ELSE /\ RuntimeEvents_UC_file /\ UNCHANGED <<RuntimeEvents_badWrite, RuntimeEvents_reused>>
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons
  /\ UNCHANGED <<RuntimeEvents_annState, RuntimeEvents_badTd>>

(***************************************************************************)
(* Lifecycle label t_destroy_events: domain.c:2368-2375 ->                 *)
(* caml_runtime_events_destroy (:235-249). The same steps serve the        *)
(* sys.c:207 call (Exit module): see the fragment.                          *)
(***************************************************************************)
\* :236 enabled is clear: nothing to do
RuntimeEvents_destroy_Skip(t) ==
  /\ RuntimeEvents_tpc[t] = "idle" /\ ~RuntimeEvents_enabled
  /\ CoreStep_t_destroy_events(t)
  /\ UNCHANGED RuntimeEvents_vars

\* :236-239 enabled: write EV_RING_STOP (not gated on paused)
RuntimeEvents_destroy_Stop(t) ==
  /\ At(t, "t_destroy_events") /\ Free(t)
  /\ RuntimeEvents_tpc[t] = "idle" /\ RuntimeEvents_enabled
  /\ RuntimeEvents_Write(S(t), "stop")
  /\ RuntimeEvents_annState' = "off"
  /\ RuntimeEvents_Go(t, "de_try")
  /\ UNCHANGED core_vars
  /\ RuntimeEvents_UC_prod /\ UNCHANGED RuntimeEvents_ops /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons
  /\ UNCHANGED RuntimeEvents_badTd

\* :244-246 caml_try_run_on_all_domains(&stw_teardown_runtime_events, ...)
RuntimeEvents_destroy_TryRun(t) ==
  /\ At(t, "t_destroy_events") /\ Free(t) /\ RuntimeEvents_tpc[t] = "de_try"
  /\ Core_StwCallFrame(t, S(t), "re_teardown", "idle")
  /\ RuntimeEvents_Go(t, "de_wait")
  /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* :248 while (enabled)
RuntimeEvents_destroy_Loop(t) ==
  /\ At(t, "t_destroy_events") /\ Free(t) /\ RuntimeEvents_tpc[t] = "de_wait"
  /\ IF RuntimeEvents_enabled
       THEN /\ RuntimeEvents_Go(t, "de_try") /\ UNCHANGED core_vars
       ELSE /\ RuntimeEvents_Go(t, "idle") /\ CoreStep_t_destroy_events(t)
  /\ UNCHANGED RuntimeEvents_ops
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

(***************************************************************************)
(* STW callbacks stw_create_runtime_events (:458-467) and                  *)
(* stw_teardown_runtime_events (:470-479): Caml_global_barrier_if_final.   *)
(* Run by the slot's domain-lock holder while spc[s] is in a callback.     *)
(***************************************************************************)
RuntimeEvents_InCb(s) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ "RuntimeEvents" \in cbTodo[s]
  /\ stwKind \in {"re_create", "re_teardown"}
RuntimeEvents_Alone == Cardinality(stwParticipants) = 1   \* domain.h:250

\* domain.h:250-252, domain.c:1615-1626: arrive; the final party runs the body
RuntimeEvents_cb_Arrive(s) ==
  /\ RuntimeEvents_InCb(s) /\ RuntimeEvents_cbPc[s] = "arrive"
  /\ LET arr == RuntimeEvents_bArr \cup {s}
         final == RuntimeEvents_Alone \/ arr = stwParticipants
         \* create: :254 if (!enabled); teardown: no check (:177-193)
         body == IF stwKind = "re_create"
                   THEN (IF RuntimeEvents_enabled THEN "release" ELSE "cr_open")
                   ELSE "td_unmap"
     IN IF final
          THEN /\ RuntimeEvents_CbGo(s, body)
               /\ RuntimeEvents_bArr' = IF RuntimeEvents_Alone THEN RuntimeEvents_bArr ELSE arr
               /\ UNCHANGED RuntimeEvents_mySense
          ELSE /\ RuntimeEvents_CbGo(s, "wait")
               /\ RuntimeEvents_bArr' = arr
               /\ RuntimeEvents_mySense' = [RuntimeEvents_mySense EXCEPT ![s] = RuntimeEvents_bSense]
  /\ UNCHANGED RuntimeEvents_bSense
  /\ UNCHANGED core_vars /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* domain.c:1589-1600 global_barrier_wait: released by the final party
RuntimeEvents_cb_Pass(s) ==
  /\ RuntimeEvents_InCb(s) /\ RuntimeEvents_cbPc[s] = "wait"
  /\ RuntimeEvents_bSense # RuntimeEvents_mySense[s]
  /\ RuntimeEvents_CbGo(s, "arrive")
  /\ Core_CbDutyDone(s, "RuntimeEvents")
  /\ UNCHANGED <<RuntimeEvents_bArr, RuntimeEvents_bSense, RuntimeEvents_mySense>>
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* domain.h:254-256, domain.c:1628-1631: release after the body
RuntimeEvents_cb_Release(s) ==
  /\ RuntimeEvents_InCb(s) /\ RuntimeEvents_cbPc[s] = "release"
  /\ IF RuntimeEvents_Alone
       THEN UNCHANGED <<RuntimeEvents_bArr, RuntimeEvents_bSense>>
       ELSE /\ RuntimeEvents_bSense' = ~RuntimeEvents_bSense
            /\ RuntimeEvents_bArr' = {}
  /\ RuntimeEvents_CbGo(s, "arrive")
  /\ Core_CbDutyDone(s, "RuntimeEvents")
  /\ UNCHANGED RuntimeEvents_mySense
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons /\ RuntimeEvents_UC_ghost

\* one body step: move the callback pc, conjoin the effect
RuntimeEvents_Body(s, from, to) ==
  /\ RuntimeEvents_InCb(s) /\ RuntimeEvents_cbPc[s] = from
  /\ RuntimeEvents_CbGo(s, to)
  /\ UNCHANGED <<RuntimeEvents_bArr, RuntimeEvents_bSense, RuntimeEvents_mySense>>
  /\ UNCHANGED core_vars /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons

\* ---- runtime_events_create_from_stw_single (:252-443) ----
\* :358-359 open(O_RDWR | O_CREAT): creates an empty file, or reopens the
\* existing one in place (no O_TRUNC)
RuntimeEvents_cr_Open(s) ==
  /\ RuntimeEvents_Body(s, "cr_open", "cr_trunc")
  /\ RuntimeEvents_fstate' = IF RuntimeEvents_fstate \in {"absent", "unlinked"}
                             THEN "empty" ELSE RuntimeEvents_fstate
  /\ RuntimeEvents_reused' = (RuntimeEvents_fstate = "sized")
  /\ UNCHANGED <<RuntimeEvents_hdr, RuntimeEvents_ring, RuntimeEvents_tail>>
  /\ RuntimeEvents_UC_prod
  /\ UNCHANGED <<RuntimeEvents_annState, RuntimeEvents_badTd, RuntimeEvents_badWrite>>

\* :366 ftruncate (new bytes read as zero), :375-382 mmap, close
RuntimeEvents_cr_Truncate(s) ==
  /\ RuntimeEvents_Body(s, "cr_trunc", "cr_hdr1")
  /\ RuntimeEvents_fstate' = "sized"
  /\ RuntimeEvents_mapped' = TRUE
  /\ UNCHANGED <<RuntimeEvents_hdr, RuntimeEvents_ring, RuntimeEvents_tail>>
  /\ UNCHANGED <<RuntimeEvents_enabled, RuntimeEvents_paused>> /\ RuntimeEvents_UC_ghost

\* :389-390 version, max_domains; :391-395 ring_header_size_bytes,
\* ring_size_bytes, ring_size_elements; :396-404 headers_offset,
\* data_offset, custom_events_offset. Rewriting a stale complete header
\* with the same values leaves it complete.
RuntimeEvents_cr_Header(s, from, to, g) ==
  /\ RuntimeEvents_Body(s, from, to)
  /\ RuntimeEvents_hdr' = IF RuntimeEvents_hdr > g THEN RuntimeEvents_hdr ELSE g
  /\ UNCHANGED <<RuntimeEvents_fstate, RuntimeEvents_ring, RuntimeEvents_tail>>
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_ghost

\* :409-420 ring_head = ring_tail = 0 for every ring (data left in place)
RuntimeEvents_cr_Rings(s) ==
  /\ RuntimeEvents_Body(s, "cr_rings", "cr_enable")
  /\ RuntimeEvents_tail' = [x \in Slot |-> 0]
  /\ UNCHANGED <<RuntimeEvents_fstate, RuntimeEvents_hdr, RuntimeEvents_ring>>
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_ghost

\* :425-428 under user_events_lock: snapshot user_events, enabled = 1
RuntimeEvents_cr_Enable(s) ==
  /\ RuntimeEvents_Body(s, "cr_enable", "cr_unpause")
  /\ RuntimeEvents_enabled' = TRUE
  /\ UNCHANGED <<RuntimeEvents_paused, RuntimeEvents_mapped>>
  /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_ghost

\* :430 paused = 0
RuntimeEvents_cr_Unpause(s) ==
  /\ RuntimeEvents_Body(s, "cr_unpause", "cr_start_ev")
  /\ RuntimeEvents_paused' = FALSE
  /\ UNCHANGED <<RuntimeEvents_enabled, RuntimeEvents_mapped>>
  /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_ghost

\* :432 caml_ev_lifecycle(EV_RING_START): ring_is_active, write_to_ring
RuntimeEvents_cr_StartEvent(s) ==
  /\ RuntimeEvents_Body(s, "cr_start_ev", "release")
  /\ IF RuntimeEvents_Active
       THEN /\ RuntimeEvents_Write(s, "start")
            /\ RuntimeEvents_annState' = "active"
       ELSE /\ RuntimeEvents_UC_file /\ UNCHANGED <<RuntimeEvents_badWrite, RuntimeEvents_annState,
                                            RuntimeEvents_reused>>
  /\ RuntimeEvents_UC_prod /\ UNCHANGED RuntimeEvents_badTd

\* ---- runtime_events_teardown_from_stw_single (:177-193) ----
\* :182 munmap; :184-186 unlink unless preserve_ring (:243); :189-190
RuntimeEvents_td_Unmap(s) ==
  /\ RuntimeEvents_Body(s, "td_unmap", "td_disable")
  /\ RuntimeEvents_badTd' = (RuntimeEvents_badTd \/ ~RuntimeEvents_mapped)
  /\ RuntimeEvents_mapped' = FALSE
  /\ RuntimeEvents_fstate' = IF RuntimeEvents_Preserve THEN RuntimeEvents_fstate
                             ELSE "unlinked"
  /\ UNCHANGED <<RuntimeEvents_hdr, RuntimeEvents_ring, RuntimeEvents_tail>>
  /\ UNCHANGED <<RuntimeEvents_enabled, RuntimeEvents_paused>>
  /\ UNCHANGED <<RuntimeEvents_annState, RuntimeEvents_badWrite, RuntimeEvents_reused>>

\* :192 enabled = 0
RuntimeEvents_td_Disable(s) ==
  /\ RuntimeEvents_Body(s, "td_disable", "release")
  /\ RuntimeEvents_enabled' = FALSE
  /\ UNCHANGED <<RuntimeEvents_paused, RuntimeEvents_mapped>>
  /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_ghost

(***************************************************************************)
(* The external consumer process (runtime_events_consumer.c)               *)
(***************************************************************************)
\* caml_runtime_events_create_cursor :248-301; cursor_map_ring_file
\* :204-227: open, fstat, mmap. Fails while the file is absent or unlinked
\* (E_OPEN_FAILURE) or of size 0 (mmap length 0: E_MAP_FAILURE); the
\* monitor then retries, which changes nothing.
RuntimeEvents_consumer_Map ==
  /\ RuntimeEvents_cSt = "none" /\ RuntimeEvents_fstate = "sized"
  /\ RuntimeEvents_cSt' = "mapped"
  /\ UNCHANGED <<RuntimeEvents_cSnap, RuntimeEvents_cPos, RuntimeEvents_cRes,
                 RuntimeEvents_cLastOld, RuntimeEvents_cStale, RuntimeEvents_cSkip>>
  /\ UNCHANGED core_vars /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_ghost

\* :279 cursor->metadata = *(header*)map, copied once; :281 only
\* max_domains > Max_domains_max is rejected (0 passes); :293-295 positions 0
RuntimeEvents_consumer_Snapshot ==
  /\ RuntimeEvents_cSt = "mapped"
  /\ RuntimeEvents_cSt' = "open"
  /\ RuntimeEvents_cSnap' = RuntimeEvents_hdr
  /\ RuntimeEvents_cPos' = [x \in Slot |-> 0]
  /\ UNCHANGED <<RuntimeEvents_cRes, RuntimeEvents_cLastOld, RuntimeEvents_cStale,
                 RuntimeEvents_cSkip>>
  /\ UNCHANGED core_vars /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_ghost

\* caml_runtime_events_read_poll :424-: :446-454 a snapshot with
\* ring_size_elements = 0 (groups 0-1) returns E_CORRUPT_STREAM. With group
\* 2 only, headers_offset = data_offset = 0: domain 0's ring header is the
\* metadata (ring_head = version 1, ring_tail = max_domains, :491-492), one
\* lost word is reported (:494-503), the "message" header is the
\* max_domains word whose length field is 0 (:512-513; runtime_events.h:309-310)
\* and :580-585 return E_CORRUPT_STREAM. Otherwise read ring s: :491-492
\* head/tail; :506-508 nothing past tail; else deliver the next event
\* (:512-, one message per step).
RuntimeEvents_consumer_Poll(s) ==
  /\ RuntimeEvents_cSt = "open"
  /\ IF RuntimeEvents_cSnap < 3
       THEN /\ RuntimeEvents_cRes' = "corrupt"
            /\ UNCHANGED <<RuntimeEvents_cPos, RuntimeEvents_cLastOld, RuntimeEvents_cStale,
                           RuntimeEvents_cSkip>>
       ELSE /\ RuntimeEvents_cRes' = "ok"
            /\ IF RuntimeEvents_cPos[s] < RuntimeEvents_tail[s]
                 THEN LET ev == RuntimeEvents_ring[s][RuntimeEvents_cPos[s] + 1]
                          isOld == ev = "old"
                      IN /\ RuntimeEvents_cPos' = [RuntimeEvents_cPos EXCEPT ![s] = @ + 1]
                         /\ RuntimeEvents_cLastOld' = isOld
                         /\ RuntimeEvents_cStale' =
                              (RuntimeEvents_cStale \/ (isOld /\ RuntimeEvents_reused))
                         \* a new event at index > 1 right after an old one:
                         \* the new events before it were never delivered
                         /\ RuntimeEvents_cSkip' =
                              (RuntimeEvents_cSkip \/ (~isOld /\ RuntimeEvents_cLastOld))
                 ELSE UNCHANGED <<RuntimeEvents_cPos, RuntimeEvents_cLastOld,
                                  RuntimeEvents_cStale, RuntimeEvents_cSkip>>
  /\ UNCHANGED <<RuntimeEvents_cSt, RuntimeEvents_cSnap>>
  /\ UNCHANGED core_vars /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_file /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_ghost

RuntimeEvents_ConsumerStep ==
  \/ RuntimeEvents_consumer_Map \/ RuntimeEvents_consumer_Snapshot
  \/ \E s \in Slot : RuntimeEvents_consumer_Poll(s)

(***************************************************************************)
(* Fault (brief 3.3 Unix.fork): caml_unix_fork in the parent               *)
(* (otherlibs/unix/fork.c:36-58): refused if caml_domain_is_multicore      *)
(* (domain.c:2193-2197: another domain running or a backup thread);        *)
(* caml_atfork_parent writes EV_FORK_PARENT (fork.c:26-28). The child is   *)
(* another process with another <pid>.events (post_fork :195-213 unmaps    *)
(* without unlink and starts afresh), which this consumer does not watch.  *)
(* Only the parent's visible effect is modelled; with the ring inactive    *)
(* the fork changes nothing modelled.                                      *)
(***************************************************************************)
RuntimeEvents_FaultFork(t) ==
  /\ RuntimeEvents_Mut(t) /\ mact[t] = "none" /\ RuntimeEvents_tpc[t] = "idle"
  /\ numRunning = 1 /\ btMsg[S(t)] = "INIT"
  /\ RuntimeEvents_Active
  /\ RuntimeEvents_Write(S(t), "fork")
  /\ UNCHANGED core_vars
  /\ RuntimeEvents_UC_prod /\ RuntimeEvents_UC_cb /\ RuntimeEvents_UC_thr /\ RuntimeEvents_UC_cons
  /\ UNCHANGED <<RuntimeEvents_annState, RuntimeEvents_badTd>>

RuntimeEvents_Fault == \E t \in Thr : RuntimeEvents_FaultFork(t)

(***************************************************************************)
(* Next                                                                    *)
(***************************************************************************)
RuntimeEvents_ThreadStep(t) ==
  \/ RuntimeEvents_start_Check(t) \/ RuntimeEvents_start_TryRun(t)
  \/ RuntimeEvents_start_Loop(t)
  \/ RuntimeEvents_pause_Check(t) \/ RuntimeEvents_pause_Cas(t)
  \/ RuntimeEvents_pause_Lifecycle(t) \/ RuntimeEvents_pause_Write(t)
  \/ RuntimeEvents_resume_Check(t) \/ RuntimeEvents_resume_Cas(t)
  \/ RuntimeEvents_resume_Lifecycle(t) \/ RuntimeEvents_resume_Write(t)
  \/ RuntimeEvents_dtf_ev_spawn(t)
  \/ RuntimeEvents_destroy_Skip(t) \/ RuntimeEvents_destroy_Stop(t)
  \/ RuntimeEvents_destroy_TryRun(t) \/ RuntimeEvents_destroy_Loop(t)

RuntimeEvents_SlotStep(s) ==
  \/ RuntimeEvents_cb_Arrive(s) \/ RuntimeEvents_cb_Pass(s) \/ RuntimeEvents_cb_Release(s)
  \/ RuntimeEvents_cr_Open(s) \/ RuntimeEvents_cr_Truncate(s)
  \/ RuntimeEvents_cr_Header(s, "cr_hdr1", "cr_hdr2", 1)
  \/ RuntimeEvents_cr_Header(s, "cr_hdr2", "cr_hdr3", 2)
  \/ RuntimeEvents_cr_Header(s, "cr_hdr3", "cr_rings", 3)
  \/ RuntimeEvents_cr_Rings(s) \/ RuntimeEvents_cr_Enable(s)
  \/ RuntimeEvents_cr_Unpause(s) \/ RuntimeEvents_cr_StartEvent(s)
  \/ RuntimeEvents_td_Unmap(s) \/ RuntimeEvents_td_Disable(s)

RuntimeEvents_Next ==
  \/ \E t \in Thr : RuntimeEvents_ThreadStep(t)
  \/ \E s \in Slot : RuntimeEvents_SlotStep(s)
  \/ RuntimeEvents_ConsumerStep

(***************************************************************************)
(* Fairness (for CursorEventuallyValid): the monitor process keeps polling *)
(* (it is a separate process scheduled by the OS; its loop is the user's,  *)
(* e.g. testsuite/tests/lib-runtime-events/test_external.ml); a started    *)
(* STW callback body runs to completion (the final party runs it without   *)
(* waiting, runtime_events.c:252-443, :177-193).                           *)
(***************************************************************************)
RuntimeEvents_Fairness ==
  /\ WF_RuntimeEvents_FairVars(RuntimeEvents_ConsumerStep)
  /\ \A s \in Slot : WF_RuntimeEvents_FairVars(RuntimeEvents_SlotStep(s))

(***************************************************************************)
(* Invariants and properties                                               *)
(***************************************************************************)
\* no pause/resume/start/destroy operation and no callback body in progress
RuntimeEvents_Quiet ==
  /\ \A t \in Thr : RuntimeEvents_tpc[t] = "idle"
  /\ \A s \in Slot : RuntimeEvents_cbPc[s] \in {"arrive", "wait"}

\* Brief 5 LifecycleEventsBalanced (D-30): when no ring operation is in
\* progress, the last ring lifecycle event written tells the true state:
\* every pause and resume is announced, in order (runtime_events.h:202-211,
\* runtime_events.mli:556-575)
RuntimeEvents_LifecycleEventsBalanced ==
  RuntimeEvents_Quiet /\ RuntimeEvents_enabled =>
    RuntimeEvents_annState = IF RuntimeEvents_paused THEN "paused" ELSE "active"

\* the two D-30 outcomes separately (diagnosis runs): a pause that no
\* EV_RING_PAUSE announces (single domain), and an EV_RING_PAUSE written
\* after another domain's resume, announcing a pause that is over
RuntimeEvents_NoUnannouncedPause ==
  RuntimeEvents_Quiet /\ RuntimeEvents_enabled /\ RuntimeEvents_paused =>
    RuntimeEvents_annState = "paused"
RuntimeEvents_NoStalePauseEvent ==
  RuntimeEvents_Quiet /\ RuntimeEvents_enabled /\ ~RuntimeEvents_paused =>
    RuntimeEvents_annState = "active"

\* Safety form of D-31: an open cursor holds a complete header
RuntimeEvents_CursorSnapshotComplete ==
  RuntimeEvents_cSt = "open" => RuntimeEvents_cSnap = 3

\* MC-11: no cursor delivers a new event past unread new ones after this
\* process reopened a leftover file in place (header and ring contents
\* agree). huntC (Case A, two attempts): delivering the leftover file's own
\* events (cStale) is not a broken promise: until cr_Rings resets the
\* tails, the file's contents are the earlier process's, unchanged by the
\* open (runtime_events.c:358-366), and reading a preserved file is what
\* OCAML_RUNTIME_EVENTS_PRESERVE is for (:112-119); after the reset a new
\* cursor never sees an old event. cStale stays a diagnostic ghost.
RuntimeEvents_ConsumerSeesCurrentRing == ~RuntimeEvents_cSkip
RuntimeEvents_NoStaleDelivered == ~RuntimeEvents_cStale     \* diagnosis run
RuntimeEvents_NoSkippedEvents == ~RuntimeEvents_cSkip     \* diagnosis run

\* Brief 5 CursorEventuallyValid, ledger expectation (D-31): a cursor that
\* create_cursor returned eventually polls successfully
RuntimeEvents_CursorEventuallyValid ==
  (RuntimeEvents_cSt = "open") ~> (RuntimeEvents_cRes = "ok")
\* literal brief wording: a cursor opened on a complete header reads it
RuntimeEvents_CursorEventuallyValidLiteral ==
  (RuntimeEvents_cSt = "open" /\ RuntimeEvents_cSnap = 3) ~> (RuntimeEvents_cRes = "ok")

\* Structural
RuntimeEvents_TeardownOnce == ~RuntimeEvents_badTd
RuntimeEvents_WriteMapped == ~RuntimeEvents_badWrite
\* (teardown unmaps at :182 before it clears enabled at :192; every other
\* domain is then waiting in the global barrier)
RuntimeEvents_EnabledMapped ==
  RuntimeEvents_enabled /\ (\A s \in Slot : RuntimeEvents_cbPc[s] # "td_disable")
    => RuntimeEvents_mapped
RuntimeEvents_OneBody ==
  \A s1, s2 \in Slot :
    RuntimeEvents_cbPc[s1] \in RuntimeEvents_BodyLabels /\
    RuntimeEvents_cbPc[s2] \in RuntimeEvents_BodyLabels => s1 = s2
\* the barrier and body are used only inside a callback of our kinds
RuntimeEvents_CbInside ==
  \A s \in Slot : RuntimeEvents_cbPc[s] # "arrive" => RuntimeEvents_InCb(s)
=============================================================================
