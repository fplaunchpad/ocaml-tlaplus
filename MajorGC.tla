------------------------------- MODULE MajorGC -------------------------------
(***************************************************************************)
(* Major GC phase machine of the OCaml 5 runtime (ocaml-specular @         *)
(* bbe7532598): phases, completion counters, ephemeron rounds, orphan and  *)
(* adopt of finalisers and ephemerons, cycle flip, the stw_handler         *)
(* trailing caml_poll_gc_work (h_poll), and an abstract heap of a few      *)
(* blocks with colours for ephemeron key cleaning.                         *)
(*                                                                         *)
(* Scenario 2 (ledger D-4, D-5; MC-2) and Scenario 5 (ledger D-10; MC-5).  *)
(*                                                                         *)
(* Structure. GC code runs in "frames": MajorGC_fr[s][lvl] is the C       *)
(* activation of MajorGC code on slot s at STW nesting level lvl =         *)
(* Len(sstack[s]). Level 0 is code run by the slot's mutator thread        *)
(* outside STW (caml_poll_gc_work from OCaml code, Gc.full_major, Weak.*,  *)
(* the terminate labels this module owns). Level >= 1 is code run inside   *)
(* an STW section on that slot: a callback duty (spc = s_cb/h_cb) or the  *)
(* trailing poll of stw_handler (spc = h_poll, domain.c:1728). Calls       *)
(* inside one C activation (major_collection_slice, mark, caml_ephe_clean, *)
(* stw_try_complete_gc_phase, stw_try_cycle_all_domains) are labels of the *)
(* frame with return labels r1 (slice caller) and r2 (callee caller).      *)
(*                                                                         *)
(* Which C callback an STW section runs. Core knows only a kind. The       *)
(* code's callbacks map to kinds as follows (Core change request in the    *)
(* fragment): stw_finish_major_cycle and stw_try_cycle_all_domains ->      *)
(* "finish_cycle"; stw_global_major_slice -> "major_slice";               *)
(* stw_try_complete_gc_phase -> MajorGC_CpKind ("complete_phase", a sync  *)
(* kind, requested from Core in Stage 4). The requester stores the        *)
(* function in MajorGC_d[s].fnReq                                         *)
(* before Core_StwCall; the leader publishes it (g.secFn) at its first     *)
(* duty step and participants read it there.                               *)
(***************************************************************************)
EXTENDS Core, Integers

CONSTANTS
  MajorGC_MaxCycles,      \* structural bound: initiators of cycles are disabled
                          \* once caml_major_cycles_completed reaches it
  MajorGC_FullMajorIters, \* gc_ctrl.c:270 loop count of Gc.full_major (3 in the code)
  MajorGC_Heap,           \* BOOLEAN: model the Scenario 5 heap (weak array, lazy)
  MajorGC_WeakOps,        \* subset of ephemeron primitives a mutator may call
  MajorGC_Finalisers,     \* BOOLEAN: mutators may register Gc.finalise values
  MajorGC_CustomMem       \* BOOLEAN: custom blocks with mem (caml_adjust_gc_speed)

ASSUME MajorGC_MaxCycles \in Nat \ {0}
ASSUME MajorGC_FullMajorIters \in Nat \ {0}
ASSUME MajorGC_Heap \in BOOLEAN /\ MajorGC_Finalisers \in BOOLEAN /\ MajorGC_CustomMem \in BOOLEAN
ASSUME MajorGC_WeakOps \subseteq {"get", "check", "blit", "get_data", "check_data", "blit_data"}

VARIABLES
  MajorGC_g,   \* global GC state (record, fields below)
  MajorGC_d,   \* per-slot caml_domain_state GC fields
  MajorGC_h,   \* abstract heap: blocks, colours, the weak array/ephemeron E
  MajorGC_fr,  \* per slot, per STW level: the MajorGC C activation (frame)
  MajorGC_gh   \* ghost state for the Scenario properties

MajorGC_vars == <<MajorGC_g, MajorGC_d, MajorGC_h, MajorGC_fr, MajorGC_gh>>
MajorGC_FairVars == <<core_vars, MajorGC_vars>>

(***************************************************************************)
(* Constants of the abstraction                                            *)
(***************************************************************************)
MajorGC_Phases == {"sweep_main", "sweep_and_mark_main", "mark_final", "sweep_ephe"}
\* Blocks of the Scenario 5 heap (all in the main domain's pools):
\*  k0: first key of E (a block that dies), l: a lazy block (second key of E),
\*  f: the value of l (Forward_val after forcing), d: E's data.
MajorGC_Blk == {"k0", "l", "f", "d"}
MajorGC_Vals == MajorGC_Blk \cup {"none"}
MajorGC_Colours == {"unmarked", "marked", "garbage", "free"}
MajorGC_Lvls == 0..MaxStwDepth
\* only l has fields that the model follows: its closure or Forward_val -> f
MajorGC_Scannable == {"l"}
MajorGC_Children(b) == IF b = "l" THEN {"f"} ELSE {}
\* functions an STW section of MajorGC may run (see header)
MajorGC_Fns == {"fmc", "tc", "cp", "gms"}
\* stw_try_complete_gc_phase is requested with caml_try_run_on_all_domains,
\* sync = 1 (domain.c caml_try_run_on_all_domains -> _with_spin_work(1, ..)),
\* unlike the _async stw_global_major_slice: its own STW kind
\* "complete_phase" once Core has it (requested Core change, Stage 4
\* majorgc4); before that it shares "major_slice", which Core runs async
MajorGC_CpKind == IF "complete_phase" \in StwKinds THEN "complete_phase" ELSE "major_slice"
MajorGC_FnKind(fn) == CASE fn \in {"fmc", "tc"} -> "finish_cycle"
                        [] fn = "cp" -> MajorGC_CpKind
                        [] OTHER -> "major_slice"
MajorGC_CntMax == Cardinality(Slot) + Cardinality(Thr) + 2
MajorGC_CycBound == MajorGC_MaxCycles + (MajorGC_FullMajorIters + 2) * Cardinality(Thr) + 1

MajorGC_NoFrame ==
  [pc |-> "none", r1 |-> "none", r2 |-> "none", bud |-> TRUE, sv |-> 0, ssv |-> 0,
   aux |-> 0, ws |-> 0, ki |-> 0, ch |-> "none", rel |-> FALSE, ok |-> FALSE,
   it |-> 0, op |-> "none", sw |-> FALSE]

MajorGC_DomInit(markDone) ==
  [sweepDone |-> TRUE, markDone |-> markDone, mstack |-> {}, finHas |-> FALSE,
   finUpdFirst |-> FALSE, finUpdLast |-> FALSE, reqGlobal |-> FALSE,
   reqMajor |-> FALSE, reqMinor |-> FALSE, epheRnd |-> 0, hasState |-> TRUE,
   fnReq |-> "none", fnSaved |-> 0]
\* a slot without major-GC state: the zeroed caml_domain_state of a slot
\* that never had a domain (domain.c domain_create, caml_stat_calloc_noexc):
\* sweeping_done = marking_done = 0 (MI-majorgc-3); no final_info, so no
\* final-update decrement is owed
MajorGC_DomNone ==
  [MajorGC_DomInit(FALSE) EXCEPT !.hasState = FALSE, !.sweepDone = FALSE,
                                 !.finUpdFirst = TRUE, !.finUpdLast = TRUE]

(***************************************************************************)
(* Init. The main domain ran caml_init_major_gc in Phase_sweep_main       *)
(* (major_gc.c:2667-2672, :2696-2697): to_mark = 1, final_update_* = 1.   *)
(* num_domains_to_sweep is 0 (static, major_gc.c:70). ephe_round_info is  *)
(* zero (major_gc.c:349-362).                                              *)
(***************************************************************************)
\* The program has allocated k0, l (unforced lazy whose closure holds f),
\* f and d in Phase_sweep_main (UNMARKED, shared_heap.h:107-111) and an
\* ephemeron E = (keys k0, l; data d) on the main domain's live list.
\* E itself is kept reachable and is not modelled as a block.
MajorGC_HeapInit ==
  IF MajorGC_Heap
  THEN [col |-> [b \in MajorGC_Blk |-> "unmarked"], lazyFwd |-> FALSE,
        key |-> (0 :> "k0" @@ 1 :> "l"), data |-> "d",
        held |-> {"k0", "l"}, eOwn |-> MainSlot, eList |-> "live"]
  ELSE [col |-> [b \in MajorGC_Blk |-> "free"], lazyFwd |-> FALSE,
        key |-> (0 :> "none" @@ 1 :> "none"), data |-> "none",
        held |-> {}, eOwn |-> NoSlot, eList |-> "none"]

\* Init with a given heap (MajorGC_Init uses MajorGC_HeapInit)
MajorGC_InitWith(h0) ==
  /\ MajorGC_g = [phase |-> "sweep_main", cycles |-> 0, markReq |-> FALSE,
                  markRequested |-> FALSE,
                  toSweep |-> 0, toMark |-> 1, toEpheSweep |-> 0,
                  toFinalFirst |-> 1, toFinalLast |-> 1, orphaning |-> 0,
                  epheTodoN |-> 0, epheDoneN |-> 0, epheRound |-> 0,
                  orphFinal |-> 0, canCycle |-> FALSE,
                  gbArr |-> {}, gbSense |-> 0,
                  secFn |-> "none", secSaved |-> 0, secDone |-> {}]
  /\ MajorGC_d = [s \in Slot |-> IF s = MainSlot THEN MajorGC_DomInit(FALSE)
                                 ELSE MajorGC_DomNone]
  /\ MajorGC_h = h0
  /\ MajorGC_fr = [s \in Slot |-> [l \in MajorGC_Lvls |-> MajorGC_NoFrame]]
  /\ MajorGC_gh = [orphCycle |-> [s \in Slot |-> -1], ruleBroken |-> FALSE,
                   deadRead |-> {}]

MajorGC_Init == MajorGC_InitWith(MajorGC_HeapInit)

(***************************************************************************)
(* Shorthands                                                              *)
(***************************************************************************)
MajorGC_F(s, l) == MajorGC_fr[s][l]
MajorGC_SetF(s, l, f) == MajorGC_fr' = [MajorGC_fr EXCEPT ![s][l] = f]
MajorGC_Go(s, l, lbl) == MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = lbl])
\* frame 0 of t's slot is free: a level-0 MajorGC activity may start (frame 0
\* is busy with mact "none" only while Gc.full_major / Gc.compact runs the
\* pending actions of its poll point, MajorGC_fm_iter)
MajorGC_Idle0(t) == MajorGC_fr[S(t)][0].pc = "none"
MajorGC_UCgdh == UNCHANGED <<MajorGC_g, MajorGC_d, MajorGC_h>>
MajorGC_UCgh == UNCHANGED MajorGC_gh
MajorGC_Ph == MajorGC_g.phase

\* major_gc.h:40-50
MajorGC_MarkingStarted == MajorGC_Ph # "sweep_main"
MajorGC_EpheMarkingOngoing == MajorGC_MarkingStarted /\ MajorGC_Ph # "sweep_ephe"

\* E on the todo / live list of domain s
MajorGC_ETodo(h, s) == h.eOwn = s /\ h.eList = "todo"
MajorGC_ELive(h, s) == h.eOwn = s /\ h.eList = "live"
\* E on the orphaned ephemeron list (orph_structs.ephe_list_live)
MajorGC_EOrph(h) == h.eOwn = NoSlot /\ h.eList = "live"

\* major_gc.c:790-795 no_orphaned_work
MajorGC_NoOrphanedWork(g, h) == ~MajorGC_EOrph(h) /\ g.orphFinal = 0
MajorGC_EpheMarkDone(g) == g.epheTodoN = g.epheDoneN

\* major_gc.c:2117-2134
MajorGC_CompleteSM(g, h) ==
  /\ g.phase = "sweep_and_mark_main"
  /\ g.toSweep = 0 /\ g.toMark = 0
  /\ g.orphaning = 0                       \* :2126
  /\ MajorGC_EpheMarkDone(g)
  /\ MajorGC_NoOrphanedWork(g, h)
\* major_gc.c:2136-2152
MajorGC_CompleteMF(g, h) ==
  /\ g.phase = "mark_final"
  /\ g.toFinalFirst = 0
  /\ g.toMark = 0
  /\ MajorGC_EpheMarkDone(g)
  /\ MajorGC_NoOrphanedWork(g, h)
\* major_gc.c:2154-2166 (no num_domains_to_mark term: ledger D-4)
MajorGC_CompleteSE(g, h) ==
  /\ g.phase = "sweep_ephe"
  /\ g.toEpheSweep = 0
  /\ g.toFinalLast = 0
  /\ MajorGC_NoOrphanedWork(g, h)

\* PhaseRule (brief §5): the counters each phase depends on. For
\* Phase_sweep_ephe this includes num_domains_to_mark/to_sweep, which the
\* code asserts at the flip (major_gc.c:2041-2042) but does not test.
MajorGC_DependsZero(g, p) ==
  CASE p = "sweep_and_mark_main" -> g.toSweep = 0 /\ g.toMark = 0 /\ g.orphaning = 0
    [] p = "mark_final" -> g.toFinalFirst = 0 /\ g.toMark = 0
    [] p = "sweep_ephe" -> /\ g.toEpheSweep = 0 /\ g.toFinalLast = 0
                           /\ g.toMark = 0 /\ g.toSweep = 0
    [] OTHER -> TRUE
\* ghost update when the phase moves from g to g1
MajorGC_RuleGh(g, g1) ==
  [MajorGC_gh EXCEPT !.ruleBroken =
     @ \/ ((g1.phase # g.phase \/ g1.cycles # g.cycles) /\ ~MajorGC_DependsZero(g, g.phase))]

(* caml_darken (major_gc.c:1788-1812) of a set of blocks by domain s:     *)
(* UNMARKED blocks become MARKED (mark_header), scannable ones are pushed; *)
(* a domain with marking_done re-opens marking and bumps to_mark (:1799-  *)
(* 1802).                                                                  *)
MajorGC_Unm(h, B) == {b \in B \cap MajorGC_Blk : h.col[b] = "unmarked"}
MajorGC_DkH(h, B) ==
  [h EXCEPT !.col = [b \in MajorGC_Blk |-> IF b \in MajorGC_Unm(h, B) THEN "marked"
                                           ELSE h.col[b]]]
MajorGC_DkD(d, h, s, B) ==
  IF MajorGC_Unm(h, B) = {} THEN d
  ELSE [d EXCEPT ![s].markDone = FALSE,
                 ![s].mstack = @ \cup (MajorGC_Unm(h, B) \cap MajorGC_Scannable)]
MajorGC_DkG(g, d, h, s, B) ==
  IF MajorGC_Unm(h, B) # {} /\ d[s].markDone THEN [g EXCEPT !.toMark = @ + 1] ELSE g

(* adopt_orphaned_work (major_gc.c:797-881), one step under orphaned_lock *)
MajorGC_CanAdopt(g, h, s) ==
  /\ ~(terminating[s] /\ numRunning # 1)     \* :803-804 caml_domain_alone
  /\ ~MajorGC_NoOrphanedWork(g, h)           \* :811-812
MajorGC_AdG(g, d, h, s) ==
  IF MajorGC_CanAdopt(g, h, s) /\ g.orphFinal > 0
  THEN [g EXCEPT !.orphFinal = 0,                                  \* :819-820
                 !.toFinalFirst = @ + (IF d[s].finUpdFirst THEN 1 ELSE 0), \* :836-839
                 !.toFinalLast = @ + (IF d[s].finUpdLast THEN 1 ELSE 0)]   \* :840-843
  ELSE g
MajorGC_AdD(g, d, h, s) ==
  IF MajorGC_CanAdopt(g, h, s) /\ g.orphFinal > 0
  THEN [d EXCEPT ![s].finUpdFirst = FALSE, ![s].finUpdLast = FALSE,
                 ![s].finHas = TRUE]                                 \* :845-866
  ELSE d
MajorGC_AdH(g, h, s) ==
  IF MajorGC_CanAdopt(g, h, s) /\ MajorGC_EOrph(h)
  THEN [h EXCEPT !.eOwn = s]                   \* :816-817, :824-828 append to live
  ELSE h

\* pool sweep (caml_sweep, shared_heap.c): GARBAGE of the domain's own pools
\* is freed. All modelled blocks live in the main domain's pools.
MajorGC_SweepH(h, s) ==
  IF s = MainSlot
  THEN [h EXCEPT !.col = [b \in MajorGC_Blk |-> IF h.col[b] = "garbage" THEN "free"
                                                ELSE h.col[b]]]
  ELSE h

\* caml_cycle_heap_from_stw_single (shared_heap.c:1681-1689)
MajorGC_Rot(c) ==
  CASE c = "marked" -> "unmarked" [] c = "unmarked" -> "garbage"
    [] c = "garbage" -> "marked" [] c = "free" -> "free"

(* Short-circuit of a Forward key (weak.c:160-171, major_gc.c:546-558):    *)
(* l, once forced, is a Forward_tag block whose Forward_val f is an         *)
(* ordinary block, so the pointer is replaced by f.                        *)
MajorGC_SC(h, v) == IF v = "l" /\ h.lazyFwd THEN "f" ELSE v
MajorGC_Dead(h, v) == v \in MajorGC_Blk /\ h.col[v] = "unmarked"

(* ephe_mark on E (major_gc.c:516-633), keys in order; the loop stops at   *)
(* the first unmarked key (:536 if (!preserve_data) break), storing the    *)
(* short-circuited pointer of every key it examines (:554).               *)
MajorGC_EMK(h, force) ==
  LET v0 == MajorGC_SC(h, h.key[0])
      d0 == MajorGC_Dead(h, v0)
      v1 == IF d0 THEN h.key[1] ELSE MajorGC_SC(h, h.key[1])
      d1 == ~d0 /\ MajorGC_Dead(h, v1)
  IN [key |-> (0 :> v0 @@ 1 :> v1), pres |-> force \/ ~(d0 \/ d1)]

(***************************************************************************)
(* Execution context of a frame                                            *)
(***************************************************************************)
\* level 0: the mutator thread holding the domain lock, outside STW;
\* level >= 1: inside the STW section at that nesting depth, in this
\* module's callback duty or in stw_handler's trailing poll.
MajorGC_Runs(s, l) ==
  IF l = 0
  THEN /\ dlock[s] \in Thr /\ spc[s] = "idle" /\ Free(dlock[s])
  ELSE /\ Len(sstack[s]) = l
       /\ \/ spc[s] \in {"s_cb", "h_cb"} /\ "MajorGC" \in cbTodo[s]
          \/ spc[s] = "h_poll"
\* the slice is in STW (barrier_participants # NULL) iff called from
\* stw_finish_major_cycle; budget: Slice_uninterruptible there
MajorGC_InStw(f) == f.r1 = "fmc_loop"
\* Slice_uninterruptible: stw_finish_major_cycle's slices and Gc.major_slice
\* (caml_major_collection_slice with an explicit amount, major_gc.c
\* caml_major_collection_slice: only AUTO_TRIGGERED_MAJOR_SLICE is
\* interruptible)
MajorGC_Unint(f) == f.r1 \in {"fmc_loop", "ms_done"}
\* get_major_slice_work (major_gc.c:1202-1213): an interruptible slice
\* (every slice of caml_poll_gc_work, caml_major_collection_slice AUTO,
\* :2506-2531) has no budget left once interrupts are queued (:1205-1206);
\* otherwise the remaining budget is pacing (nondeterministic; the STW
\* slices of stw_finish_major_cycle have 10000000 words)
MajorGC_NextBud(s, f) ==
  IF MajorGC_InStw(f) THEN {TRUE}
  ELSE IF pending[s] /\ ~MajorGC_Unint(f) THEN {FALSE} ELSE BOOLEAN
MajorGC_CanCall(s) == Len(sstack[s]) < MaxStwDepth
\* caml_try_run_on_all_domains(_async) from level 0 or from h_poll
MajorGC_CallStw(s, k) ==
  Core_StwCallFrame(dlock[s], s, k, IF spc[s] = "idle" THEN "idle" ELSE "h_poll")

(***************************************************************************)
(* Global barrier (Caml_global_barrier_if_final, domain.h:239-261;        *)
(* caml_global_barrier). The final arriver runs the body before release.  *)
(***************************************************************************)
MajorGC_NPart == Cardinality(stwParticipants)
MajorGC_IsFinal(s) == MajorGC_NPart = 1 \/ MajorGC_g.gbArr \cup {s} = stwParticipants
\* barrier bookkeeping applied to g1 (the body's result) by the final arriver
MajorGC_Release(g1) ==
  IF MajorGC_NPart = 1 THEN g1 ELSE [g1 EXCEPT !.gbArr = {}, !.gbSense = 1 - @]
MajorGC_BarWait(s, l, waitLbl, nextLbl) ==
  /\ MajorGC_F(s, l).pc = waitLbl
  /\ MajorGC_g.gbSense # MajorGC_F(s, l).ws
  /\ MajorGC_Go(s, l, nextLbl)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars
\* non-final arrival
MajorGC_ArriveWait(s, l, waitLbl) ==
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.gbArr = @ \cup {s}]
  /\ MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = waitLbl, !.ws = MajorGC_g.gbSense])

(***************************************************************************)
(* major_collection_slice (major_gc.c:2215-2499)                          *)
(***************************************************************************)
\* :2245-2248 adopt_orphaned_work
MajorGC_sl_adopt(s, l) ==
  /\ MajorGC_F(s, l).pc = "sl_adopt"
  /\ MajorGC_g' = MajorGC_AdG(MajorGC_g, MajorGC_d, MajorGC_h, s)
  /\ MajorGC_d' = MajorGC_AdD(MajorGC_g, MajorGC_d, MajorGC_h, s)
  /\ MajorGC_h' = MajorGC_AdH(MajorGC_g, MajorGC_h, s)
  /\ MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = "sl_sweep", !.bud = TRUE, !.sw = FALSE])
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2250-2266 sweep own pools; :2265-2268 sweeping_done, decrement
\* num_domains_to_sweep. commit_major_slice_work (:1218-1231) may clear
\* requested_global_major_slice (pacing: nondeterministic).
MajorGC_sl_sweep(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_sweep"
  /\ IF ~MajorGC_d[s].sweepDone
     THEN \E rg \in {MajorGC_d[s].reqGlobal, FALSE}, b \in MajorGC_NextBud(s, f) :
          \/ /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].sweepDone = TRUE, ![s].reqGlobal = rg]
             /\ MajorGC_g' = [MajorGC_g EXCEPT !.toSweep = @ - 1]
             /\ MajorGC_h' = MajorGC_SweepH(MajorGC_h, s)
             /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_idle", !.bud = b, !.sw = TRUE])
          \* the budget ran out (or, interruptible, an interrupt arrived)
          \* before the domain's sweep finished (:2272-2280 sweep loop):
          \* sweeping_done stays 0; named blocks keep their colour
          \* (Stage 4: seen in two-domain runs paced by Gc.major_slice)
          \/ /\ ~b
             /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = rg]
             /\ UNCHANGED <<MajorGC_g, MajorGC_h>>
             /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_idle", !.bud = FALSE, !.sw = TRUE])
     ELSE /\ MajorGC_Go(s, l, "sl_idle")
          /\ MajorGC_UCgdh
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2272-2307 sweeping done, marking not started: request_mark_phase
\* (:1825-1830) once the idle phase is over, i.e. once work_counter has
\* passed work_counter_min_before_mark (caml_reset_major_pacing: the
\* idle work is caml_small_heap_limit units, or more after a cycle). The
\* idle work this slice's budget covers is pacing: nondeterministic
\* (MI-majorgc-2). :2305 caml_request_minor_gc, with the mark request, if
\* this slice did no sweep work
\* The idle phase is global (work_counter, work_counter_min_before_mark):
\* once a slice found it over and set the request, later slices find it
\* over too (idleFin TRUE while markReq is set).
MajorGC_sl_idle_c(s, l, idleFin) ==
  /\ MajorGC_F(s, l).pc = "sl_idle"
  /\ IF MajorGC_d[s].sweepDone /\ MajorGC_Ph = "sweep_main"
     THEN /\ MajorGC_g.markReq => idleFin
          /\ MajorGC_g' = IF idleFin THEN [MajorGC_g EXCEPT !.markReq = TRUE] ELSE MajorGC_g
          /\ MajorGC_d' = IF MajorGC_F(s, l).sw \/ ~idleFin THEN MajorGC_d
                          ELSE [MajorGC_d EXCEPT ![s].reqMinor = TRUE]
     ELSE UNCHANGED <<MajorGC_g, MajorGC_d>>
  /\ MajorGC_Go(s, l, "sl_mark")
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh /\ UNCHANGED core_vars
MajorGC_sl_idle(s, l) == \E idleFin \in BOOLEAN : MajorGC_sl_idle_c(s, l, idleFin)

\* :2309-2335 mark_again: adopt, then mark while work and budget remain
MajorGC_sl_mark(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_mark"
  /\ MajorGC_g' = MajorGC_AdG(MajorGC_g, MajorGC_d, MajorGC_h, s)
  /\ MajorGC_d' = MajorGC_AdD(MajorGC_g, MajorGC_d, MajorGC_h, s)
  /\ MajorGC_h' = MajorGC_AdH(MajorGC_g, MajorGC_h, s)
  /\ IF MajorGC_MarkingStarted /\ ~MajorGC_d[s].markDone /\ f.bud
     THEN MajorGC_SetF(s, l, [f EXCEPT !.pc = "mk_scan", !.r2 = "sl_fin1"])
     ELSE MajorGC_Go(s, l, "sl_fin1")
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

(* mark (major_gc.c:1694-1755): scan blocks from the mark stack; when it  *)
(* is empty set marking_done (:1719), read num_domains_to_mark (:1731),   *)
(* ephe_next_round if last (:1734-1741), CAS-decrement (:1745-1748).       *)
MajorGC_mk_scan(s, l) ==
  LET f == MajorGC_F(s, l)
      ms == MajorGC_d[s].mstack
  IN
  /\ f.pc = "mk_scan"
  /\ IF ms # {}
     THEN \E b \in ms, nb \in MajorGC_NextBud(s, f) :
            LET ch == MajorGC_Children(b)
                d1 == [MajorGC_d EXCEPT ![s].mstack = @ \ {b}]
            IN /\ MajorGC_h' = MajorGC_DkH(MajorGC_h, ch)        \* :1533-1570 mark_slice_darken
               /\ MajorGC_d' = MajorGC_DkD(d1, MajorGC_h, s, ch)
               /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, d1, MajorGC_h, s, ch)
               /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = IF nb THEN "mk_scan" ELSE f.r2,
                                               !.bud = nb])
     ELSE /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].markDone = TRUE]   \* :1719
          /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "mk_round", !.aux = MajorGC_g.toMark]) \* :1731
          /\ UNCHANGED <<MajorGC_g, MajorGC_h>>
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :1734-1741 if (domains_still_marking == 1) ephe_next_round () (:403-415)
MajorGC_mk_round(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "mk_round"
  /\ IF f.aux = 1
     THEN MajorGC_g' = [MajorGC_g EXCEPT !.epheDoneN = 0, !.epheRound = @ + 1]
     ELSE UNCHANGED MajorGC_g
  /\ MajorGC_Go(s, l, "mk_cas")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :1745-1748 atomic_compare_exchange_strong; work is committed (:2327)
MajorGC_mk_cas(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "mk_cas"
  /\ IF MajorGC_g.toMark = f.aux
     THEN \E rg \in {MajorGC_d[s].reqGlobal, FALSE} :
            /\ MajorGC_g' = [MajorGC_g EXCEPT !.toMark = @ - 1]
            /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = rg]
            /\ MajorGC_Go(s, l, f.r2)
     ELSE /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "mk_round", !.aux = MajorGC_g.toMark])
          /\ UNCHANGED <<MajorGC_g, MajorGC_d>>
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2337-2355 finalisers first (Phase_mark_final): caml_final_update_first
\* (finalise.c:116-127) then decrement; goto mark_again if marking reopened
MajorGC_sl_fin1(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_fin1"
  /\ IF ~MajorGC_MarkingStarted
     THEN /\ MajorGC_Go(s, l, "sl_last") /\ MajorGC_UCgdh          \* :2337 guard
     ELSE IF MajorGC_Ph = "mark_final" /\ ~MajorGC_d[s].finUpdFirst
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].finUpdFirst = TRUE]
          /\ MajorGC_g' = [MajorGC_g EXCEPT !.toFinalFirst = @ - 1]   \* :2350
          /\ MajorGC_Go(s, l, IF ~MajorGC_d[s].markDone /\ f.bud THEN "sl_mark" ELSE "sl_fin2")
          /\ UNCHANGED MajorGC_h
     ELSE /\ MajorGC_Go(s, l, "sl_fin2") /\ MajorGC_UCgdh
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2358-2363 finalisers last (Phase_sweep_ephe)
MajorGC_sl_fin2(s, l) ==
  /\ MajorGC_F(s, l).pc = "sl_fin2"
  /\ IF MajorGC_Ph = "sweep_ephe" /\ ~MajorGC_d[s].finUpdLast
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].finUpdLast = TRUE]
          /\ MajorGC_g' = [MajorGC_g EXCEPT !.toFinalLast = @ - 1]    \* :2361
     ELSE UNCHANGED <<MajorGC_d, MajorGC_g>>
  /\ MajorGC_Go(s, l, "sl_em")
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2366-2392 ephemeron marking of E for round saved_ephe_round
MajorGC_sl_em(s, l) ==
  LET f == MajorGC_F(s, l)
      h == MajorGC_h
  IN
  /\ f.pc = "sl_em"
  /\ IF /\ MajorGC_EpheMarkingOngoing
        /\ MajorGC_ETodo(h, s)
        /\ MajorGC_g.epheRound > MajorGC_d[s].epheRnd          \* :2370
        /\ f.bud
     THEN \E comp \in MajorGC_NextBud(s, f) :
          LET r == MajorGC_EMK(h, FALSE)
              h1 == [h EXCEPT !.key = r.key, !.eList = IF r.pres THEN "live" ELSE "todo"]
              dat == IF r.pres THEN {h.data} ELSE {}                \* :597-600 darken data
              d2 == MajorGC_DkD(MajorGC_d, h1, s, dat)
              mma == r.pres /\ h.data # "none" /\ ~d2[s].markDone   \* :601-611
          IN /\ MajorGC_h' = MajorGC_DkH(h1, dat)
             /\ MajorGC_d' = d2
             /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, MajorGC_d, h1, s, dat)
             /\ MajorGC_SetF(s, l, [f EXCEPT !.aux = MajorGC_g.epheRound, !.ok = comp,
                                             !.r2 = "sl_em_after",
                                             !.pc = IF mma THEN "mk_scan" ELSE "sl_em_after"])
     ELSE /\ MajorGC_Go(s, l, "sl_es") /\ MajorGC_UCgdh
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2393-2402 ephe_todo_list_emptied (:418-433) and record_ephe_marking_done
\* (:438-462), both under ephe_lock
MajorGC_sl_em_after(s, l) ==
  LET f == MajorGC_F(s, l)
      g == MajorGC_g
      emptied == ~MajorGC_ETodo(MajorGC_h, s)
      g1 == IF emptied
            THEN [g EXCEPT !.epheDoneN = @ - (IF MajorGC_d[s].epheRnd = g.epheRound THEN 1 ELSE 0),
                           !.epheTodoN = @ - 1]
            ELSE g
      remark == f.ok /\ ~MajorGC_d[s].markDone                    \* :2397-2398
      record == f.ok /\ MajorGC_d[s].markDone /\ f.aux = g1.epheRound
  IN
  /\ f.pc = "sl_em_after"
  /\ MajorGC_g' = IF record /\ ~emptied THEN [g1 EXCEPT !.epheDoneN = @ + 1] ELSE g1
  /\ MajorGC_d' = IF record THEN [MajorGC_d EXCEPT ![s].epheRnd = f.aux] ELSE MajorGC_d
  /\ MajorGC_Go(s, l, IF remark THEN "sl_mark" ELSE "sl_es")
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2406-2426 ephemeron sweeping: ephe_sweep (:635-655) pops E and cleans it
MajorGC_sl_es(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_es"
  /\ IF MajorGC_Ph = "sweep_ephe" /\ MajorGC_ETodo(MajorGC_h, s) /\ f.bud
     THEN /\ MajorGC_h' = [MajorGC_h EXCEPT !.eList = "pop"]          \* :641
          /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "ec_start", !.r2 = "sl_es_after"])
     ELSE /\ MajorGC_Go(s, l, "sl_complete") /\ UNCHANGED MajorGC_h
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :649-651 cons onto live; :2420-2424 todo empty -> decrement
MajorGC_sl_es_after(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_es_after"
  /\ \E nb \in MajorGC_NextBud(s, f) :
       /\ MajorGC_h' = [MajorGC_h EXCEPT !.eList = "live", !.eOwn = s]
       /\ MajorGC_g' = [MajorGC_g EXCEPT !.toEpheSweep = @ - 1]
       /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_complete", !.bud = nb])
  /\ UNCHANGED MajorGC_d /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2431-2445 complete GC phase: direct call in STW, otherwise
\* caml_try_run_on_all_domains(&stw_try_complete_gc_phase) (result ignored)
MajorGC_sl_complete(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_complete"
  /\ IF MajorGC_CompleteSM(MajorGC_g, MajorGC_h) \/ MajorGC_CompleteMF(MajorGC_g, MajorGC_h)
     THEN IF MajorGC_InStw(f)
          THEN /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "cp_arrive", !.r2 = "sl_complete_after"])
               /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
          ELSE IF MajorGC_CanCall(s)
          THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].fnReq = "cp"]
               /\ MajorGC_CallStw(s, MajorGC_CpKind)
               /\ MajorGC_Go(s, l, "sl_complete_after")
          \* structural bound MaxStwDepth: the try is not made and the
          \* slice ends (no goto mark_again on a phase it cannot complete)
          ELSE /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_complete_after", !.bud = FALSE])
               /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
     ELSE /\ MajorGC_Go(s, l, "sl_last")
          /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

\* :2446 if (get_major_slice_work(mode) > 0) goto mark_again (0 when an
\* interruptible slice has interrupts queued, :1205-1206)
MajorGC_sl_complete_after(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_complete_after"
  /\ MajorGC_Go(s, l, IF f.bud /\ (MajorGC_Unint(f) \/ ~pending[s]) THEN "sl_mark" ELSE "sl_last")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2473-2497 last phase complete: loop on stw_try_cycle_all_domains
MajorGC_sl_last(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_last"
  /\ IF MajorGC_CompleteSE(MajorGC_g, MajorGC_h)
     THEN MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_cyc", !.ssv = MajorGC_g.cycles]) \* :2480
     ELSE MajorGC_Go(s, l, f.r1)                                     \* slice returns
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2485-2497 while (saved == completed && is_complete_last_phase())
MajorGC_sl_cyc(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "sl_cyc"
  /\ IF f.ssv = MajorGC_g.cycles /\ MajorGC_CompleteSE(MajorGC_g, MajorGC_h)
     THEN IF MajorGC_InStw(f)
          THEN /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "tc_arrive", !.r2 = "sl_cyc"])
               /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
          ELSE IF MajorGC_CanCall(s)
          THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].fnReq = "tc"]
               /\ MajorGC_CallStw(s, "finish_cycle")
               /\ UNCHANGED MajorGC_fr
          ELSE /\ MajorGC_Go(s, l, f.r1)          \* structural bound MaxStwDepth
               /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
     ELSE /\ MajorGC_Go(s, l, f.r1)
          /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

(***************************************************************************)
(* caml_ephe_clean (weak.c:146-197), split at each shared access          *)
(***************************************************************************)
\* :152 phase test
MajorGC_ec_start(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "ec_start"
  /\ IF MajorGC_Ph # "sweep_ephe"
     THEN MajorGC_Go(s, l, f.r2)
     ELSE MajorGC_SetF(s, l, [f EXCEPT !.pc = "ec_read", !.ki = 0, !.rel = FALSE])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :157 child = Ephe_key(v, i); :159-165 Forward with a non-lazy forwardee?
MajorGC_ec_read(s, l) ==
  LET f == MajorGC_F(s, l)
      v == MajorGC_h.key[f.ki]
  IN
  /\ f.pc = "ec_read"
  /\ MajorGC_SetF(s, l, [f EXCEPT !.ch = v,
                                  !.pc = IF v = "l" /\ MajorGC_h.lazyFwd THEN "ec_store"
                                         ELSE "ec_test"])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :167 Field(v, i) = child = f  (stored before the liveness test)
MajorGC_ec_store(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "ec_store"
  /\ MajorGC_h' = [MajorGC_h EXCEPT !.key[f.ki] = "f"]
  /\ MajorGC_SetF(s, l, [f EXCEPT !.ch = "f", !.pc = "ec_test"])
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :175-178 if unmarked: release_data, Field(v, i) = caml_ephe_none
MajorGC_ec_test(s, l) ==
  LET f == MajorGC_F(s, l)
      dead == MajorGC_Dead(MajorGC_h, f.ch)
  IN
  /\ f.pc = "ec_test"
  /\ IF dead THEN MajorGC_h' = [MajorGC_h EXCEPT !.key[f.ki] = "none"]
             ELSE UNCHANGED MajorGC_h
  /\ MajorGC_SetF(s, l, [f EXCEPT !.rel = f.rel \/ dead,
                                  !.ki = IF f.ki = 0 THEN 1 ELSE f.ki,
                                  !.pc = IF f.ki = 0 THEN "ec_read" ELSE "ec_data"])
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :182-186 release the data
MajorGC_ec_data(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "ec_data"
  /\ IF MajorGC_h.data # "none" /\ f.rel
     THEN MajorGC_h' = [MajorGC_h EXCEPT !.data = "none"]
     ELSE UNCHANGED MajorGC_h
  /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = f.r2, !.ki = 0, !.ch = "none", !.rel = FALSE])
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* stw_try_complete_gc_phase (major_gc.c:2168-2189)                        *)
(***************************************************************************)
MajorGC_CPBody(g, h) ==
  IF MajorGC_CompleteSM(g, h) THEN [g EXCEPT !.phase = "mark_final"]          \* :2176-2177
  ELSE IF MajorGC_CompleteMF(g, h)
  THEN [g EXCEPT !.phase = "sweep_ephe", !.toEpheSweep = MajorGC_NPart]        \* :2178-2180, :465-468
  ELSE g

MajorGC_cp_arrive(s, l) ==
  /\ MajorGC_F(s, l).pc = "cp_arrive"
  /\ IF MajorGC_IsFinal(s)
     THEN LET g1 == MajorGC_CPBody(MajorGC_g, MajorGC_h) IN
          /\ MajorGC_g' = MajorGC_Release(g1)
          /\ MajorGC_gh' = MajorGC_RuleGh(MajorGC_g, g1)
          /\ MajorGC_Go(s, l, "cp_prep")
     ELSE /\ MajorGC_ArriveWait(s, l, "cp_wait") /\ MajorGC_UCgh
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ UNCHANGED core_vars

MajorGC_cp_wait(s, l) == MajorGC_BarWait(s, l, "cp_wait", "cp_prep")

\* :2184-2186 prepare_for_ephe_sweeping (:474-487)
MajorGC_cp_prep(s, l) ==
  LET f == MajorGC_F(s, l)
      h == MajorGC_h
  IN
  /\ f.pc = "cp_prep"
  /\ IF MajorGC_Ph = "sweep_ephe"
     THEN LET h1 == IF MajorGC_ELive(h, s) THEN [h EXCEPT !.eList = "todo"] ELSE h IN
          /\ MajorGC_h' = h1
          /\ MajorGC_g' = IF MajorGC_ETodo(h1, s) THEN MajorGC_g
                          ELSE [MajorGC_g EXCEPT !.toEpheSweep = @ - 1]   \* :484-486
     ELSE UNCHANGED <<MajorGC_g, MajorGC_h>>
  /\ MajorGC_Go(s, l, f.r2)
  /\ UNCHANGED MajorGC_d /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* stw_try_cycle_all_domains (major_gc.c:2000-2111)                        *)
(***************************************************************************)
\* :2011-2021 can_cycle_all_domains = is_complete_last_phase() in a barrier
MajorGC_tc_arrive(s, l) ==
  /\ MajorGC_F(s, l).pc = "tc_arrive"
  /\ IF MajorGC_IsFinal(s)
     THEN /\ MajorGC_g' = MajorGC_Release([MajorGC_g EXCEPT !.canCycle =
                                MajorGC_CompleteSE(MajorGC_g, MajorGC_h)])
          /\ MajorGC_Go(s, l, "tc_check")
     ELSE MajorGC_ArriveWait(s, l, "tc_wait")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_tc_wait(s, l) == MajorGC_BarWait(s, l, "tc_wait", "tc_check")

\* :2022 if (!can_cycle_all_domains) return; :2030-2033 memprof after-major
\* is the Memprof module's duty in the same callback
MajorGC_tc_check(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "tc_check"
  /\ MajorGC_Go(s, l, IF MajorGC_g.canCycle THEN "tc_minor" ELSE f.r2)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2044-2045 caml_empty_minor_heap_no_major_slice_from_stw (minor_gc.c:
\* 986-1000): setup samples caml_gc_mark_phase_requested (:898-909)
MajorGC_tc_minor(s, l) ==
  /\ MajorGC_F(s, l).pc = "tc_minor"
  /\ IF MajorGC_IsFinal(s)
     THEN /\ MajorGC_g' = MajorGC_Release([MajorGC_g EXCEPT !.markRequested = MajorGC_g.markReq,
                                                          !.markReq = FALSE])
          /\ MajorGC_Go(s, l, "tc_flip")
     ELSE MajorGC_ArriveWait(s, l, "tc_minor_wait")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_tc_minor_wait(s, l) == MajorGC_BarWait(s, l, "tc_minor_wait", "tc_flip")

\* cycle_major_heap_from_stw_single (major_gc.c:1918-1991)
MajorGC_FlipG(g) ==
  LET n == MajorGC_NPart IN
  [g EXCEPT !.cycles = @ + 1,                                   \* :1927
            !.toSweep = n, !.toMark = n,                       \* :1976-1977
            !.phase = "sweep_main",                            \* :1979
            !.markReq = FALSE,                                 \* :1984
            !.toFinalFirst = n, !.toFinalLast = n]             \* :1986-1989
MajorGC_FlipH(h) == [h EXCEPT !.col = [b \in MajorGC_Blk |-> MajorGC_Rot(h.col[b])]]

\* :2047-2050 the minor collection inside (minor_gc.c:952 custom_finalize_minor
\* may set requested_global_major_slice), then the flip in a barrier
MajorGC_tc_flip(s, l) ==
  /\ MajorGC_F(s, l).pc = "tc_flip"
  /\ \E rg \in IF MajorGC_CustomMem THEN {MajorGC_d[s].reqGlobal, TRUE}
                                    ELSE {MajorGC_d[s].reqGlobal} :
       MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = rg]
  /\ IF MajorGC_IsFinal(s)
     THEN LET g1 == MajorGC_FlipG(MajorGC_g) IN
          /\ MajorGC_g' = MajorGC_Release(g1)
          /\ MajorGC_h' = MajorGC_FlipH(MajorGC_h)
          /\ MajorGC_gh' = MajorGC_RuleGh(MajorGC_g, g1)
          /\ MajorGC_Go(s, l, "tc_reset")
     ELSE /\ MajorGC_ArriveWait(s, l, "tc_flip_wait")
          /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh
  /\ UNCHANGED core_vars

MajorGC_tc_flip_wait(s, l) == MajorGC_BarWait(s, l, "tc_flip_wait", "tc_reset")

\* :2062 caml_cycle_heap; :2066-2068 compaction if forced (hook: the
\* Fibers/Memprof duties of the same finish_cycle callback);
\* :2094-2099 per-domain resets
MajorGC_tc_reset(s, l) ==
  /\ MajorGC_F(s, l).pc = "tc_reset"
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].sweepDone = FALSE, ![s].markDone = FALSE,
                                    ![s].finUpdFirst = FALSE, ![s].finUpdLast = FALSE]
  /\ MajorGC_Go(s, l, "tc_end")
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2103 caml_global_barrier
MajorGC_tc_end(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "tc_end"
  /\ IF MajorGC_IsFinal(s)
     THEN /\ MajorGC_g' = MajorGC_Release(MajorGC_g)
          /\ MajorGC_Go(s, l, f.r2)
     ELSE MajorGC_ArriveWait(s, l, "tc_end_wait")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_tc_end_wait(s, l) ==
  /\ MajorGC_F(s, l).pc = "tc_end_wait"
  /\ MajorGC_BarWait(s, l, "tc_end_wait", MajorGC_F(s, l).r2)

(***************************************************************************)
(* stw_finish_major_cycle (major_gc.c:2542-2571), callback of "fmc"        *)
(***************************************************************************)
\* :2556 request_mark_phase
MajorGC_fmc_start(s, l) ==
  /\ MajorGC_F(s, l).pc = "fmc_start"
  /\ IF MajorGC_Ph = "sweep_main" THEN MajorGC_g' = [MajorGC_g EXCEPT !.markReq = TRUE]
                                  ELSE UNCHANGED MajorGC_g
  /\ MajorGC_Go(s, l, "fmc_minor")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2557-2558 -> minor_gc.c:994-996 setup in a barrier
MajorGC_fmc_minor(s, l) ==
  /\ MajorGC_F(s, l).pc = "fmc_minor"
  /\ IF MajorGC_IsFinal(s)
     THEN /\ MajorGC_g' = MajorGC_Release([MajorGC_g EXCEPT !.markRequested = MajorGC_g.markReq,
                                                          !.markReq = FALSE])
          /\ MajorGC_Go(s, l, "fmc_roots")
     ELSE MajorGC_ArriveWait(s, l, "fmc_minor_wait")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_fmc_minor_wait(s, l) == MajorGC_BarWait(s, l, "fmc_minor_wait", "fmc_roots")

\* minor_gc.c:947-948 caml_mark_roots_stw (major_gc.c:1832-1916): phase
\* change and global ephemeron preparation in a barrier (:1846-1856); the
\* global roots are darkened by one domain (:1883-1891, here: the final
\* arriver). minor_gc.c:952 custom_finalize_minor may set the global request.
MajorGC_fmc_roots(s, l) ==
  /\ MajorGC_F(s, l).pc = "fmc_roots"
  /\ \E rg \in IF MajorGC_CustomMem THEN {MajorGC_d[s].reqGlobal, TRUE}
                                    ELSE {MajorGC_d[s].reqGlobal} :
     LET d1 == [MajorGC_d EXCEPT ![s].reqGlobal = rg] IN
     IF MajorGC_g.markRequested /\ MajorGC_Ph = "sweep_main"         \* :1835-1836
     THEN IF MajorGC_IsFinal(s)
          THEN LET g1 == [MajorGC_g EXCEPT !.phase = "sweep_and_mark_main",
                                           !.epheDoneN = 0,
                                           !.epheTodoN = MajorGC_NPart,
                                           !.epheRound = 1]           \* :371-376
                   R == MajorGC_h.held
               IN /\ MajorGC_g' = MajorGC_Release(MajorGC_DkG(g1, d1, MajorGC_h, s, R))
                  /\ MajorGC_d' = MajorGC_DkD(d1, MajorGC_h, s, R)
                  /\ MajorGC_h' = MajorGC_DkH(MajorGC_h, R)
                  /\ MajorGC_Go(s, l, "fmc_roots_post")
          ELSE /\ MajorGC_ArriveWait(s, l, "fmc_roots_wait")
               /\ MajorGC_d' = d1 /\ UNCHANGED MajorGC_h
     ELSE /\ MajorGC_Go(s, l, "fmc_loop")
          /\ MajorGC_d' = d1 /\ UNCHANGED <<MajorGC_g, MajorGC_h>>
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_fmc_roots_wait(s, l) == MajorGC_BarWait(s, l, "fmc_roots_wait", "fmc_roots_post")

\* prepare_for_ephe_marking (major_gc.c:379-393) on domain s, applied to (g,d,h)
MajorGC_PrepH(h, s) == IF MajorGC_ELive(h, s) THEN [h EXCEPT !.eList = "todo"] ELSE h
MajorGC_PrepG(g, h, s) ==
  IF MajorGC_ETodo(MajorGC_PrepH(h, s), s) THEN g ELSE [g EXCEPT !.epheTodoN = @ - 1]

\* :1858-1870 prepare_for_ephe_marking, then adopt_orphaned_work
MajorGC_fmc_roots_post(s, l) ==
  LET h1 == MajorGC_PrepH(MajorGC_h, s)
      g1 == MajorGC_PrepG(MajorGC_g, MajorGC_h, s)
      d1 == [MajorGC_d EXCEPT ![s].epheRnd = 0]
  IN
  /\ MajorGC_F(s, l).pc = "fmc_roots_post"
  /\ MajorGC_g' = MajorGC_AdG(g1, d1, h1, s)
  /\ MajorGC_d' = MajorGC_AdD(g1, d1, h1, s)
  /\ MajorGC_h' = MajorGC_AdH(g1, h1, s)
  /\ MajorGC_Go(s, l, "fmc_loop")
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2566-2569 while (params.saved_major_cycles == caml_major_cycles_completed)
\*   major_collection_slice(10000000, participants, Slice_uninterruptible)
MajorGC_fmc_loop(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "fmc_loop"
  /\ IF f.sv = MajorGC_g.cycles
     THEN MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_adopt", !.r1 = "fmc_loop", !.bud = TRUE])
     ELSE MajorGC_Go(s, l, "cb_done")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* stw_global_major_slice (domain.c:2085-2093)
MajorGC_gms(s, l) ==
  /\ MajorGC_F(s, l).pc = "gms"
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqMajor = TRUE]
  /\ MajorGC_Go(s, l, "cb_done")
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* callback returns (domain.c:1943 / :1716)
MajorGC_cb_done(s, l) ==
  LET dn == MajorGC_g.secDone \cup {s} IN
  /\ MajorGC_F(s, l).pc = "cb_done"
  /\ Core_CbDutyDone(s, "MajorGC")
  /\ MajorGC_g' = IF dn = stwParticipants
                  THEN [MajorGC_g EXCEPT !.secDone = {}, !.secFn = "none"]
                  ELSE [MajorGC_g EXCEPT !.secDone = dn]
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh

\* Callback entry of this module's duty: stw_request.callback is the
\* function the leader requested (see header).
MajorGC_cb_init(s) ==
  LET l == Len(sstack[s])
      pub == MajorGC_g.secFn = "none"
      \* stw_request.callback/data were stored by the leader before it
      \* interrupted the others (domain.c caml_try_run_on_all_domains_with_
      \* spin_work): the first participant to enter reads them, leader or not
      fn == IF pub THEN MajorGC_d[stwLeader].fnReq ELSE MajorGC_g.secFn
      sv == IF pub THEN MajorGC_d[stwLeader].fnSaved ELSE MajorGC_g.secSaved
  IN
  /\ spc[s] \in {"s_cb", "h_cb"} /\ "MajorGC" \in cbTodo[s]
  /\ l \in MajorGC_Lvls
  /\ MajorGC_F(s, l).pc = "none"
  /\ stwLeader \in Slot
  /\ fn \in MajorGC_Fns
  /\ MajorGC_g' = IF pub THEN [MajorGC_g EXCEPT !.secFn = fn, !.secSaved = sv] ELSE MajorGC_g
  /\ MajorGC_SetF(s, l,
       CASE fn = "fmc" -> [MajorGC_NoFrame EXCEPT !.pc = "fmc_start", !.sv = sv] \* :2550
         [] fn = "tc"  -> [MajorGC_NoFrame EXCEPT !.pc = "tc_arrive", !.r2 = "cb_done"]
         [] fn = "cp"  -> [MajorGC_NoFrame EXCEPT !.pc = "cp_arrive", !.r2 = "cb_done"]
         [] OTHER      -> [MajorGC_NoFrame EXCEPT !.pc = "gms"])
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* caml_poll_gc_work (domain.c:2102-2158), from OCaml code (level 0) or    *)
(* from stw_handler's trailing poll (domain.c:1728, h_poll)                *)
(***************************************************************************)
\* :2135-2139 requested_minor_gc -> caml_empty_minor_heaps_once. One try
\* (the code loops until a minor cycle has started; if this try fails the
\* domain served another section, and the next idle slice asks again).
MajorGC_p_start(s, l) ==
  /\ MajorGC_F(s, l).pc = "p_start"
  /\ IF MajorGC_d[s].reqMinor /\ MajorGC_CanCall(s)
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqMinor = FALSE]
          /\ MajorGC_CallStw(s, "minor")
     ELSE UNCHANGED MajorGC_d /\ UNCHANGED core_vars
  /\ MajorGC_Go(s, l, "p_slice")
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

\* :2141-2146 a major slice if requested. Structural bound: no slice once
\* MajorGC_MaxCycles cycles completed.
MajorGC_p_slice(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ f.pc = "p_slice"
  /\ IF (MajorGC_d[s].reqMajor \/ MajorGC_d[s].reqGlobal) /\ MajorGC_g.cycles < MajorGC_MaxCycles
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqMajor = FALSE]       \* :2143
          /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "sl_adopt", !.r1 = "p_after_slice",
                                          !.bud = TRUE])
     ELSE /\ MajorGC_Go(s, l, "p_global") /\ UNCHANGED MajorGC_d
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* major_gc.c:2514-2518 interrupted auto slice: caml_request_major_slice(0)
MajorGC_p_after_slice(s, l) ==
  /\ MajorGC_F(s, l).pc = "p_after_slice"
  /\ IF pending[s] THEN MajorGC_d' = [MajorGC_d EXCEPT ![s].reqMajor = TRUE]
                   ELSE UNCHANGED MajorGC_d
  /\ MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = "p_global", !.r1 = "none"])
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2148-2149 caml_try_run_on_all_domains_async(&stw_global_major_slice)
MajorGC_p_global(s, l) ==
  /\ MajorGC_F(s, l).pc = "p_global"
  /\ IF MajorGC_d[s].reqGlobal /\ MajorGC_CanCall(s)
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].fnReq = "gms"]
          /\ MajorGC_CallStw(s, "major_slice")
          /\ MajorGC_Go(s, l, "p_global_ret")
     \* no request, or structural bound MaxStwDepth reached
     ELSE /\ MajorGC_Go(s, l, "p_done")
          /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

\* :2150-2152 clear the request only if this domain led the section
MajorGC_p_global_ret(s, l) ==
  /\ MajorGC_F(s, l).pc = "p_global_ret"
  /\ IF sres[s] THEN MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = FALSE]
                ELSE UNCHANGED MajorGC_d
  /\ MajorGC_Go(s, l, "p_done")
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :2157 return (to OCaml code, or to stw_handler's caller)
MajorGC_p_done(s, l) ==
  /\ MajorGC_F(s, l).pc = "p_done"
  /\ IF l = 0 THEN Core_SetActFrame(dlock[s], "none") ELSE Core_HandlerPollDone(s)
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* stw_handler's trailing poll starts (domain.c:1728). requested_major_slice
\* may be set by the global slice epoch (domain.c:2131-2133; nondeterministic).
MajorGC_h_poll_start(s) ==
  LET l == Len(sstack[s]) IN
  /\ spc[s] = "h_poll" /\ l \in MajorGC_Lvls /\ MajorGC_F(s, l).pc = "none"
  /\ \E rm \in {MajorGC_d[s].reqMajor, TRUE} :
       MajorGC_d' = [MajorGC_d EXCEPT ![s].reqMajor = rm]
  /\ MajorGC_SetF(s, l, [MajorGC_NoFrame EXCEPT !.pc = "p_start"])
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* caml_poll_gc_work from OCaml code (an allocation poll). Structural bound:
\* disabled after MajorGC_MaxCycles cycles.
MajorGC_caml_poll_gc_work(t) ==
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ MajorGC_Idle0(t)
  /\ MajorGC_g.cycles < MajorGC_MaxCycles
  /\ \E rm \in {MajorGC_d[S(t)].reqMajor, TRUE} :
       MajorGC_d' = [MajorGC_d EXCEPT ![S(t)].reqMajor = rm]
  /\ Core_SetActFrame(t, "MajorGC:poll")
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "p_start"])
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

\* the poll that finds a slice requested (allocation pacing, major_gc.c:
\* 1218-1231 / memory.c caml_alloc_shr -> caml_request_major_slice); the
\* fairness of MajorCycleProgress assumes such polls keep coming
MajorGC_caml_poll_gc_work_Req(t) ==
  MajorGC_caml_poll_gc_work(t) /\ MajorGC_d'[S(t)].reqMajor

(***************************************************************************)
(* Opportunistic slices (MI-majorgc-1). caml_opportunistic_major_          *)
(* collection_slice -> major_collection_slice(.., Slice_opportunistic)     *)
(* (major_gc.c:3976-3983) runs from three spin waits of a domain         *)
(* that is inside an STW section with at least one other participant:    *)
(*  - the STW entry spin, stw_wait_for_running (domain.c:2423-2455),     *)
(*    only for sections with enter_spin_callback, i.e. the minor           *)
(*    sections of caml_try_empty_minor_heap_on_all_domains (minor_gc.c     *)
(*    :1884-1890): spc s_barrier_wait / h_barrier_wait, kind "minor";      *)
(*  - minor_gc_leave_barrier (minor_gc.c:1194, slice at :1687), in every  *)
(*    minor collection of an STW section: the "minor" kind, and the minors of    *)
(*    stw_finish_major_cycle (frame at fmc_roots, before caml_mark_roots_  *)
(*    stw) and stw_try_cycle_all_domains (frame at tc_flip);               *)
(*  - the global-roots wait at the end of caml_mark_roots_stw (major_gc.c  *)
(*    :3165-3171): the "minor" kind, or the fmc frame between              *)
(*    fmc_roots_post and its first slice (pc fmc_loop, r1 still none).     *)
(* One atomic step per slice whose effect the model sees. An opportunistic *)
(* slice does: adopt_orphaned_work; sweeping; the idle-phase test         *)
(* (request_mark_phase, and caml_request_minor_gc if it did no sweep work);*)
(* marking (mark(), up to marking_done and the num_domains_to_mark CAS);   *)
(* nothing else: finalisers, ephemerons, phase completion and the cycle   *)
(* end are skipped (major_gc.c :3606 mode != Slice_opportunistic, :3784). *)
(* Its slice_target is the current work counter (update_major_slice_work,  *)
(* howmuch > 0), so every commit_major_slice_work clears                   *)
(* requested_global_major_slice (:2288-2292), also on the no-work shortcut *)
(* (:3467-3470) that the global-roots wait reaches (it calls the slice     *)
(* without caml_opportunistic_major_work_available).                       *)
(***************************************************************************)
MajorGC_OppCtx(s) ==
  LET l == Len(sstack[s]) IN
  /\ MajorGC_NPart > 1
  /\ \/ stwKind = "minor" /\ spc[s] \in {"s_barrier_wait", "h_barrier_wait", "s_cb", "h_cb"}
     \/ /\ spc[s] \in {"s_cb", "h_cb"} /\ l \in MajorGC_Lvls
        /\ \/ MajorGC_F(s, l).pc \in {"fmc_roots", "tc_flip"}
           \/ MajorGC_F(s, l).pc = "fmc_loop" /\ MajorGC_F(s, l).r1 = "none"

\* caml_opportunistic_major_work_available (major_gc.c :3418-3422)
MajorGC_OppWork(s) ==
  ~MajorGC_d[s].sweepDone \/ (MajorGC_MarkingStarted /\ ~MajorGC_d[s].markDone)

MajorGC_opp_slice(s) ==
  LET d0 == MajorGC_d[s] IN
  /\ MajorGC_OppCtx(s) /\ d0.hasState
  /\ IF ~MajorGC_OppWork(s)
     THEN \* :3467-3470 shortcut: commit_major_slice_work(0)
          /\ d0.reqGlobal
          /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = FALSE]
          /\ UNCHANGED <<MajorGC_g, MajorGC_h>>
     ELSE
     \* swFin: the sweep loop ended with sweeping_done (else the budget is
     \* spent and nothing else runs); idleFin: the idle phase is over
     \* (pacing); mkB: the named blocks this slice scans; mkFin: mark()
     \* reaches the empty stack (else the budget is spent)
     \E swFin \in IF d0.sweepDone THEN {TRUE} ELSE BOOLEAN, idleFin \in BOOLEAN,
        mkB \in SUBSET d0.mstack, mkFin \in BOOLEAN :
     LET g1 == MajorGC_AdG(MajorGC_g, MajorGC_d, MajorGC_h, s)       \* :3505 adopt
         d1 == MajorGC_AdD(MajorGC_g, MajorGC_d, MajorGC_h, s)
         h1 == MajorGC_AdH(MajorGC_g, MajorGC_h, s)
         sw == ~d0.sweepDone /\ swFin                                  \* :3511-3524
         d2 == [d1 EXCEPT ![s].sweepDone = d0.sweepDone \/ sw, ![s].reqGlobal = FALSE]
         g2 == IF sw THEN [g1 EXCEPT !.toSweep = @ - 1] ELSE g1
         h2 == IF sw THEN MajorGC_SweepH(h1, s) ELSE h1
         idle == swFin /\ MajorGC_Ph = "sweep_main" /\ idleFin        \* :3529-3561
         g3 == IF idle THEN [g2 EXCEPT !.markReq = TRUE] ELSE g2
         d3 == IF idle /\ d0.sweepDone THEN [d2 EXCEPT ![s].reqMinor = TRUE] ELSE d2
         mk == swFin /\ MajorGC_MarkingStarted /\ ~d3[s].markDone      \* :3566-3591
         ch == UNION {MajorGC_Children(b) : b \in mkB}
         d4 == IF mk THEN MajorGC_DkD([d3 EXCEPT ![s].mstack = @ \ mkB], h2, s, ch) ELSE d3
         g4 == IF mk THEN MajorGC_DkG(g3, [d3 EXCEPT ![s].mstack = @ \ mkB], h2, s, ch) ELSE g3
         h4 == IF mk THEN MajorGC_DkH(h2, ch) ELSE h2
         fin == mk /\ mkFin /\ d4[s].mstack = {}                      \* mark(): :2786-2851
     IN /\ mk \/ mkB = {}
        /\ MajorGC_h' = h4
        /\ MajorGC_d' = IF fin THEN [d4 EXCEPT ![s].markDone = TRUE] ELSE d4
        /\ MajorGC_g' = IF fin
                        THEN [g4 EXCEPT !.toMark = @ - 1,
                                        !.epheDoneN = IF g4.toMark = 1 THEN 0 ELSE @,
                                        !.epheRound = IF g4.toMark = 1 THEN @ + 1 ELSE @]
                        ELSE g4
  /\ UNCHANGED MajorGC_fr /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* caml_finish_major_cycle (major_gc.c:2573-2584), level 0 only            *)
(***************************************************************************)
MajorGC_fc_loop(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ l = 0 /\ f.pc = "fc_loop"
  /\ IF f.sv = MajorGC_g.cycles                                       \* :2577
     THEN /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].fnReq = "fmc",
                                            ![s].fnSaved = MajorGC_g.cycles] \* :2580
          /\ MajorGC_CallStw(s, "finish_cycle")                      \* :2582
          /\ UNCHANGED MajorGC_fr
     ELSE /\ MajorGC_Go(s, l, f.r1)
          /\ UNCHANGED MajorGC_d /\ UNCHANGED core_vars
  /\ UNCHANGED <<MajorGC_g, MajorGC_h>> /\ MajorGC_UCgh

\* Gc.full_major (gc_ctrl.c:266-281): MajorGC_FullMajorIters times
\* caml_finish_major_cycle then caml_process_pending_actions_res
MajorGC_caml_gc_full_major(t) ==
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ MajorGC_Idle0(t)
  /\ MajorGC_g.cycles < MajorGC_MaxCycles
  /\ Core_SetActFrame(t, "MajorGC:full_major")
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "fc_loop", !.r1 = "fm_iter",
                                                   !.sv = MajorGC_g.cycles,
                                                   !.op = "MajorGC:full_major"])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* Gc.compact (gc_ctrl.c caml_gc_compaction): the same three iterations of
\* caml_finish_major_cycle + caml_reset_major_pacing +
\* caml_process_pending_actions_res (break on an exception, as Gc.full_major
\* returns); the third cycle end compacts (force_compaction = 1, the
\* compaction scan of the Fibers duty: Fibers_CycleEnd(s, TRUE)). MajorGC's
\* own state does not see the compaction (MI-cross-2, Stage 4 majorgc4)
MajorGC_caml_gc_compact(t) ==
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ MajorGC_Idle0(t)
  /\ MajorGC_g.cycles < MajorGC_MaxCycles
  /\ Core_SetActFrame(t, "MajorGC:compact")
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "fc_loop", !.r1 = "fm_iter",
                                                   !.sv = MajorGC_g.cycles,
                                                   !.op = "MajorGC:compact"])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* gc_ctrl.c:274 caml_process_pending_actions_res (a poll point), MI-memprof-5:
\* caml_do_pending_actions_res serves a queued interrupt (domain.c:2160-2172),
\* then runs every delayable action: signal handlers, memprof callbacks (the
\* promotion/deallocation callbacks the cycle made pending), finalisers
\* (signals.c:349-391). Those are OCaml code at a plain poll point, so the
\* thread's activity is "none" while they run (Core's and the modules' poll
\* and callback steps take them); MajorGC's frame 0 stays at "fm_acts" and
\* MajorGC's level-0 starters wait for it (MajorGC_Idle0).
MajorGC_fm_iter(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "fm_iter"
  /\ dlock[s] \in Thr /\ Free(dlock[s])
  /\ Core_SetActFrame(dlock[s], "none")
  /\ MajorGC_Go(s, l, "fm_acts")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* gc_ctrl.c:274 caml_process_pending_actions_res returns (no exception):
\* back to the caller's activity (kept in the frame's op)
MajorGC_fm_acts_done(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ l = 0 /\ f.pc = "fm_acts"
  /\ dlock[s] \in Thr /\ pc[dlock[s]] = "run" /\ mact[dlock[s]] = "none" /\ Free(dlock[s])
  /\ Core_SetActFrame(dlock[s], f.op)
  /\ MajorGC_Go(s, l, "fm_next")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* gc_ctrl.c:272 next iteration, or return
MajorGC_fm_next(s, l) ==
  LET f == MajorGC_F(s, l) IN
  /\ l = 0 /\ f.pc = "fm_next"
  /\ IF f.it + 1 < MajorGC_FullMajorIters
     THEN /\ MajorGC_SetF(s, l, [f EXCEPT !.it = @ + 1, !.sv = MajorGC_g.cycles,
                                          !.pc = "fc_loop"])
          /\ UNCHANGED core_vars
     ELSE /\ Core_SetActFrame(dlock[s], "none")
          /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* Gc.major_slice n (gc_ctrl.c caml_gc_major_slice): caml_major_collection_
\* slice(n), a Slice_uninterruptible slice outside STW (n # AUTO), then
\* caml_process_pending_actions_res. That trailing call holds no MajorGC
\* state: once the slice has returned the thread is back at a plain poll
\* point, where Core's pending-action steps and MajorGC_caml_poll_gc_work
\* take it (so the frame ends at ms_done). Structural bound as for the polls.
MajorGC_caml_gc_major_slice(t) ==
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ MajorGC_Idle0(t)
  /\ MajorGC_g.cycles < MajorGC_MaxCycles
  /\ Core_SetActFrame(t, "MajorGC:major_slice")
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "sl_adopt", !.r1 = "ms_done",
                                                   !.bud = TRUE])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* the slice returned (before caml_process_pending_actions_res)
MajorGC_ms_done(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "ms_done"
  /\ Core_SetActFrame(dlock[s], "none")
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

(***************************************************************************)
(* Mutator heap operations (Scenario 5)                                    *)
(***************************************************************************)
\* Weak.get/check/blit (caml_ephe_get_key / check_key / blit_key on key 1)
\* and Ephemeron get_data / check_data / blit_data (weak.c:286-438)
MajorGC_weak_start(t, op) ==
  /\ MajorGC_Heap /\ op \in MajorGC_WeakOps
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ MajorGC_Idle0(t)
  /\ Core_SetActFrame(t, "MajorGC:weak")
  /\ MajorGC_SetF(S(t), 0,
       IF op \in {"get", "check", "blit"}
       THEN [MajorGC_NoFrame EXCEPT !.pc = "wk_check", !.op = op]
       ELSE [MajorGC_NoFrame EXCEPT !.pc = "ec_start", !.r2 = "wd_read", !.op = op])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* do_check_key_clean (weak.c:128-144): :134 phase; :136 read; :139 test
MajorGC_wk_check(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "wk_check"
  /\ MajorGC_Go(s, l, IF MajorGC_Ph = "sweep_ephe" /\ MajorGC_Dead(MajorGC_h, MajorGC_h.key[1])
                      THEN "wk_clear" ELSE "wk_read")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* weak.c:140-141
MajorGC_wk_clear(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "wk_clear"
  /\ MajorGC_h' = [MajorGC_h EXCEPT !.key[1] = "none", !.data = "none"]
  /\ MajorGC_Go(s, l, "wk_read")
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* Ghost for EpheKeyLiveOrNone: in Phase_sweep_ephe an unmarked value is dead
MajorGC_ReadGh(op, v) ==
  IF MajorGC_Ph = "sweep_ephe" /\ MajorGC_Dead(MajorGC_h, v)
  THEN [MajorGC_gh EXCEPT !.deadRead = @ \cup {op}] ELSE MajorGC_gh

\* the untested re-read: weak.c:295 (get), :352 (check), :393 (blit);
\* get darkens it (:300-301); blit copies it into the destination (:393)
MajorGC_wk_read(s, l) ==
  LET f == MajorGC_F(s, l)
      v == MajorGC_h.key[1]
      B == IF f.op = "get" /\ MajorGC_MarkingStarted THEN {v} ELSE {}
  IN
  /\ l = 0 /\ f.pc = "wk_read"
  /\ MajorGC_gh' = MajorGC_ReadGh(f.op, v)
  /\ MajorGC_h' = MajorGC_DkH(MajorGC_h, B)
  /\ MajorGC_d' = MajorGC_DkD(MajorGC_d, MajorGC_h, s, B)
  /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, MajorGC_d, MajorGC_h, s, B)
  /\ MajorGC_Go(s, l, "wk_done")
  /\ UNCHANGED core_vars

\* data read after caml_ephe_clean: weak.c:295 (get_data, darkened :300),
\* :352 (check_data), :430 (blit_data, darkened :432-433)
MajorGC_wd_read(s, l) ==
  LET f == MajorGC_F(s, l)
      v == MajorGC_h.data
      B == IF f.op \in {"get_data", "blit_data"} /\ MajorGC_MarkingStarted THEN {v} ELSE {}
  IN
  /\ l = 0 /\ f.pc = "wd_read"
  /\ MajorGC_gh' = MajorGC_ReadGh(f.op, v)
  /\ MajorGC_h' = MajorGC_DkH(MajorGC_h, B)
  /\ MajorGC_d' = MajorGC_DkD(MajorGC_d, MajorGC_h, s, B)
  /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, MajorGC_d, MajorGC_h, s, B)
  /\ MajorGC_Go(s, l, "wk_done")
  /\ UNCHANGED core_vars

MajorGC_wk_done(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "wk_done"
  /\ Core_SetActFrame(dlock[s], "none")
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* Lazy.force l (CamlinternalLazy.force_lazy_block -> caml_obj_make_forward):
\* l becomes a Forward_tag block pointing to f
MajorGC_caml_lazy_force(t) ==
  /\ MajorGC_Heap
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ "l" \in MajorGC_h.held /\ ~MajorGC_h.lazyFwd
  /\ MajorGC_h' = [MajorGC_h EXCEPT !.lazyFwd = TRUE]
  /\ UNCHANGED <<MajorGC_g, MajorGC_d, MajorGC_fr>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* The program drops a reference (overwrites the field holding b with
\* caml_modify, memory.c: deletion barrier darkens the old value while
\* marking has started)
MajorGC_caml_modify_drop(t, b) ==
  LET B == IF MajorGC_MarkingStarted THEN {b} ELSE {} IN
  /\ MajorGC_Heap
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ b \in MajorGC_h.held
  /\ MajorGC_h' = [MajorGC_DkH(MajorGC_h, B) EXCEPT !.held = @ \ {b}]
  /\ MajorGC_d' = MajorGC_DkD(MajorGC_d, MajorGC_h, S(t), B)
  /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, MajorGC_d, MajorGC_h, S(t), B)
  /\ UNCHANGED MajorGC_fr /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* Gc.finalise / Gc.finalise_last (finalise.c:176-210 caml_final_register)
MajorGC_caml_final_register(t) ==
  /\ MajorGC_Finalisers
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ ~MajorGC_d[S(t)].finHas
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)].finHas = TRUE]
  /\ UNCHANGED <<MajorGC_g, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* caml_alloc_custom_mem -> caml_adjust_gc_speed (memory.c:402-404,
\* signals.c:263): requested_global_major_slice
MajorGC_caml_adjust_gc_speed(t) ==
  /\ MajorGC_CustomMem
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ ~MajorGC_d[S(t)].reqGlobal
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)].reqGlobal = TRUE]
  /\ UNCHANGED <<MajorGC_g, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* Work this module does inside the minor-GC STW callback (Core does not  *)
(* register MajorGC for kind "minor"; Core change request). Taken while   *)
(* the minor section is open and no participant has left the callback.    *)
(***************************************************************************)
\* minor_gc.c:947-948 caml_mark_roots_stw for all participants at once
MajorGC_caml_mark_roots_stw_minor(s) ==
  LET P == stwParticipants
      h == MajorGC_h
      ownerP == h.eOwn \in P /\ h.eList = "live"
      h1 == IF ownerP THEN [h EXCEPT !.eList = "todo"] ELSE h     \* :379-393 for each p
      \* caml_gc_mark_phase_requested was sampled and cleared by the
      \* section's leader_setup (MajorGC_minor_leader_setup)
      g1 == [MajorGC_g EXCEPT !.markRequested = FALSE,
                              !.phase = "sweep_and_mark_main",     \* :1848
                              !.epheDoneN = 0, !.epheRound = 1,
                              !.epheTodoN = IF ownerP THEN 1 ELSE 0]
      d1 == [p \in Slot |-> IF p \in P THEN [MajorGC_d[p] EXCEPT !.epheRnd = 0]
                            ELSE MajorGC_d[p]]
      g2 == MajorGC_AdG(g1, d1, h1, s)
      d2 == MajorGC_AdD(g1, d1, h1, s)
      h2 == MajorGC_AdH(g1, h1, s)
      R == h.held                                                \* global roots :1888
  IN
  /\ stwKind = "minor" /\ spc[s] \in {"s_cb", "h_cb"}
  /\ stillProc = Cardinality(P)
  /\ MajorGC_g.markRequested /\ MajorGC_Ph = "sweep_main"
  /\ MajorGC_g' = MajorGC_DkG(g2, d2, h2, s, R)
  /\ MajorGC_d' = MajorGC_DkD(d2, h2, s, R)
  /\ MajorGC_h' = MajorGC_DkH(h2, R)
  /\ UNCHANGED MajorGC_fr /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* caml_try_empty_minor_heap_on_all_domains passes caml_empty_minor_heap_setup
\* as leader_setup: the leader runs it under all_domains_lock once it has
\* claimed stw_leader, before interrupting the others (domain.c
\* caml_try_run_on_all_domains_with_spin_work, leader_setup call). It
\* samples and clears caml_gc_mark_phase_requested (minor_gc.c
\* caml_empty_minor_heap_setup), so another domain sees the request
\* cleared from here on, not from the root marking. Logged only when the
\* request was set (Stage 4 majorgc4: observed by a second domain's slice
\* between the claim and the callback)
MajorGC_minor_leader_setup(s) ==
  /\ spc[s] = "s_locked" /\ skind[s] = "minor"
  /\ stwLeader = NoSlot /\ stwSuspended = 0
  /\ MajorGC_g.markReq
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.markReq = FALSE, !.markRequested = TRUE]
  /\ UNCHANGED <<MajorGC_d, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* minor_gc.c:952 custom_finalize_minor -> caml_adjust_gc_speed for a
\* promoted custom block with mem (ledger D-5 step 1)
MajorGC_custom_finalize_minor(s) ==
  /\ MajorGC_CustomMem
  /\ stwKind = "minor" /\ spc[s] \in {"s_cb", "h_cb"}
  /\ MajorGC_d[s].hasState /\ ~MajorGC_d[s].reqGlobal
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].reqGlobal = TRUE]
  /\ UNCHANGED <<MajorGC_g, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

(***************************************************************************)
(* Lifecycle labels owned by this module                                    *)
(***************************************************************************)
\* domain.c:940-942 caml_init_major_gc (major_gc.c:2649-2700), success
MajorGC_caml_init_major_gc(t) ==
  LET sm == MajorGC_Ph = "sweep_main" IN
  /\ CoreStep_dc_init_major(t, TRUE)
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)] = MajorGC_DomInit(~sm)]   \* :2667-2678
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.toMark = @ + (IF sm THEN 1 ELSE 0), \* :2672
                                    !.toFinalFirst = @ + 1,             \* :2696
                                    !.toFinalLast = @ + 1]              \* :2697
  /\ UNCHANGED <<MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh

\* FAULT (§3.3 malloc failure): mark stack allocation fails (:2650-2659),
\* before sweeping_done/marking_done are written: they keep the slot's
\* values (0 for a fresh slot, the last domain's for a reused
\* caml_domain_state, domain.c domain_create) (MI-majorgc-3)
MajorGC_caml_init_major_gc_FailEarly(t) ==
  /\ CoreStep_dc_init_major(t, FALSE)
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)] =
                     [MajorGC_DomNone EXCEPT !.sweepDone = MajorGC_d[S(t)].sweepDone,
                                             !.markDone = MajorGC_d[S(t)].markDone]]
  /\ UNCHANGED <<MajorGC_g, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh

\* FAULT (§3.3 malloc failure): caml_alloc_final_info (:2681-2686) or
\* caml_alloc_ephe_info (:2687-2694) fails after :2672 raised to_mark
MajorGC_caml_init_major_gc_FailLate(t) ==
  LET sm == MajorGC_Ph = "sweep_main" IN
  /\ CoreStep_dc_init_major(t, FALSE)
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)] = [MajorGC_DomNone EXCEPT !.sweepDone = TRUE,
                                                                   !.markDone = ~sm]]
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.toMark = @ + (IF sm THEN 1 ELSE 0)]
  /\ UNCHANGED <<MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh

\* domain.c:1021-1022 caml_teardown_major_gc (major_gc.c:2702-2720): frees
\* the mark stack, changes no counter
MajorGC_caml_teardown_major_gc(t) ==
  /\ CoreStep_dcf_teardown_major(t)
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)].hasState = FALSE]
  /\ UNCHANGED <<MajorGC_g, MajorGC_h, MajorGC_fr>> /\ MajorGC_UCgh

\* domain.c:2286 caml_finish_sweeping (major_gc.c:2632-2647): the sweep
\* finishes (:2636-2642)
MajorGC_caml_finish_sweeping(t) ==
  /\ CoreStep_t_finish_sweeping(t)
  /\ MajorGC_F(S(t), 0).pc = "none"
  /\ IF MajorGC_d[S(t)].sweepDone
     THEN UNCHANGED <<MajorGC_g, MajorGC_d, MajorGC_h>>               \* :2634
     ELSE /\ MajorGC_d' = [MajorGC_d EXCEPT ![S(t)].sweepDone = TRUE]
          /\ MajorGC_g' = [MajorGC_g EXCEPT !.toSweep = @ - 1]
          /\ MajorGC_h' = MajorGC_SweepH(MajorGC_h, S(t))
  /\ UNCHANGED MajorGC_fr /\ MajorGC_UCgh

\* major_gc.c:2644 caml_handle_incoming_interrupts between sweep chunks
MajorGC_caml_finish_sweeping_Interrupt(t) ==
  /\ At(t, "t_finish_sweeping") /\ ~MajorGC_d[S(t)].sweepDone
  /\ Core_PollFrame(t)
  /\ UNCHANGED MajorGC_vars

\* domain.c:2292-2293 caml_finish_major_cycle(0) (last only)
MajorGC_t_finish_major_cycle_Begin(t) ==
  /\ At(t, "t_finish_major_cycle") /\ Free(t) /\ MajorGC_F(S(t), 0).pc = "none"
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "fc_loop", !.r1 = "tfmc_done",
                                                   !.sv = MajorGC_g.cycles])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_tfmc_done(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "tfmc_done"
  /\ CoreStep_t_finish_major_cycle(dlock[s])
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* domain.c:2295 caml_finish_marking (major_gc.c:2614-2630) -> empty_mark_stack
\* (:2593-2612)
MajorGC_t_finish_marking_Begin(t) ==
  /\ At(t, "t_finish_marking") /\ Free(t) /\ MajorGC_F(S(t), 0).pc = "none"
  /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "tm_check"])
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

MajorGC_tm_check(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "tm_check"
  /\ IF MajorGC_d[s].markDone                                         \* :2595
     THEN /\ CoreStep_t_finish_marking(dlock[s])
          /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
          /\ UNCHANGED MajorGC_g
     ELSE IF ~MajorGC_MarkingStarted                                  \* :2599-2603
     THEN /\ MajorGC_g' = [MajorGC_g EXCEPT !.markReq = TRUE]          \* request_mark_phase
          /\ MajorGC_CallStw(s, "minor")                              \* caml_empty_minor_heaps_once
          /\ UNCHANGED MajorGC_fr
     ELSE /\ MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = "mk_scan", !.r2 = "tm_handle"])
          /\ UNCHANGED MajorGC_g /\ UNCHANGED core_vars               \* :2604 mark(1000)
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh

\* :2605 caml_handle_incoming_interrupts
MajorGC_tm_handle(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "tm_handle"
  /\ IF pending[s] THEN Core_PollFrame(dlock[s]) ELSE UNCHANGED core_vars
  /\ MajorGC_Go(s, l, "tm_check")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

\* domain.c:2299 caml_orphan_ephemerons (major_gc.c:694-739)
MajorGC_t_orphan_ephe_Begin(t) ==
  /\ At(t, "t_orphan_ephe") /\ Free(t) /\ MajorGC_F(S(t), 0).pc = "none"
  /\ IF MajorGC_ETodo(MajorGC_h, S(t)) \/ MajorGC_ELive(MajorGC_h, S(t))
     THEN /\ MajorGC_SetF(S(t), 0, [MajorGC_NoFrame EXCEPT !.pc = "oe_mark"])
          /\ UNCHANGED core_vars
     ELSE /\ CoreStep_t_orphan_ephe(t)                                \* :699-701
          /\ UNCHANGED MajorGC_fr
  /\ MajorGC_UCgdh /\ MajorGC_UCgh

MajorGC_oe_mark(s, l) ==
  LET f == MajorGC_F(s, l)
      h == MajorGC_h
  IN
  /\ l = 0 /\ f.pc = "oe_mark"
  /\ IF MajorGC_EpheMarkingOngoing /\ MajorGC_ETodo(h, s)
     \* :703-710 force all ephemerons on todo and their data alive
     THEN LET r == MajorGC_EMK(h, TRUE)
              h1 == [h EXCEPT !.key = r.key, !.eList = "live"]
              dat == {h.data}
              d2 == MajorGC_DkD(MajorGC_d, h1, s, dat)
              mma == h.data # "none" /\ ~d2[s].markDone
          IN /\ MajorGC_h' = MajorGC_DkH(h1, dat)
             /\ MajorGC_d' = d2
             /\ MajorGC_g' = MajorGC_DkG(MajorGC_g, MajorGC_d, h1, s, dat)
             /\ MajorGC_SetF(s, l, [f EXCEPT !.r2 = "oe_emptied",
                                             !.pc = IF mma THEN "mk_scan" ELSE "oe_emptied"])
     ELSE IF MajorGC_Ph = "sweep_ephe" /\ MajorGC_ETodo(h, s)
     \* :711-720 sweep the todo list before orphaning
     THEN /\ MajorGC_h' = [h EXCEPT !.eList = "pop"]
          /\ MajorGC_SetF(s, l, [f EXCEPT !.pc = "ec_start", !.r2 = "oe_swept"])
          /\ UNCHANGED <<MajorGC_g, MajorGC_d>>
     ELSE /\ MajorGC_Go(s, l, "oe_push") /\ MajorGC_UCgdh
  /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :709 ephe_todo_list_emptied
MajorGC_oe_emptied(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "oe_emptied"
  /\ MajorGC_g' = [MajorGC_g EXCEPT
                     !.epheDoneN = @ - (IF MajorGC_d[s].epheRnd = MajorGC_g.epheRound THEN 1 ELSE 0),
                     !.epheTodoN = @ - 1]
  /\ MajorGC_Go(s, l, "oe_push")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :649-651 cons onto live; :719 decrement num_domains_to_ephe_sweep
MajorGC_oe_swept(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "oe_swept"
  /\ MajorGC_h' = [MajorGC_h EXCEPT !.eList = "live", !.eOwn = s]
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.toEpheSweep = @ - 1]
  /\ MajorGC_Go(s, l, "oe_push")
  /\ UNCHANGED MajorGC_d /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :726-733 append the live list to orph_structs.ephe_list_live
MajorGC_oe_push(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "oe_push"
  /\ IF MajorGC_ELive(MajorGC_h, s) THEN MajorGC_h' = [MajorGC_h EXCEPT !.eOwn = NoSlot]
                                    ELSE UNCHANGED MajorGC_h
  /\ CoreStep_t_orphan_ephe(dlock[s])
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ UNCHANGED <<MajorGC_g, MajorGC_d>> /\ MajorGC_UCgh

\* domain.c:2300 caml_orphan_finalisers (major_gc.c:741-788)
\* :745-747 have finalisers: atomic increment of num_domains_orphaning_finalisers
MajorGC_t_orphan_final_Begin(t) ==
  LET s == S(t) IN
  /\ At(t, "t_orphan_final") /\ Free(t) /\ MajorGC_F(s, 0).pc = "none"
  /\ IF MajorGC_d[s].finHas
     THEN /\ MajorGC_g' = [MajorGC_g EXCEPT !.orphaning = @ + 1]
          /\ MajorGC_gh' = [MajorGC_gh EXCEPT !.orphCycle[s] = MajorGC_g.cycles]
          /\ MajorGC_SetF(s, 0, [MajorGC_NoFrame EXCEPT !.pc = "of_phase"])
     ELSE /\ MajorGC_SetF(s, 0, [MajorGC_NoFrame EXCEPT !.pc = "of_upd"])
          /\ UNCHANGED MajorGC_g /\ MajorGC_UCgh
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ UNCHANGED core_vars

\* :753-759 not in a mark/sweep phase: force the cycle to end
MajorGC_of_phase(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "of_phase"
  /\ IF MajorGC_Ph \notin {"sweep_main", "sweep_and_mark_main"}
     THEN MajorGC_SetF(s, l, [MajorGC_F(s, l) EXCEPT !.pc = "fc_loop", !.r1 = "of_push",
                                                     !.sv = MajorGC_g.cycles])
     ELSE MajorGC_Go(s, l, "of_push")
  /\ MajorGC_UCgdh /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :763-770 push onto orph_structs.final_info under orphaned_lock, then a
\* fresh (zeroed, finalise.c:414-421) final_info
MajorGC_of_push(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "of_push"
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.orphFinal = @ + 1]
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].finHas = FALSE, ![s].finUpdFirst = FALSE,
                                    ![s].finUpdLast = FALSE]
  /\ MajorGC_Go(s, l, "of_decr")
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh /\ UNCHANGED core_vars

\* :773 the only decrement of num_domains_orphaning_finalisers
MajorGC_of_decr(s, l) ==
  /\ l = 0 /\ MajorGC_F(s, l).pc = "of_decr"
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.orphaning = @ - 1]
  /\ MajorGC_gh' = [MajorGC_gh EXCEPT !.orphCycle[s] = -1]
  /\ MajorGC_Go(s, l, "of_upd")
  /\ UNCHANGED <<MajorGC_d, MajorGC_h>> /\ UNCHANGED core_vars

\* :776-787 decrement num_domains_to_final_update_* once per cycle
MajorGC_of_upd(s, l) ==
  LET dd == MajorGC_d[s] IN
  /\ l = 0 /\ MajorGC_F(s, l).pc = "of_upd"
  /\ MajorGC_g' = [MajorGC_g EXCEPT !.toFinalFirst = @ - (IF dd.finUpdFirst THEN 0 ELSE 1),
                                    !.toFinalLast = @ - (IF dd.finUpdLast THEN 0 ELSE 1)]
  /\ MajorGC_d' = [MajorGC_d EXCEPT ![s].finUpdFirst = TRUE, ![s].finUpdLast = TRUE]
  /\ CoreStep_t_orphan_final(dlock[s])
  /\ MajorGC_SetF(s, l, MajorGC_NoFrame)
  /\ UNCHANGED MajorGC_h /\ MajorGC_UCgh

\* domain.c:2318-2319 marking_and_sweeping_done (domain.c:2264-2268)
MajorGC_t_check_done(t) ==
  /\ CoreStep_t_check_done(t, MajorGC_d[S(t)].markDone /\ MajorGC_d[S(t)].sweepDone)
  /\ UNCHANGED MajorGC_vars

(***************************************************************************)
(* Next                                                                    *)
(***************************************************************************)
\* every step of a frame at (s, l)
MajorGC_FrameStep(s, l) ==
  \/ MajorGC_sl_adopt(s, l) \/ MajorGC_sl_sweep(s, l) \/ MajorGC_sl_idle(s, l)
  \/ MajorGC_sl_mark(s, l) \/ MajorGC_mk_scan(s, l) \/ MajorGC_mk_round(s, l)
  \/ MajorGC_mk_cas(s, l) \/ MajorGC_sl_fin1(s, l) \/ MajorGC_sl_fin2(s, l)
  \/ MajorGC_sl_em(s, l) \/ MajorGC_sl_em_after(s, l) \/ MajorGC_sl_es(s, l)
  \/ MajorGC_sl_es_after(s, l) \/ MajorGC_sl_complete(s, l)
  \/ MajorGC_sl_complete_after(s, l) \/ MajorGC_sl_last(s, l) \/ MajorGC_sl_cyc(s, l)
  \/ MajorGC_ec_start(s, l) \/ MajorGC_ec_read(s, l) \/ MajorGC_ec_store(s, l)
  \/ MajorGC_ec_test(s, l) \/ MajorGC_ec_data(s, l)
  \/ MajorGC_cp_arrive(s, l) \/ MajorGC_cp_wait(s, l) \/ MajorGC_cp_prep(s, l)
  \/ MajorGC_tc_arrive(s, l) \/ MajorGC_tc_wait(s, l) \/ MajorGC_tc_check(s, l)
  \/ MajorGC_tc_minor(s, l) \/ MajorGC_tc_minor_wait(s, l) \/ MajorGC_tc_flip(s, l)
  \/ MajorGC_tc_flip_wait(s, l) \/ MajorGC_tc_reset(s, l) \/ MajorGC_tc_end(s, l)
  \/ MajorGC_tc_end_wait(s, l)
  \/ MajorGC_fmc_start(s, l) \/ MajorGC_fmc_minor(s, l) \/ MajorGC_fmc_minor_wait(s, l)
  \/ MajorGC_fmc_roots(s, l) \/ MajorGC_fmc_roots_wait(s, l)
  \/ MajorGC_fmc_roots_post(s, l) \/ MajorGC_fmc_loop(s, l)
  \/ MajorGC_gms(s, l) \/ MajorGC_cb_done(s, l)
  \/ MajorGC_p_start(s, l) \/ MajorGC_p_slice(s, l) \/ MajorGC_p_after_slice(s, l) \/ MajorGC_p_global(s, l)
  \/ MajorGC_p_global_ret(s, l) \/ MajorGC_p_done(s, l)
  \/ MajorGC_fc_loop(s, l) \/ MajorGC_fm_iter(s, l) \/ MajorGC_fm_acts_done(s, l)
  \/ MajorGC_fm_next(s, l)
  \/ MajorGC_ms_done(s, l)
  \/ MajorGC_wk_check(s, l) \/ MajorGC_wk_clear(s, l) \/ MajorGC_wk_read(s, l)
  \/ MajorGC_wd_read(s, l) \/ MajorGC_wk_done(s, l)
  \/ MajorGC_tfmc_done(s, l) \/ MajorGC_tm_check(s, l) \/ MajorGC_tm_handle(s, l)
  \/ MajorGC_oe_mark(s, l) \/ MajorGC_oe_emptied(s, l) \/ MajorGC_oe_swept(s, l)
  \/ MajorGC_oe_push(s, l)
  \/ MajorGC_of_phase(s, l) \/ MajorGC_of_push(s, l) \/ MajorGC_of_decr(s, l)
  \/ MajorGC_of_upd(s, l)

MajorGC_SlotStep(s) ==
  \/ \E l \in MajorGC_Lvls : MajorGC_Runs(s, l) /\ MajorGC_FrameStep(s, l)
  \/ MajorGC_cb_init(s)
  \/ MajorGC_h_poll_start(s)

\* lifecycle labels and GC entry points of thread t (normal steps)
MajorGC_ThreadStep(t) ==
  \/ MajorGC_caml_init_major_gc(t)
  \/ MajorGC_caml_teardown_major_gc(t)
  \/ MajorGC_caml_finish_sweeping(t) \/ MajorGC_caml_finish_sweeping_Interrupt(t)
  \/ MajorGC_t_finish_major_cycle_Begin(t)
  \/ MajorGC_t_finish_marking_Begin(t)
  \/ MajorGC_t_orphan_ephe_Begin(t)
  \/ MajorGC_t_orphan_final_Begin(t)
  \/ MajorGC_t_check_done(t)

\* mutator activities of thread t (workload, not needed for progress)
MajorGC_MutatorStep(t) ==
  \/ MajorGC_caml_poll_gc_work(t)
  \/ MajorGC_caml_gc_full_major(t)
  \/ MajorGC_caml_gc_compact(t)
  \/ MajorGC_caml_gc_major_slice(t)
  \/ \E op \in MajorGC_WeakOps : MajorGC_weak_start(t, op)
  \/ MajorGC_caml_lazy_force(t)
  \/ \E b \in MajorGC_Blk : MajorGC_caml_modify_drop(t, b)
  \/ MajorGC_caml_final_register(t)
  \/ MajorGC_caml_adjust_gc_speed(t)

MajorGC_MinorStep(s) ==
  \/ MajorGC_minor_leader_setup(s)
  \/ MajorGC_caml_mark_roots_stw_minor(s)
  \/ MajorGC_custom_finalize_minor(s)

MajorGC_Next ==
  \/ \E s \in Slot : MajorGC_SlotStep(s) \/ MajorGC_MinorStep(s) \/ MajorGC_opp_slice(s)
  \/ \E t \in Thr : MajorGC_ThreadStep(t) \/ MajorGC_MutatorStep(t)

\* Fault actions (§3.3 malloc failure)
MajorGC_FaultInitMajor(t) ==
  \/ MajorGC_caml_init_major_gc_FailEarly(t)
  \/ MajorGC_caml_init_major_gc_FailLate(t)

MajorGC_Fault == \E t \in Thr : MajorGC_FaultInitMajor(t)

(***************************************************************************)
(* Fairness (for MajorCycleProgress): every slot's GC code, once started,  *)
(* keeps running (it is C code under the domain lock or in an STW          *)
(* section); each thread keeps polling (domain.c:2160-2170: OCaml code     *)
(* polls at allocations and loop back-edges); the lifecycle labels are     *)
(* taken. The minor-section root marking is intermittently enabled: SF.    *)
(***************************************************************************)
\* the idle phase ends: work_counter only grows, every slice commits its
\* budget's idle work (major_gc.c idle loop, commit_major_slice_work), so
\* after finitely many slices it passes work_counter_min_before_mark
\* (MI-majorgc-2's nondeterministic idleFin must not stay FALSE forever)
MajorGC_sl_idle_Fin(s) ==
  \E l \in MajorGC_Lvls : MajorGC_Runs(s, l) /\ MajorGC_sl_idle_c(s, l, TRUE)
\* the domain's sweep ends: each slice sweeps some of its finite pool list
\* (budget > 0 at the start of the sweep loop), so the partial branch of
\* sl_sweep cannot be taken forever
MajorGC_sl_sweep_Fin(s) ==
  \E l \in MajorGC_Lvls : MajorGC_Runs(s, l) /\ MajorGC_sl_sweep(s, l) /\ MajorGC_d'[s].sweepDone
MajorGC_Fairness ==
  /\ \A s \in Slot : WF_MajorGC_FairVars(MajorGC_SlotStep(s))
  /\ \A s \in Slot : SF_MajorGC_FairVars(MajorGC_sl_sweep_Fin(s))
  /\ \A s \in Slot : SF_MajorGC_FairVars(MajorGC_sl_idle_Fin(s))
  /\ \A s \in Slot : SF_MajorGC_FairVars(MajorGC_minor_leader_setup(s))
  /\ \A s \in Slot : SF_MajorGC_FairVars(MajorGC_caml_mark_roots_stw_minor(s))
  /\ \A t \in Thr : WF_MajorGC_FairVars(MajorGC_ThreadStep(t))
  /\ \A t \in Thr : SF_MajorGC_FairVars(MajorGC_caml_poll_gc_work_Req(t))

(***************************************************************************)
(* Invariants and properties                                               *)
(***************************************************************************)
MajorGC_FrameLabels ==
  {"none", "p_start", "p_slice", "p_after_slice", "p_global", "p_global_ret", "p_done",
   "sl_adopt", "sl_sweep", "sl_idle", "sl_mark", "sl_fin1", "sl_fin2", "sl_em",
   "sl_em_after", "sl_es", "sl_es_after", "sl_complete", "sl_complete_after",
   "sl_last", "sl_cyc", "mk_scan", "mk_round", "mk_cas",
   "ec_start", "ec_read", "ec_store", "ec_test", "ec_data",
   "cp_arrive", "cp_wait", "cp_prep",
   "tc_arrive", "tc_wait", "tc_check", "tc_minor", "tc_minor_wait", "tc_flip",
   "tc_flip_wait", "tc_reset", "tc_end", "tc_end_wait",
   "fmc_start", "fmc_minor", "fmc_minor_wait", "fmc_roots", "fmc_roots_wait",
   "fmc_roots_post", "fmc_loop", "gms", "cb_done",
   "fc_loop", "fm_iter", "fm_acts", "fm_next", "ms_done",
   "wk_check", "wk_clear", "wk_read", "wd_read", "wk_done",
   "tfmc_done", "tm_check", "tm_handle",
   "oe_mark", "oe_emptied", "oe_swept", "oe_push",
   "of_phase", "of_push", "of_decr", "of_upd",
   "sl_em_after", "oe_emptied", "tc_check"}
MajorGC_Cnt == 0..MajorGC_CntMax

MajorGC_TypeOK ==
  /\ MajorGC_g.phase \in MajorGC_Phases
  /\ MajorGC_g.cycles \in 0..MajorGC_CycBound
  /\ MajorGC_g.markReq \in BOOLEAN /\ MajorGC_g.markRequested \in BOOLEAN
  /\ MajorGC_g.toSweep \in MajorGC_Cnt /\ MajorGC_g.toMark \in MajorGC_Cnt
  /\ MajorGC_g.toEpheSweep \in MajorGC_Cnt
  /\ MajorGC_g.toFinalFirst \in MajorGC_Cnt /\ MajorGC_g.toFinalLast \in MajorGC_Cnt
  /\ MajorGC_g.orphaning \in MajorGC_Cnt
  /\ MajorGC_g.epheTodoN \in MajorGC_Cnt /\ MajorGC_g.epheDoneN \in MajorGC_Cnt
  /\ MajorGC_g.epheRound \in 0..(MajorGC_CntMax + 4)
  /\ MajorGC_g.orphFinal \in MajorGC_Cnt
  /\ MajorGC_g.canCycle \in BOOLEAN
  /\ MajorGC_g.gbArr \subseteq Slot /\ MajorGC_g.gbSense \in {0, 1}
  /\ MajorGC_g.secFn \in MajorGC_Fns \cup {"none"}
  /\ MajorGC_g.secSaved \in 0..MajorGC_CycBound
  /\ MajorGC_g.secDone \subseteq Slot
  /\ \A s \in Slot :
       LET dd == MajorGC_d[s] IN
       /\ dd.sweepDone \in BOOLEAN /\ dd.markDone \in BOOLEAN
       /\ dd.mstack \subseteq MajorGC_Blk
       /\ dd.finHas \in BOOLEAN /\ dd.finUpdFirst \in BOOLEAN /\ dd.finUpdLast \in BOOLEAN
       /\ dd.reqGlobal \in BOOLEAN /\ dd.reqMajor \in BOOLEAN /\ dd.reqMinor \in BOOLEAN
       /\ dd.epheRnd \in 0..(MajorGC_CntMax + 4)
       /\ dd.hasState \in BOOLEAN
       /\ dd.fnReq \in MajorGC_Fns \cup {"none"}
       /\ dd.fnSaved \in 0..MajorGC_CycBound
  /\ MajorGC_h.col \in [MajorGC_Blk -> MajorGC_Colours]
  /\ MajorGC_h.lazyFwd \in BOOLEAN
  /\ MajorGC_h.key \in [{0, 1} -> MajorGC_Vals]
  /\ MajorGC_h.data \in MajorGC_Vals
  /\ MajorGC_h.held \subseteq MajorGC_Blk
  /\ MajorGC_h.eOwn \in Slot \cup {NoSlot}
  /\ MajorGC_h.eList \in {"todo", "live", "pop", "none"}
  /\ \A s \in Slot, l \in MajorGC_Lvls : MajorGC_fr[s][l].pc \in MajorGC_FrameLabels
  /\ MajorGC_gh.orphCycle \in [Slot -> -1..MajorGC_CycBound]
  /\ MajorGC_gh.ruleBroken \in BOOLEAN
  /\ MajorGC_gh.deadRead \subseteq {"get", "check", "blit", "get_data", "check_data", "blit_data"}

\* Structural: the published callback matches the section's Core kind, and
\* only the MajorGC kinds carry one
MajorGC_SectionFnConsistent ==
  MajorGC_g.secFn # "none" =>
    /\ stwKind = MajorGC_FnKind(MajorGC_g.secFn)
    /\ MajorGC_g.secDone \subseteq stwParticipants

\* Structural: a frame above level 0 exists only while the slot is that deep
MajorGC_FramesNested ==
  \A s \in Slot, l \in MajorGC_Lvls :
    l > 0 /\ MajorGC_fr[s][l].pc # "none" => Len(sstack[s]) >= l

\* Structural: E is popped off a todo list only while its owner sweeps it
MajorGC_EpheListSane ==
  MajorGC_h.eList = "pop" =>
    \E s \in Slot, l \in MajorGC_Lvls :
      MajorGC_h.eOwn = s /\ MajorGC_fr[s][l].pc \in {"ec_start", "ec_read", "ec_store",
                                                     "ec_test", "ec_data", "sl_es_after",
                                                     "oe_swept"}

(* ---- Scenario 2: PhaseRule (brief §5), ledger D-4, D-5, MC-2 ---------- *)
\* frame is (inside) stw_finish_major_cycle's loop
MajorGC_InFmc(f) ==
  f.pc \in {"fmc_start", "fmc_minor", "fmc_minor_wait", "fmc_roots", "fmc_roots_wait",
            "fmc_roots_post", "fmc_loop"} \/ f.r1 = "fmc_loop"
\* (b) no counter raised for cycle C by domain s (num_domains_orphaning_
\* finalisers, major_gc.c:747) is still raised while s itself runs the
\* completion loop of a later cycle (major_gc.c:2566-2569): that loop needs
\* the counter at 0 (:2126) and the only decrement (:773) is below it.
MajorGC_NoStaleOrphaning ==
  \A s \in Slot, l \in MajorGC_Lvls :
    MajorGC_gh.orphCycle[s] >= 0 /\ MajorGC_InFmc(MajorGC_fr[s][l])
      => MajorGC_fr[s][l].sv <= MajorGC_gh.orphCycle[s]
\* (a) a phase is left only when every counter it depends on is 0
MajorGC_PhaseLeftAtZero == ~MajorGC_gh.ruleBroken
MajorGC_PhaseRule == MajorGC_PhaseLeftAtZero /\ MajorGC_NoStaleOrphaning

\* MC-2 sibling paths: every completion counter equals the number of domains
\* (with major-GC state) that still owe it a decrement. A failed
\* domain_create after caml_init_major_gc raised them breaks it.
MajorGC_PendingReset(s) ==
  \E l \in MajorGC_Lvls :
    \/ MajorGC_fr[s][l].pc = "tc_reset"
    \/ MajorGC_fr[s][l].pc = "tc_flip_wait" /\ MajorGC_fr[s][l].ws # MajorGC_g.gbSense
MajorGC_InMarkDec(s) == \E l \in MajorGC_Lvls : MajorGC_fr[s][l].pc \in {"mk_round", "mk_cas"}
MajorGC_Owners(P(_)) == Cardinality({s \in Slot : MajorGC_d[s].hasState /\ P(s)})
MajorGC_CountersExact ==
  LET OM(s) == ~MajorGC_d[s].markDone \/ MajorGC_InMarkDec(s) \/ MajorGC_PendingReset(s)
      OS(s) == ~MajorGC_d[s].sweepDone \/ MajorGC_PendingReset(s)
      OF(s) == ~MajorGC_d[s].finUpdFirst \/ MajorGC_PendingReset(s)
      OL(s) == ~MajorGC_d[s].finUpdLast \/ MajorGC_PendingReset(s)
  IN /\ MajorGC_g.toMark = MajorGC_Owners(OM)
     /\ MajorGC_g.toSweep = MajorGC_Owners(OS)
     /\ MajorGC_g.toFinalFirst = MajorGC_Owners(OF)
     /\ MajorGC_g.toFinalLast = MajorGC_Owners(OL)
     /\ MajorGC_g.orphaning = Cardinality({s \in Slot : MajorGC_gh.orphCycle[s] >= 0})

(* ---- Scenario 5: EpheKeyLiveOrNone (brief §5), ledger D-10, MC-5 ------ *)
\* a key returned by Weak.get / copied by Weak.blit is marked or none
MajorGC_EpheKeyLiveOrNone == MajorGC_gh.deadRead \cap {"get", "blit"} = {}
\* MC-5: the sibling primitives
MajorGC_EpheCheckLiveOrNone == "check" \notin MajorGC_gh.deadRead
MajorGC_EpheDataLiveOrNone == MajorGC_gh.deadRead \cap {"get_data", "check_data", "blit_data"} = {}

(* ---- Scenario 2: MajorCycleProgress (brief §5), liveness --------------- *)
MajorGC_MajorCycleProgress ==
  \A c \in 0..(MajorGC_MaxCycles - 1) :
    (MajorGC_g.cycles = c) ~> (MajorGC_g.cycles > c)
=============================================================================
