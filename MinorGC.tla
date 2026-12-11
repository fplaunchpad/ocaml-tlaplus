------------------------------- MODULE MinorGC -------------------------------
(***************************************************************************)
(* Minor GC of the OCaml 5 runtime (ocaml-specular @ bbe7532598):          *)
(*  - parallel promotion: oldify_one / try_promote header protocol         *)
(*    (runtime/minor_gc.c:174-346), run by every participant of a "minor"  *)
(*    STW callback (caml_stw_empty_minor_heap_no_major_slice :911-974 and   *)
(*    caml_empty_minor_heap_promote :537-788, including the end barrier    *)
(*    :751-786, :848-874);                                                  *)
(*  - the global root lists (runtime/globroots.c) and their young-root     *)
(*    scan (caml_scan_global_young_roots :268-285), roots_mutex,           *)
(*    ROOT_DELETED marks, the skiplist semantics (runtime/skiplist.c);     *)
(*  - the generational roots of caml_domain_spawn / domain_thread_func     *)
(*    (init_domain_ml_values / free_domain_ml_values, domain.c:1140-1154)  *)
(*    and dls_root (domain.c:948-949, :1019, :2394, :2505).                 *)
(*  - custom finalisers run by a promotion allocation (minor_gc.c:233-236 *)
(*    -> caml_shared_try_alloc -> pool sweep, shared_heap.c:619-621) or by *)
(*    the opportunistic major slice in minor_gc_leave_barrier (:857).      *)
(*                                                                         *)
(* Scenario 4 (ledger D-7, D-8, D-9) and Scenario 1 (ledger D-1).          *)
(*                                                                         *)
(* Heap abstraction (fixed small heap):                                    *)
(*  - two named young blocks of MainSlot's minor heap: "V", a one-word     *)
(*    Forward_tag block (a forced lazy) whose field 0 is "F"; "F", a       *)
(*    one-word block whose tag is the constant MinorGC_FTag. Their major   *)
(*    copies are "CV" and "CF" (a copy keeps the original's tag).          *)
(*  - "young": an anonymous young block of one root cell. Its promotion   *)
(*    is modelled as allocation + store through p (the header CAS is      *)
(*    folded in); another domain may also reach it from roots the model   *)
(*    does not track (its local roots: a joiner's or sync_result's        *)
(*    term_sync, minor_gc.c:692-694) and promote it first: then the       *)
(*    header read finds Promoted_hd (oldify_one_ReadHeader, anonymous     *)
(*    case) or the CAS is lost, and *p gets the winner's copy "old".      *)
(*  - "old": some major block; "imm": an immediate (Val_unit, Val_long);  *)
(*    "data": a non-pointer word (the raw float of a Double block).        *)
(*  - destinations (things oldify_one writes through p): root cells,       *)
(*    MainSlot's local root "loc" (a stack slot, caml_do_local_roots      *)
(*    :692-694), one remembered-set slot "rs" of MainSlot's major_ref      *)
(*    table (:624-645), and field 0 of V's major copy "cv0" (:339).        *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    MinorGC_FTag,      \* young tag of block F: "Double","Lazy","Forcing","Forward","Other"
    MinorGC_UseBlocks, \* BOOLEAN: loc -> V and rs -> F exist (D-7 heap); else both immediate
    MinorGC_WKind,     \* root removed by the custom finaliser of W: "none","gen","plain"
    MinorGC_WOwner,    \* slot whose shared heap holds W's unswept pool
    MinorGC_XRoot,     \* BOOLEAN: a second C generational root "x" holding a young value
    MinorGC_MlFields,  \* subset of {"callback","term_sync"} modelled for ml_values
    MinorGC_ModelDls   \* BOOLEAN: model each slot's dls_root cell and DLS.set

ASSUME MinorGC_FTag \in {"Double", "Lazy", "Forcing", "Forward", "Other"}
ASSUME MinorGC_UseBlocks \in BOOLEAN
ASSUME MinorGC_WKind \in {"none", "gen", "plain"}
ASSUME MinorGC_WOwner \in Slot
ASSUME MinorGC_XRoot \in BOOLEAN
ASSUME MinorGC_MlFields \subseteq {"callback", "term_sync"}
ASSUME MinorGC_ModelDls \in BOOLEAN

(***************************************************************************)
(* Values, blocks, tags                                                    *)
(***************************************************************************)
MinorGC_Blk == {"V", "F"}
MinorGC_Val == {"imm", "data", "old", "young", "V", "F", "CV", "CF"}
MinorGC_IsYoung(v) == v \in {"young", "V", "F"}                 \* Is_young
MinorGC_IsBlock(v) == v \notin {"imm", "data"}                  \* Is_block
MinorGC_Copy(b) == IF b = "V" THEN "CV" ELSE "CF"
\* Tag of a block (the young header's tag; a major copy keeps it,
\* minor_gc.c:230 Hd_with_color(hd, ..), shared_heap.c caml_shared_try_alloc)
MinorGC_TagOf(v) ==
  CASE v \in {"V", "CV"} -> "Forward"
    [] v \in {"F", "CF"} -> MinorGC_FTag
    [] OTHER -> "Other"
\* minor_gc.c:334-335 tags that forbid short-circuiting a Forward block
MinorGC_BadTags == {"Forward", "Lazy", "Forcing", "Double"}
\* classify_gc_root, globroots.c:107-112
MinorGC_Classify(v) ==
  IF ~MinorGC_IsBlock(v) THEN "UNTRACKED"
  ELSE IF MinorGC_IsYoung(v) THEN "YOUNG" ELSE "OLD"

(***************************************************************************)
(* Root cells (addresses registered in the skiplists) and destinations.    *)
(* All are triples so that TLC compares them uniformly.                    *)
(***************************************************************************)
MinorGC_CW == <<"c", NoThr, "w">>     \* &s->v removed by W's finaliser (D-8/D-9)
MinorGC_CX == <<"c", NoThr, "x">>     \* another C generational root
MinorGC_Par(p, f) == <<"p", p, f>>    \* ml_values of parent p's current spawn
MinorGC_Chi(c, f) == <<"k", c, f>>    \* ml_values owned by child thread c
MinorGC_Dls(s) == <<"s", s, "dls">>   \* &domain_state->dls_root of slot s
MinorGC_Loc == <<"d", NoThr, "loc">>
MinorGC_Rs == <<"d", NoThr, "rs">>
MinorGC_CV0 == <<"d", NoThr, "cv0">>

MinorGC_AllFields == {"callback", "term_sync"}
MinorGC_Cells ==
  {MinorGC_CW, MinorGC_CX}
  \cup {MinorGC_Par(p, f) : p \in Thr, f \in MinorGC_AllFields}
  \cup {MinorGC_Chi(c, f) : c \in Thr, f \in MinorGC_AllFields}
  \cup {MinorGC_Dls(s) : s \in Slot}
MinorGC_Dst == MinorGC_Cells \cup {MinorGC_Loc, MinorGC_Rs, MinorGC_CV0}

\* free_domain_ml_values removes callback then term_sync (domain.c:1151-1152)
MinorGC_FieldSeq ==
  IF "callback" \in MinorGC_MlFields
    THEN IF "term_sync" \in MinorGC_MlFields THEN <<"callback", "term_sync">>
                                             ELSE <<"callback">>
    ELSE IF "term_sync" \in MinorGC_MlFields THEN <<"term_sync">> ELSE <<>>
MinorGC_SeqMap(sq, F(_)) == [i \in 1..Len(sq) |-> F(sq[i])]
MinorGC_Range(sq) == {sq[i] : i \in 1..Len(sq)}

MinorGC_Marks == {"absent", "present", "deleted"}   \* ROOT_PRESENT / ROOT_DELETED

\* ---- Trace decoding (events_minorgc.py). A cell or destination is the
\* JSON object {k, o, f}: k "c" (C test root, o = -1, f "w"/"x"), "p"
\* (ml_values held by parent thread o), "k" (ml_values held by child thread
\* o), "s" (dls_root of slot o, f "dls"), "d" (o = -1, f "loc"/"rs"/"cv0");
\* o is a trace id decoded by Core's DecSlot (k = "s") or DecThr (others);
\* o = -1 is NoSlot / NoThr. ----
MinorGC_DecCell(j) ==
  <<j.k, IF j.k = "s" THEN DecSlot(j.o) ELSE DecThr(j.o), j.f>>
MinorGC_DecFrame(j) ==
  [pc |-> j.pc, v |-> j.v, p |-> MinorGC_DecCell(j.p), f |-> j.f, k |-> j.k]
MinorGC_DecRm(j) ==
  [pc |-> j.pc, todo |-> [i \in DOMAIN j.todo |-> MinorGC_DecCell(j.todo[i])],
   cls |-> j.cls, free |-> {MinorGC_DecCell(j.free[i]) : i \in DOMAIN j.free},
   lbl |-> j.lbl]
MinorGC_NoList == [pl |-> "absent", y |-> "absent", o |-> "absent"]

VARIABLES
    MinorGC_hdr,     \* header of V, F: "young","in_progress","promoted" (minor_gc.c:175, minor_gc.h:79)
    MinorGC_fld0,    \* Field(b, 0) of V, F (forwarding pointer once promoted, :261)
    MinorGC_copies,  \* ghost: successful promotions of V, F (CAS won or domain_alone store)
    MinorGC_mem,     \* contents of every destination
    MinorGC_cell,    \* root cell memory: "unalloc","live","freed"
    MinorGC_reg,     \* ghost: the cell is registered (register done, remove not finished)
    MinorGC_lst,     \* membership of a cell in caml_global_roots (pl), _young (y), _old (o)
    MinorGC_rmx,     \* roots_mutex holder across steps: the scanning slot, or NoSlot
    MinorGC_cpc,     \* per slot: position in the minor callback
    MinorGC_vis,     \* per slot: cells already visited by the current list iteration
    MinorGC_of,      \* per slot: oldify_one / try_promote frame
    MinorGC_fin,     \* per slot: W's custom finaliser running on this slot's thread
    MinorGC_alone,   \* per slot: st.domain_alone (minor_gc.c:555)
    MinorGC_W,       \* custom block W: "none","garbage" (unswept), "finalised"
    MinorGC_arr,     \* minor_gc_end_barrier arrivals (minor_gc.c:753)
    MinorGC_left,    \* slots that left the end barrier (for the lazy reset)
    MinorGC_rm,      \* per thread: caml_remove_generational_global_root sequence
    MinorGC_uaf,     \* ghost: a root cell was written after it was freed
    MinorGC_badShort,\* ghost: a Forward block was short-circuited to a forbidden tag
    MinorGC_gcDone   \* ghost: some minor callback has completed

MinorGC_vars == <<MinorGC_hdr, MinorGC_fld0, MinorGC_copies, MinorGC_mem, MinorGC_cell,
                  MinorGC_reg, MinorGC_lst, MinorGC_rmx, MinorGC_cpc, MinorGC_vis,
                  MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr,
                  MinorGC_left, MinorGC_rm, MinorGC_uaf, MinorGC_badShort, MinorGC_gcDone>>
MinorGC_FairVars == <<core_vars, MinorGC_vars>>

MinorGC_Idle == [pc |-> "none", v |-> "imm", p |-> MinorGC_Loc, f |-> "imm", k |-> "plain"]
MinorGC_FinIdle == [pc |-> "none", cls |-> "none"]
MinorGC_RmIdle == [pc |-> "idle", todo |-> <<>>, cls |-> "none", free |-> {}, lbl |-> "none"]

MinorGC_CpcLabels == {"idle", "g_lock", "g_plain", "g_young", "remset", "local",
                      "arrive", "leave"}
MinorGC_OfLabels == {"none", "hdr", "f0", "ftag1", "ftag2", "alloc", "alone", "cas",
                     "fwd", "hdrp", "writep", "lost"}
MinorGC_FinLabels == {"none", "cls", "delold", "delyoung", "delplain", "free"}

MinorGC_TypeOK ==
  /\ MinorGC_hdr \in [MinorGC_Blk -> {"young", "in_progress", "promoted"}]
  /\ MinorGC_fld0 \in [MinorGC_Blk -> MinorGC_Val]
  /\ MinorGC_copies \in [MinorGC_Blk -> 0..2]
  /\ MinorGC_mem \in [MinorGC_Dst -> MinorGC_Val]
  /\ MinorGC_cell \in [MinorGC_Cells -> {"unalloc", "live", "freed"}]
  /\ MinorGC_reg \in [MinorGC_Cells -> BOOLEAN]
  /\ MinorGC_lst \in [MinorGC_Cells -> [pl : MinorGC_Marks, y : MinorGC_Marks, o : MinorGC_Marks]]
  /\ MinorGC_rmx \in Slot \cup {NoSlot}
  /\ MinorGC_cpc \in [Slot -> MinorGC_CpcLabels]
  /\ MinorGC_vis \in [Slot -> SUBSET MinorGC_Cells]
  /\ MinorGC_of \in [Slot -> [pc : MinorGC_OfLabels, v : MinorGC_Val, p : MinorGC_Dst,
                              f : MinorGC_Val, k : {"plain", "fwd"}]]
  /\ MinorGC_fin \in [Slot -> [pc : MinorGC_FinLabels,
                               cls : {"none", "YOUNG", "OLD", "UNTRACKED"}]]
  /\ MinorGC_alone \in [Slot -> BOOLEAN]
  /\ MinorGC_W \in {"none", "garbage", "finalised"}
  /\ MinorGC_arr \subseteq Slot
  /\ MinorGC_left \subseteq Slot
  /\ \A t \in Thr :
       /\ MinorGC_rm[t].pc \in {"idle", "cls", "delold", "delyoung", "fin"}
       /\ MinorGC_rm[t].todo \in Seq(MinorGC_Cells)
       /\ MinorGC_rm[t].cls \in {"none", "YOUNG", "OLD", "UNTRACKED"}
       /\ MinorGC_rm[t].free \subseteq MinorGC_Cells
       /\ MinorGC_rm[t].lbl \in {"none", "ml", "dls"}
  /\ MinorGC_uaf \in BOOLEAN
  /\ MinorGC_badShort \in BOOLEAN
  /\ MinorGC_gcDone \in BOOLEAN

(***************************************************************************)
(* Initial state                                                           *)
(***************************************************************************)
\* W's root &s->v holds a young value stored after W died (ledger D-8/D-9
\* trigger); x holds a young value; MainSlot's dls_root was registered as
\* Val_unit by domain_create (domain.c:948-949), so it is in no list.
MinorGC_InitCell(c) ==
  IF c = MinorGC_CW /\ MinorGC_WKind # "none" THEN "live"
  ELSE IF c = MinorGC_CX /\ MinorGC_XRoot THEN "live"
  ELSE IF MinorGC_ModelDls /\ c \in {MinorGC_Dls(s) : s \in Slot} THEN "live"
  ELSE "unalloc"
MinorGC_InitList(c) ==
  IF c = MinorGC_CW /\ MinorGC_WKind = "gen" THEN [MinorGC_NoList EXCEPT !.y = "present"]
  ELSE IF c = MinorGC_CW /\ MinorGC_WKind = "plain" THEN [MinorGC_NoList EXCEPT !.pl = "present"]
  ELSE IF c = MinorGC_CX /\ MinorGC_XRoot THEN [MinorGC_NoList EXCEPT !.y = "present"]
  ELSE MinorGC_NoList

MinorGC_Init ==
  /\ MinorGC_hdr = [b \in MinorGC_Blk |-> "young"]
  /\ MinorGC_fld0 = [b \in MinorGC_Blk |-> IF b = "V" THEN "F" ELSE "data"]
  /\ MinorGC_copies = [b \in MinorGC_Blk |-> 0]
  /\ MinorGC_mem = [d \in MinorGC_Dst |->
                      CASE d = MinorGC_Loc -> IF MinorGC_UseBlocks THEN "V" ELSE "imm"
                        [] d = MinorGC_Rs -> IF MinorGC_UseBlocks THEN "F" ELSE "imm"
                        [] d \in {MinorGC_CW, MinorGC_CX} /\ MinorGC_InitCell(d) = "live" -> "young"
                        [] OTHER -> "imm"]
  /\ MinorGC_cell = [c \in MinorGC_Cells |-> MinorGC_InitCell(c)]
  /\ MinorGC_reg = [c \in MinorGC_Cells |->
                      \/ c \in {MinorGC_CW, MinorGC_CX} /\ MinorGC_InitCell(c) = "live"
                      \/ MinorGC_ModelDls /\ c = MinorGC_Dls(MainSlot)]
  /\ MinorGC_lst = [c \in MinorGC_Cells |-> MinorGC_InitList(c)]
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_cpc = [s \in Slot |-> "idle"]
  /\ MinorGC_vis = [s \in Slot |-> {}]
  /\ MinorGC_of = [s \in Slot |-> MinorGC_Idle]
  /\ MinorGC_fin = [s \in Slot |-> MinorGC_FinIdle]
  /\ MinorGC_alone = [s \in Slot |-> FALSE]
  /\ MinorGC_W = IF MinorGC_WKind # "none" THEN "garbage" ELSE "none"
  /\ MinorGC_arr = {}
  /\ MinorGC_left = {}
  /\ MinorGC_rm = [t \in Thr |-> MinorGC_RmIdle]
  /\ MinorGC_uaf = FALSE
  /\ MinorGC_badShort = FALSE
  /\ MinorGC_gcDone = FALSE

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
MinorGC_UC_heap == UNCHANGED <<MinorGC_hdr, MinorGC_fld0, MinorGC_copies>>
MinorGC_UC_roots == UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_lst, MinorGC_rmx>>
MinorGC_UC_cb == UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_of, MinorGC_fin,
                             MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
MinorGC_UC_ghost == UNCHANGED <<MinorGC_uaf, MinorGC_badShort, MinorGC_gcDone>>

\* Apply a set of stores <<dst, value>> through pointers (distinct dsts).
\* Every store through p in oldify_one/try_promote goes here
\* (minor_gc.c:276, :282, :295, :308): a store into a freed root cell is
\* a write after free.
MinorGC_Store(W) ==
  /\ MinorGC_mem' = [d \in MinorGC_Dst |->
                       IF \E x \in W : x[1] = d THEN (CHOOSE x \in W : x[1] = d)[2]
                       ELSE MinorGC_mem[d]]
  /\ MinorGC_uaf' = (MinorGC_uaf \/ \E x \in W : x[1] \in MinorGC_Cells
                                               /\ MinorGC_cell[x[1]] = "freed")

\* oldify_one entry, minor_gc.c:290-297: a non-young value is stored back
\* through p (:295) and the call returns; a young block starts with the
\* header read (:305); an anonymous young block's frame starts at "alloc",
\* which stands for its header read (:305) followed by try_promote's
\* allocation (see oldify_one_ReadHeader for the promoted case).
MinorGC_Entry(v, p) ==
  IF ~MinorGC_IsYoung(v)
    THEN [fr |-> MinorGC_Idle, w |-> {<<p, v>>}]
    ELSE [fr |-> [pc |-> IF v = "young" THEN "alloc" ELSE "hdr",
                  v |-> v, p |-> p, f |-> "imm", k |-> "plain"],
          w |-> {}]

\* participating[0] (minor_gc.c:567): stw_domains.domains[0]. Domain 0
\* stays at index 0 while it is active (activate_parked_domain appends at
\* active_domains, stop_active_domain swaps the leaver with the last
\* active one, domain.c:313-360); exact for two slots unless MainSlot's
\* own domain terminated and the slot was reused (then index 1).
MinorGC_First ==
  IF MainSlot \in stwParticipants THEN MainSlot
  ELSE CHOOSE x \in stwParticipants : TRUE
\* Who processes MainSlot's major_ref table (minor_gc.c:575-645): alone,
\* its owner (:640-645); with two participants each takes the remainder
\* of the other one's table (refs_per_domain = 1/2 = 0, :602-616).
MinorGC_RsProcessor ==
  IF MainSlot \notin stwParticipants THEN NoSlot
  ELSE IF Cardinality(stwParticipants) = 1 THEN MainSlot
  ELSE CHOOSE x \in stwParticipants : x # MainSlot

\* The slot is running the minor STW callback and still owes MinorGC work
MinorGC_InCb(s) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ "MinorGC" \in cbTodo[s] /\ stwKind = "minor"

\* iterating_roots > 0 on this slot's thread (globroots.c:255, :271, :283)
MinorGC_Iterating(s) == MinorGC_cpc[s] \in {"g_plain", "g_young"}

\* Thread is free of nested work (no oldify frame, no finaliser)
MinorGC_Quiet(s) == MinorGC_of[s].pc = "none" /\ MinorGC_fin[s].pc = "none"

(***************************************************************************)
(* The minor STW callback, caml_stw_empty_minor_heap_no_major_slice         *)
(* (minor_gc.c:912-974) -> caml_empty_minor_heap_promote (:537-788)          *)
(***************************************************************************)
\* minor_gc.c:554-559 oldify_state set-up: st.domain_alone = caml_domain_alone()
\* (caml_num_domains_running == 1); :567 participating[0] scans global roots
MinorGC_caml_empty_minor_heap_promote_Start(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "idle"
  /\ MinorGC_alone' = [MinorGC_alone EXCEPT ![s] = (numRunning = 1)]
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = IF s = MinorGC_First THEN "g_lock" ELSE "remset"]
  /\ UNCHANGED <<MinorGC_vis, MinorGC_of, MinorGC_fin, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots /\ MinorGC_UC_ghost
  /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* globroots.c:270-271 caml_plat_lock_blocking(&roots_mutex); iterating_roots++
MinorGC_caml_scan_global_young_roots_Lock(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "g_lock"
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_rmx' = s
  /\ MinorGC_vis' = [MinorGC_vis EXCEPT ![s] = {}]
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "g_plain"]
  /\ UNCHANGED <<MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_lst>>
  /\ MinorGC_UC_ghost /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* caml_iterate_global_roots (globroots.c:237-250) over caml_global_roots
\* (L = "pl", :273) or caml_global_roots_young (L = "y", :274). One step
\* per element. The skiplist is ordered by address; addresses are
\* arbitrary, so the next element is any unvisited one.
\*  - ROOT_DELETED: caml_skiplist_remove (:243-244)
\*  - otherwise f(fdata, *r, r), i.e. oldify_one(*r, r) (:246-247)
MinorGC_caml_iterate_global_roots_Visit(s, c) ==
  LET L == IF MinorGC_cpc[s] = "g_plain" THEN "pl" ELSE "y" IN
  /\ MinorGC_InCb(s) /\ MinorGC_Iterating(s) /\ MinorGC_Quiet(s)
  /\ MinorGC_lst[c][L] # "absent" /\ c \notin MinorGC_vis[s]
  /\ MinorGC_vis' = [MinorGC_vis EXCEPT ![s] = @ \cup {c}]
  /\ IF MinorGC_lst[c][L] = "deleted"
       THEN /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c][L] = "absent"]
            /\ UNCHANGED <<MinorGC_of, MinorGC_mem, MinorGC_uaf>>
       ELSE LET e == MinorGC_Entry(MinorGC_mem[c], c) IN
            /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = e.fr]
            /\ MinorGC_Store(e.w)
            /\ UNCHANGED MinorGC_lst
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_rmx>>
  /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* End of the plain-list iteration: go to the young list (globroots.c:274)
MinorGC_caml_iterate_global_roots_EndPlain(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "g_plain" /\ MinorGC_Quiet(s)
  /\ \A c \in MinorGC_Cells : MinorGC_lst[c].pl # "absent" => c \in MinorGC_vis[s]
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "g_young"]
  /\ MinorGC_vis' = [MinorGC_vis EXCEPT ![s] = {}]
  /\ UNCHANGED <<MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots /\ MinorGC_UC_ghost
  /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* End of the young-list iteration, then globroots.c:276-284 in one step
\* (all of it under roots_mutex, no access by others in between):
\*  move loop: every young element, ROOT_DELETED or not, is inserted in
\*  caml_global_roots_old with data 0 = ROOT_PRESENT (:277-280; insert
\*  overwrites the data of an existing element, skiplist.c:137-141);
\*  caml_skiplist_empty(young) (:281); iterating_roots--; unlock (:283-284).
MinorGC_caml_scan_global_young_roots_Move(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "g_young" /\ MinorGC_Quiet(s)
  /\ \A c \in MinorGC_Cells : MinorGC_lst[c].y # "absent" => c \in MinorGC_vis[s]
  /\ MinorGC_lst' = [c \in MinorGC_Cells |->
                       IF MinorGC_lst[c].y # "absent"
                         THEN [MinorGC_lst[c] EXCEPT !.o = "present", !.y = "absent"]
                         ELSE MinorGC_lst[c]]
  /\ MinorGC_rmx' = NoSlot
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "remset"]
  /\ MinorGC_vis' = [MinorGC_vis EXCEPT ![s] = {}]
  /\ UNCHANGED <<MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ UNCHANGED <<MinorGC_cell, MinorGC_reg>> /\ MinorGC_UC_ghost
  /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* Remembered set (minor_gc.c:573-646): value_ptr pr = *r; oldify_one(*pr, pr)
MinorGC_caml_empty_minor_heap_promote_RememberedSet(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "remset" /\ MinorGC_Quiet(s)
  /\ IF s = MinorGC_RsProcessor
       THEN LET e == MinorGC_Entry(MinorGC_mem[MinorGC_Rs], MinorGC_Rs) IN
            /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = e.fr]
            /\ MinorGC_Store(e.w)
       ELSE UNCHANGED <<MinorGC_of, MinorGC_mem, MinorGC_uaf>>
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "local"]
  /\ UNCHANGED <<MinorGC_vis, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots
  /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* Not modelled between: caml_final_do_young_roots (:662), memprof roots
\* (:667, Memprof module), oldify_mopup (:672; our blocks are one word).
\* Local roots (minor_gc.c:692-694): MainSlot's stack slot "loc"
MinorGC_caml_empty_minor_heap_promote_LocalRoots(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "local" /\ MinorGC_Quiet(s)
  /\ IF s = MainSlot
       THEN LET e == MinorGC_Entry(MinorGC_mem[MinorGC_Loc], MinorGC_Loc) IN
            /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = e.fr]
            /\ MinorGC_Store(e.w)
       ELSE UNCHANGED <<MinorGC_of, MinorGC_mem, MinorGC_uaf>>
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "arrive"]
  /\ UNCHANGED <<MinorGC_vis, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots
  /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* minor_gc.c:752-757 arrive at minor_gc_end_barrier (participating_count > 1).
\* Alone, there is no barrier and the callback's remaining work
\* (ephe_clean_minor, memprof, custom_finalize_minor, clear: :934-973; not
\* modelled) ends the duty.
MinorGC_caml_empty_minor_heap_promote_Arrive(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "arrive" /\ MinorGC_Quiet(s)
  /\ IF Cardinality(stwParticipants) > 1
       THEN /\ MinorGC_arr' = MinorGC_arr \cup {s}
            /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "leave"]
            /\ UNCHANGED <<MinorGC_gcDone>>
            /\ UNCHANGED core_vars
       ELSE /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "idle"]
            /\ MinorGC_gcDone' = TRUE
            /\ UNCHANGED MinorGC_arr
            /\ Core_CbDutyDone(s, "MinorGC")
  /\ UNCHANGED <<MinorGC_vis, MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots
  /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort, MinorGC_rm>>

\* minor_gc_leave_barrier (minor_gc.c:848-874): leave once the barrier is
\* released (all participants arrived, :753-756). The barrier is reset
\* lazily by the last leaver (stands for caml_plat_barrier_reset in
\* caml_empty_minor_heap_setup, :908, run at the next section's set-up).
MinorGC_minor_gc_leave_barrier_Leave(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "leave" /\ MinorGC_Quiet(s)
  /\ stwParticipants \subseteq MinorGC_arr
  /\ LET lft == MinorGC_left \cup {s} IN
       IF lft = stwParticipants
         THEN MinorGC_arr' = {} /\ MinorGC_left' = {}
         ELSE MinorGC_left' = lft /\ UNCHANGED MinorGC_arr
  /\ MinorGC_cpc' = [MinorGC_cpc EXCEPT ![s] = "idle"]
  /\ MinorGC_gcDone' = TRUE
  /\ Core_CbDutyDone(s, "MinorGC")
  /\ UNCHANGED <<MinorGC_vis, MinorGC_of, MinorGC_fin, MinorGC_alone, MinorGC_W>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots
  /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort, MinorGC_rm>>

\* minor_gc.c:857 caml_do_opportunistic_major_slice while waiting: a sweep
\* of W's pool runs W's custom finaliser (shared_heap.c:619-621). Only the
\* domain whose heap owns the pool sweeps it.
MinorGC_minor_gc_leave_barrier_Slice(s) ==
  /\ MinorGC_InCb(s) /\ MinorGC_cpc[s] = "leave" /\ MinorGC_Quiet(s)
  /\ ~(stwParticipants \subseteq MinorGC_arr)
  /\ MinorGC_W = "garbage" /\ s = MinorGC_WOwner
  /\ MinorGC_W' = "finalised"
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s] =
                       [pc |-> IF MinorGC_WKind = "plain" THEN "delplain" ELSE "cls",
                        cls |-> "none"]]
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_of, MinorGC_alone, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_roots /\ MinorGC_UC_ghost
  /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* oldify_one / try_promote, one step per shared-memory access             *)
(***************************************************************************)
MinorGC_UC_ofonly ==
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_fin, MinorGC_alone, MinorGC_W,
                 MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_roots /\ UNCHANGED <<MinorGC_rm, MinorGC_gcDone>>
  /\ UNCHANGED core_vars

\* minor_gc.c:305 hd = get_header_val(v): acquire load (:188); an
\* In_progress_hd makes spin_on_header wait for Promoted_hd (:178-183, :189-192)
\*  - promoted: *p = Field(v, 0) + infix_offset (:306-309)
\*  - otherwise: tag = Tag_hd(hd) (:311)
\* Anonymous young block (frame at "alloc", v = "young"): another
\* participant promoted it from a root the model does not track (its local
\* roots, minor_gc.c:692-694, scanned concurrently with this slot's global
\* roots: e.g. a joiner holding term_sync, domain.ml join, or sync_result's
\* CAMLparam, domain.c:1365); the header read finds Promoted_hd and
\* *p = Field(v, 0), the winner's major copy "old" (:306-309).
\* (roots_spawn_join, Stage 4 core4 changelog item 1.)
MinorGC_oldify_one_ReadHeader(s) ==
  LET fr == MinorGC_of[s] IN
  /\ MinorGC_fin[s].pc = "none"
  /\ \/ /\ fr.pc = "hdr"
        /\ MinorGC_hdr[fr.v] # "in_progress"
        /\ IF MinorGC_hdr[fr.v] = "promoted"
             THEN /\ MinorGC_Store({<<fr.p, MinorGC_fld0[fr.v]>>})
                  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = MinorGC_Idle]
             ELSE /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "f0"]
                  /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf>>
     \/ /\ fr.pc = "alloc" /\ fr.v = "young"
        /\ Cardinality(stwParticipants) > 1
        /\ MinorGC_Store({<<fr.p, "old">>})
        /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = MinorGC_Idle]
  /\ MinorGC_UC_heap /\ UNCHANGED MinorGC_badShort
  /\ MinorGC_UC_ofonly

\* Decision of minor_gc.c:334-346 on the tag ft of v's forwardee f:
\*  Forward/Lazy/Forcing/Double: copy v as a normal block (try_promote, :337)
\*  otherwise: short-circuit, v = f; goto tail_call (:344-345)
\* Ghost: a short-circuit to a block whose real tag is one of those is the
\* ForwardTargetType violation (stdlib/lazy.ml:28-33).
MinorGC_Decide(s, ft) ==
  LET fr == MinorGC_of[s] IN
  IF ft \in MinorGC_BadTags
    THEN /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "alloc", ![s].k = "fwd"]
         /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
    ELSE LET e == MinorGC_Entry(fr.f, fr.p) IN
         /\ MinorGC_badShort' = (MinorGC_badShort \/ MinorGC_TagOf(fr.f) \in MinorGC_BadTags)
         /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = e.fr]
         /\ MinorGC_Store(e.w)

\* minor_gc.c:321-322 value field0 = Field(v, 0) (a separate load: another
\* domain may have stored the forwarding pointer since the header read).
\* :323 one-word Forward block -> f = field0 (:328); if not Is_block(f),
\* ft = 0 (:329-332). Other blocks -> try_promote (:347-350).
MinorGC_oldify_one_ReadField0(s) ==
  LET fr == MinorGC_of[s]
      f0 == MinorGC_fld0[fr.v] IN
  /\ fr.pc = "f0" /\ MinorGC_fin[s].pc = "none"
  /\ IF MinorGC_TagOf(fr.v) = "Forward"
       THEN IF MinorGC_IsBlock(f0)
              THEN /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "ftag1", ![s].f = f0]
                   /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
              ELSE \* ft = 0: short-circuit to the immediate (:343-345, :293-296)
                   /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = MinorGC_Idle]
                   /\ MinorGC_Store({<<fr.p, f0>>})
                   /\ UNCHANGED MinorGC_badShort
       ELSE /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "alloc", ![s].k = "plain"]
            /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ MinorGC_UC_heap
  /\ MinorGC_UC_ofonly

\* minor_gc.c:331, first load: get_header_val(f) (spins on In_progress_hd).
\*  - f promoted: ft = Tag_val(Field(f, 0)), the major copy's tag: stable
\*    loads, folded in;
\*  - f a major block: Tag_val(f) re-reads an immutable major header;
\*  - f young, not promoted: the tag is read by a second load (next action).
MinorGC_oldify_one_ReadForwardeeHeader(s) ==
  LET fr == MinorGC_of[s] IN
  /\ fr.pc = "ftag1" /\ MinorGC_fin[s].pc = "none"
  /\ IF fr.f \in MinorGC_Blk
       THEN /\ MinorGC_hdr[fr.f] # "in_progress"
            /\ IF MinorGC_hdr[fr.f] = "promoted"
                 THEN MinorGC_Decide(s, MinorGC_TagOf(MinorGC_fld0[fr.f]))
                 ELSE /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "ftag2"]
                      /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
       ELSE MinorGC_Decide(s, MinorGC_TagOf(fr.f))
  /\ MinorGC_UC_heap
  /\ MinorGC_UC_ofonly

\* minor_gc.c:331, second load: Tag_val(f) (mlvalues.h:244, a byte load of
\* f's header with no re-check). In_progress_hd (:175) and Promoted_hd
\* (minor_gc.h:79) both have tag 0.
MinorGC_oldify_one_ReadForwardeeTag(s) ==
  LET fr == MinorGC_of[s] IN
  /\ fr.pc = "ftag2" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_Decide(s, IF MinorGC_hdr[fr.f] = "young" THEN MinorGC_TagOf(fr.f) ELSE "Tag0")
  /\ MinorGC_UC_heap
  /\ MinorGC_UC_ofonly

\* try_promote allocation (minor_gc.c:221-241): caml_shared_fast_alloc
\* (:224) or caml_shared_try_alloc (:234). The latter may sweep a pool
\* (pool_find -> pool_sweep) and run the custom finaliser of a garbage
\* block in it (shared_heap.c:619-621) on this thread, before returning.
MinorGC_AfterAlloc(s) ==
  IF MinorGC_of[s].v = "young" THEN "writep"
  ELSE IF MinorGC_alone[s] THEN "alone" ELSE "cas"

MinorGC_try_promote_Alloc(s) ==
  /\ MinorGC_of[s].pc = "alloc" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = MinorGC_AfterAlloc(s)]
  /\ UNCHANGED <<MinorGC_W, MinorGC_fin>>
  /\ MinorGC_UC_heap /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_alone, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_roots /\ UNCHANGED <<MinorGC_rm, MinorGC_gcDone>>
  /\ UNCHANGED core_vars

\* Same allocation, slow path sweeping W's pool: W's finaliser runs first.
\* Normal step (not a fault): W is one block, finalised at most once.
MinorGC_try_promote_AllocSweep(s) ==
  /\ MinorGC_of[s].pc = "alloc" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_W = "garbage" /\ s = MinorGC_WOwner
  /\ MinorGC_W' = "finalised"
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s] =
                       [pc |-> IF MinorGC_WKind = "plain" THEN "delplain" ELSE "cls",
                        cls |-> "none"]]
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = MinorGC_AfterAlloc(s)]
  /\ MinorGC_UC_heap /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_alone, MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_roots /\ UNCHANGED <<MinorGC_rm, MinorGC_gcDone>>
  /\ UNCHANGED core_vars

\* minor_gc.c:255-257 domain_alone: plain header and field-0 stores
MinorGC_try_promote_AloneStore(s) ==
  LET v == MinorGC_of[s].v IN
  /\ MinorGC_of[s].pc = "alone" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_hdr' = [MinorGC_hdr EXCEPT ![v] = "promoted"]
  /\ MinorGC_fld0' = [MinorGC_fld0 EXCEPT ![v] = MinorGC_Copy(v)]
  /\ MinorGC_copies' = [MinorGC_copies EXCEPT ![v] = IF @ < 2 THEN @ + 1 ELSE @]
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "writep"]
  /\ UNCHANGED <<MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ MinorGC_UC_ofonly

\* minor_gc.c:259 atomic_compare_exchange_strong(hdr, &hd, In_progress_hd);
\* hd is the young header read at :305, so the CAS succeeds iff the header
\* is still young.
MinorGC_try_promote_Cas(s) ==
  LET v == MinorGC_of[s].v IN
  /\ MinorGC_of[s].pc = "cas" /\ MinorGC_fin[s].pc = "none"
  /\ IF MinorGC_hdr[v] = "young"
       THEN /\ MinorGC_hdr' = [MinorGC_hdr EXCEPT ![v] = "in_progress"]
            /\ MinorGC_copies' = [MinorGC_copies EXCEPT ![v] = IF @ < 2 THEN @ + 1 ELSE @]
            /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "fwd"]
       ELSE /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "lost"]
            /\ UNCHANGED <<MinorGC_hdr, MinorGC_copies>>
  /\ UNCHANGED <<MinorGC_fld0, MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ MinorGC_UC_ofonly

\* minor_gc.c:261 atomic_store_relaxed(Op_atomic_val(v), result)
MinorGC_try_promote_StoreForward(s) ==
  LET v == MinorGC_of[s].v IN
  /\ MinorGC_of[s].pc = "fwd" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_fld0' = [MinorGC_fld0 EXCEPT ![v] = MinorGC_Copy(v)]
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "hdrp"]
  /\ UNCHANGED <<MinorGC_hdr, MinorGC_copies, MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ MinorGC_UC_ofonly

\* minor_gc.c:263 atomic_store_release(Hp_atomic_val(v), Promoted_hd)
MinorGC_try_promote_StoreHeader(s) ==
  LET v == MinorGC_of[s].v IN
  /\ MinorGC_of[s].pc = "hdrp" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_hdr' = [MinorGC_hdr EXCEPT ![v] = "promoted"]
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s].pc = "writep"]
  /\ UNCHANGED <<MinorGC_fld0, MinorGC_copies, MinorGC_mem, MinorGC_uaf, MinorGC_badShort>>
  /\ MinorGC_UC_ofonly

\* minor_gc.c:264-277 CAS lost: spin_on_header until Promoted_hd (:268),
\* discard our block (:270), *p = Field(v, 0) + infix_offset (:276),
\* return 0: both callers then return (:338, :351).
MinorGC_try_promote_Lost(s) ==
  LET fr == MinorGC_of[s] IN
  /\ fr.pc = "lost" /\ MinorGC_fin[s].pc = "none"
  /\ MinorGC_hdr[fr.v] = "promoted"
  /\ MinorGC_Store({<<fr.p, MinorGC_fld0[fr.v]>>})
  /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = MinorGC_Idle]
  /\ MinorGC_UC_heap /\ UNCHANGED MinorGC_badShort
  /\ MinorGC_UC_ofonly

\* minor_gc.c:281-283 *p = result + infix_offset; return result. For an
\* anonymous young block whose header CAS another domain won (:264-277),
\* the store of the winner's copy (:276) is this same step ("old"). Then:
\*  - Forward copy branch (:338-341): p = Op_val(result), v = f; tail call;
\*  - else branch (:352-378): a one-word block's field 0 is a non-young
\*    word here ("data"), copied into the new block (not tracked).
MinorGC_try_promote_StoreResult(s) ==
  LET fr == MinorGC_of[s]
      res == IF fr.v = "young" THEN "old" ELSE MinorGC_Copy(fr.v) IN
  /\ fr.pc = "writep" /\ MinorGC_fin[s].pc = "none"
  /\ IF fr.k = "fwd"
       THEN LET e == MinorGC_Entry(fr.f, MinorGC_CV0) IN
            /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = e.fr]
            /\ MinorGC_Store({<<fr.p, res>>} \cup e.w)
       ELSE /\ MinorGC_of' = [MinorGC_of EXCEPT ![s] = MinorGC_Idle]
            /\ MinorGC_Store({<<fr.p, res>>})
  /\ MinorGC_UC_heap /\ UNCHANGED MinorGC_badShort
  /\ MinorGC_UC_ofonly

(***************************************************************************)
(* W's custom finaliser (the mkroot_stubs.c shape of ledger D-8/D-9):      *)
(*   caml_remove_generational_global_root(&s->v)  (or caml_remove_global_root) *)
(*   free(s)                                                               *)
(* running on slot s's thread inside an allocation or a major slice.       *)
(***************************************************************************)
\* caml_delete_global_root (globroots.c:71-84): with iterating_roots > 0
\* only mark the element ROOT_DELETED (:73-78, the thread already holds
\* roots_mutex); otherwise lock, caml_skiplist_remove, unlock (:80-82).
MinorGC_DeleteRoot(s, c, L) ==
  IF MinorGC_Iterating(s)
    THEN /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c][L] = IF @ # "absent" THEN "deleted" ELSE @]
         /\ UNCHANGED MinorGC_rmx
    ELSE /\ MinorGC_rmx = NoSlot
         /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c][L] = "absent"]
         /\ UNCHANGED MinorGC_rmx

MinorGC_UC_finonly ==
  /\ UNCHANGED <<MinorGC_cpc, MinorGC_vis, MinorGC_of, MinorGC_alone, MinorGC_W,
                 MinorGC_arr, MinorGC_left>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_ghost /\ UNCHANGED <<MinorGC_mem, MinorGC_rm>>
  /\ UNCHANGED core_vars

\* globroots.c:136 switch(classify_gc_root(*r)): unlocked load of the cell
MinorGC_Finaliser_Classify(s) ==
  LET cls == MinorGC_Classify(MinorGC_mem[MinorGC_CW]) IN
  /\ MinorGC_fin[s].pc = "cls"
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s] =
                       [pc |-> CASE cls = "OLD" -> "delold"
                                 [] cls = "YOUNG" -> "delyoung"
                                 [] OTHER -> "free",
                        cls |-> cls]]
  /\ MinorGC_reg' = IF cls = "UNTRACKED" THEN [MinorGC_reg EXCEPT ![MinorGC_CW] = FALSE]
                    ELSE MinorGC_reg
  /\ UNCHANGED <<MinorGC_cell, MinorGC_lst, MinorGC_rmx>>
  /\ MinorGC_UC_finonly

\* globroots.c:137-141 case OLD: delete from caml_global_roots_old, fall through
MinorGC_Finaliser_DeleteOld(s) ==
  /\ MinorGC_fin[s].pc = "delold"
  /\ MinorGC_DeleteRoot(s, MinorGC_CW, "o")
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s].pc = "delyoung"]
  /\ UNCHANGED <<MinorGC_cell, MinorGC_reg>>
  /\ MinorGC_UC_finonly

\* globroots.c:142-144 case YOUNG: delete from caml_global_roots_young
MinorGC_Finaliser_DeleteYoung(s) ==
  /\ MinorGC_fin[s].pc = "delyoung"
  /\ MinorGC_DeleteRoot(s, MinorGC_CW, "y")
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s].pc = "free"]
  /\ MinorGC_reg' = [MinorGC_reg EXCEPT ![MinorGC_CW] = FALSE]
  /\ UNCHANGED MinorGC_cell
  /\ MinorGC_UC_finonly

\* globroots.c:96-99 caml_remove_global_root (plain root, ledger D-9 shape)
MinorGC_Finaliser_DeletePlain(s) ==
  /\ MinorGC_fin[s].pc = "delplain"
  /\ MinorGC_DeleteRoot(s, MinorGC_CW, "pl")
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s].pc = "free"]
  /\ MinorGC_reg' = [MinorGC_reg EXCEPT ![MinorGC_CW] = FALSE]
  /\ UNCHANGED MinorGC_cell
  /\ MinorGC_UC_finonly

\* free(s): the root cell's memory is released; the finaliser returns
MinorGC_Finaliser_Free(s) ==
  /\ MinorGC_fin[s].pc = "free"
  /\ MinorGC_cell' = [MinorGC_cell EXCEPT ![MinorGC_CW] = "freed"]
  /\ MinorGC_fin' = [MinorGC_fin EXCEPT ![s] = MinorGC_FinIdle]
  /\ UNCHANGED <<MinorGC_reg, MinorGC_lst, MinorGC_rmx>>
  /\ MinorGC_UC_finonly

(***************************************************************************)
(* Registration and removal of generational roots by domain code           *)
(***************************************************************************)
MinorGC_UC_mut ==
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ MinorGC_UC_ghost

\* caml_domain_spawn, domain.c:1515-1518: caml_stat_alloc(ml_values) and
\* init_domain_ml_values (:1140-1147): callback and term_sync (fresh, young
\* values) are registered: classify YOUNG -> insert into
\* caml_global_roots_young under roots_mutex (globroots.c:121-123, :64-69).
\* The parent holds its domain lock and is not in an STW section, so no
\* young-root scan can run meanwhile: one step.
\* A struct the parent still holds here is the one of an earlier spawn whose
\* thread creation failed (domain.c:1521-1522 free_domain_ml_values, run by
\* Core's caml_domain_spawn_CreateFail without a MinorGC hook): its removal
\* and free (atomic w.r.t. scans for the same reason) is done now, and the
\* new struct takes its place.
MinorGC_caml_domain_spawn_Register(p) ==
  /\ Core_SpawnRegisterFrame(p)
  /\ MinorGC_rmx = NoSlot
  /\ LET mine == {MinorGC_Par(p, f) : f \in MinorGC_MlFields} IN
     /\ MinorGC_cell' = [c \in MinorGC_Cells |-> IF c \in mine THEN "live" ELSE MinorGC_cell[c]]
     /\ MinorGC_mem' = [d \in MinorGC_Dst |-> IF d \in mine THEN "young" ELSE MinorGC_mem[d]]
     /\ MinorGC_reg' = [c \in MinorGC_Cells |-> IF c \in mine THEN TRUE ELSE MinorGC_reg[c]]
     /\ MinorGC_lst' = [c \in MinorGC_Cells |->
                          IF c \in mine THEN [MinorGC_NoList EXCEPT !.y = "present"]
                          ELSE MinorGC_lst[c]]
  /\ UNCHANGED <<MinorGC_rmx, MinorGC_rm, MinorGC_uaf>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone>>

\* domain_create, domain.c:948-949: dls_root = Val_unit; registered as
\* generational root: classify UNTRACKED, no list operation.
\* Ghost bookkeeping: the child now holds its parent's ml_values (handed
\* over at :1520, p.ml_values; here parentOf[t] still names the parent, the
\* handshake is later). No STW section can run here (all_domains_lock held
\* with no leader, domain.c:816-842), so re-keying the cells is invisible.
MinorGC_domain_create_InitRoots(t) ==
  /\ CoreStep_dc_init_roots(t)
  /\ LET p == parentOf[t]
         moved == {f \in MinorGC_AllFields : p # NoThr /\ MinorGC_cell[MinorGC_Par(p, f)] = "live"}
         src(c) == IF c[1] = "k" /\ c[2] = t /\ c[3] \in moved THEN MinorGC_Par(p, c[3]) ELSE c
         gone(c) == c[1] = "p" /\ c[2] = p /\ c[3] \in moved
         dls(c) == MinorGC_ModelDls /\ c = MinorGC_Dls(S(t))
     IN /\ MinorGC_cell' = [c \in MinorGC_Cells |-> IF gone(c) THEN "unalloc" ELSE MinorGC_cell[src(c)]]
        /\ MinorGC_reg' = [c \in MinorGC_Cells |->
                             IF gone(c) THEN FALSE ELSE IF dls(c) THEN TRUE ELSE MinorGC_reg[src(c)]]
        /\ MinorGC_lst' = [c \in MinorGC_Cells |-> IF gone(c) THEN MinorGC_NoList ELSE MinorGC_lst[src(c)]]
        /\ MinorGC_mem' = [d \in MinorGC_Dst |->
                             IF d \in MinorGC_Cells
                               THEN IF gone(d) \/ dls(d) THEN "imm" ELSE MinorGC_mem[src(d)]
                               ELSE MinorGC_mem[d]]
  /\ UNCHANGED <<MinorGC_rmx, MinorGC_rm, MinorGC_uaf>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone>>

\* domain.c:1017-1019 caml_remove_generational_global_root(&dls_root):
\* dls_root is still Val_unit (UNTRACKED): no list operation.
MinorGC_domain_create_RemoveRoot(t) ==
  /\ CoreStep_dcf_remove_root(t)
  /\ MinorGC_reg' = IF MinorGC_ModelDls THEN [MinorGC_reg EXCEPT ![MinorGC_Dls(S(t))] = FALSE]
                    ELSE MinorGC_reg
  /\ UNCHANGED <<MinorGC_mem, MinorGC_cell, MinorGC_lst, MinorGC_rmx, MinorGC_rm, MinorGC_uaf>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone>>

\* Domain.DLS.set (domain.c:2505, :2520): caml_modify_generational_global_root
\* (&dls_root, young) (globroots.c:151-179): newval YOUNG; old class of *r:
\* OLD -> delete from old (:158-159); not YOUNG -> insert young (:160-161);
\* *r = newval (:178). Run by the domain's mutator holding its domain lock,
\* outside any STW section, so atomic w.r.t. the young-root scan.
MinorGC_caml_modify_generational_global_root_Dls(t) ==
  LET c == MinorGC_Dls(S(t))
      old == MinorGC_Classify(MinorGC_mem[c]) IN
  /\ MinorGC_ModelDls
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_lst' = [MinorGC_lst EXCEPT
                       ![c].o = IF old = "OLD" THEN "absent" ELSE @,
                       ![c].y = IF old # "YOUNG" THEN "present" ELSE @]
  /\ MinorGC_mem' = [MinorGC_mem EXCEPT ![c] = "young"]
  /\ UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_rmx, MinorGC_rm, MinorGC_uaf>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone>>
  /\ UNCHANGED core_vars

\* domain_thread_func after caml_domain_initialize_hook_exn (branch domain.c
\* :2059-2060; upstream domain.c:1445-1447): "release callback early",
\* caml_modify_generational_global_root(&ml_values->callback, Val_unit)
\* before the callback runs (MI-minorgc-1). newval is UNTRACKED, so
\* caml_remove_generational_global_root(r) (globroots.c:174): OLD -> delete
\* from the old list and fall through, YOUNG -> delete from the young list
\* (each delete takes roots_mutex, :80-82); then *r = Val_unit (:178). The
\* cell stays registered (reg): free_domain_ml_values later classifies it
\* UNTRACKED. The child holds its domain lock and is an STW participant
\* (since domain_create), outside any STW section, so no young-root scan
\* runs meanwhile: one step. The step follows Core's InitHook (pc "run");
\* that it comes before the callback's first action is not enforced
\* (Core change request: an InitHook frame for MinorGC). Only on the
\* success path: a failed hook or backup thread leaves the callback rooted
\* until dtf_free_ml.
MinorGC_domain_thread_func_ReleaseCallback(t) ==
  LET c == MinorGC_Chi(t, "callback")
      cls == MinorGC_Classify(MinorGC_mem[c]) IN
  /\ "callback" \in MinorGC_MlFields
  /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)
  /\ MinorGC_cell[c] = "live" /\ MinorGC_reg[c] /\ cls # "UNTRACKED"
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c].o = IF cls = "OLD" THEN "absent" ELSE @,
                                         ![c].y = "absent"]
  /\ MinorGC_mem' = [MinorGC_mem EXCEPT ![c] = "imm"]
  /\ UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_rmx, MinorGC_rm, MinorGC_uaf>>
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ UNCHANGED <<MinorGC_badShort, MinorGC_gcDone>>
  /\ UNCHANGED core_vars

\* ---- removal by a thread: free_domain_ml_values (domain.c:1149-1154) at
\* dtf_free_ml, and caml_remove_generational_global_root(&dls_root) at
\* t_remove_roots (domain.c:2394). The thread's iterating_roots is 0, so
\* each delete takes roots_mutex (globroots.c:80-82). ----

\* Parent of a child that failed before dc_init_roots: parentOf[t] until the
\* parent's handshake, then the parent waiting in caml_plat_thread_join
\* (domain.c:1552). Unique for |Thr| = 3 (see fragment; Core change request).
MinorGC_FailedParent(t) ==
  IF parentOf[t] # NoThr THEN parentOf[t]
  ELSE IF \E p \in Thr : mact[p] = "spawn_join"
                         /\ \E f \in MinorGC_AllFields : MinorGC_cell[MinorGC_Par(p, f)] = "live"
    THEN CHOOSE p \in Thr : mact[p] = "spawn_join"
                         /\ \E f \in MinorGC_AllFields : MinorGC_cell[MinorGC_Par(p, f)] = "live"
    ELSE NoThr

\* The ml_values struct thread t frees at domain.c:1463
MinorGC_StructCells(t) ==
  IF \E f \in MinorGC_AllFields : MinorGC_cell[MinorGC_Chi(t, f)] = "live"
    THEN MinorGC_SeqMap(MinorGC_FieldSeq, LAMBDA f : MinorGC_Chi(t, f))
    ELSE LET p == MinorGC_FailedParent(t) IN
         IF p # NoThr /\ hs[t] = "failed"
           THEN MinorGC_SeqMap(MinorGC_FieldSeq, LAMBDA f : MinorGC_Par(p, f))
           ELSE <<>>

MinorGC_UC_rm ==
  /\ MinorGC_UC_heap /\ MinorGC_UC_cb /\ MinorGC_UC_ghost /\ UNCHANGED MinorGC_mem

\* domain.c:1463 free_domain_ml_values(ml_values) starts
MinorGC_free_domain_ml_values_Start(t) ==
  LET cells == MinorGC_StructCells(t) IN
  /\ At(t, "dtf_free_ml") /\ MinorGC_rm[t].pc = "idle"
  /\ IF cells = <<>>
       THEN /\ CoreStep_dtf_free_ml(t)
            /\ UNCHANGED MinorGC_rm
       ELSE /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t] =
                                [pc |-> "cls", todo |-> cells, cls |-> "none",
                                 free |-> MinorGC_Range(cells), lbl |-> "ml"]]
            /\ UNCHANGED core_vars
  /\ MinorGC_UC_roots /\ MinorGC_UC_rm

\* domain.c:2394-2395 at t_remove_roots
MinorGC_caml_domain_terminate_RemoveRoots(t) ==
  /\ At(t, "t_remove_roots") /\ dlock[S(t)] = t /\ MinorGC_rm[t].pc = "idle"
  /\ IF MinorGC_ModelDls
       THEN /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t] =
                                [pc |-> "cls", todo |-> <<MinorGC_Dls(S(t))>>, cls |-> "none",
                                 free |-> {}, lbl |-> "dls"]]
            /\ UNCHANGED core_vars
       ELSE /\ CoreStep_t_remove_roots(t)
            /\ UNCHANGED MinorGC_rm
  /\ MinorGC_UC_roots /\ MinorGC_UC_rm

MinorGC_RmLabel(t) == IF MinorGC_rm[t].lbl = "ml" THEN "dtf_free_ml" ELSE "t_remove_roots"
MinorGC_NextTodo(t) ==
  LET tl == Tail(MinorGC_rm[t].todo) IN
  [MinorGC_rm[t] EXCEPT !.todo = tl, !.pc = IF tl = <<>> THEN "fin" ELSE "cls", !.cls = "none"]

\* globroots.c:136 classify_gc_root(*r): an unlocked load of the cell. The
\* thread of a failed spawn is no STW participant (domain.c:1881) and holds
\* no domain lock, so a young-root scan may promote *r and move r to the old
\* list after this load (ledger D-1).
MinorGC_caml_remove_generational_global_root_Classify(t) ==
  LET c == Head(MinorGC_rm[t].todo)
      cls == MinorGC_Classify(MinorGC_mem[c]) IN
  /\ MinorGC_rm[t].pc = "cls" /\ At(t, MinorGC_RmLabel(t))
  /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t] =
                      CASE cls = "OLD" -> [@ EXCEPT !.pc = "delold", !.cls = cls]
                        [] cls = "YOUNG" -> [@ EXCEPT !.pc = "delyoung", !.cls = cls]
                        [] OTHER -> MinorGC_NextTodo(t)]
  /\ MinorGC_reg' = IF cls = "UNTRACKED" THEN [MinorGC_reg EXCEPT ![c] = FALSE] ELSE MinorGC_reg
  /\ UNCHANGED <<MinorGC_cell, MinorGC_lst, MinorGC_rmx>>
  /\ MinorGC_UC_rm /\ UNCHANGED core_vars

\* globroots.c:138 -> :80-82 lock roots_mutex, remove from old, unlock
MinorGC_caml_remove_generational_global_root_DeleteOld(t) ==
  LET c == Head(MinorGC_rm[t].todo) IN
  /\ MinorGC_rm[t].pc = "delold" /\ At(t, MinorGC_RmLabel(t))
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c].o = "absent"]
  /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t].pc = "delyoung"]
  /\ UNCHANGED <<MinorGC_cell, MinorGC_reg, MinorGC_rmx>>
  /\ MinorGC_UC_rm /\ UNCHANGED core_vars

\* globroots.c:143 -> :80-82 lock roots_mutex, remove from young (a missing
\* key is silently ignored, skiplist.c:182-183), unlock
MinorGC_caml_remove_generational_global_root_DeleteYoung(t) ==
  LET c == Head(MinorGC_rm[t].todo) IN
  /\ MinorGC_rm[t].pc = "delyoung" /\ At(t, MinorGC_RmLabel(t))
  /\ MinorGC_rmx = NoSlot
  /\ MinorGC_lst' = [MinorGC_lst EXCEPT ![c].y = "absent"]
  /\ MinorGC_reg' = [MinorGC_reg EXCEPT ![c] = FALSE]
  /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t] = MinorGC_NextTodo(t)]
  /\ UNCHANGED <<MinorGC_cell, MinorGC_rmx>>
  /\ MinorGC_UC_rm /\ UNCHANGED core_vars

\* domain.c:1153 caml_stat_free(ml_values) and return (dtf_free_ml), or the
\* end of the dls_root removal (t_remove_roots; backtrace_last_exn at :2395
\* is not modelled)
MinorGC_RemoveRoots_Finish(t) ==
  /\ MinorGC_rm[t].pc = "fin"
  /\ IF MinorGC_rm[t].lbl = "ml"
       THEN /\ CoreStep_dtf_free_ml(t)
            /\ MinorGC_cell' = [c \in MinorGC_Cells |->
                                  IF c \in MinorGC_rm[t].free THEN "freed" ELSE MinorGC_cell[c]]
       ELSE /\ CoreStep_t_remove_roots(t)
            /\ UNCHANGED MinorGC_cell
  /\ MinorGC_rm' = [MinorGC_rm EXCEPT ![t] = MinorGC_RmIdle]
  /\ UNCHANGED <<MinorGC_reg, MinorGC_lst, MinorGC_rmx>>
  /\ MinorGC_UC_rm

(***************************************************************************)
(* Next-state relation                                                     *)
(***************************************************************************)
MinorGC_SlotStep(s) ==
  \/ MinorGC_caml_empty_minor_heap_promote_Start(s)
  \/ MinorGC_caml_scan_global_young_roots_Lock(s)
  \/ \E c \in MinorGC_Cells : MinorGC_caml_iterate_global_roots_Visit(s, c)
  \/ MinorGC_caml_iterate_global_roots_EndPlain(s)
  \/ MinorGC_caml_scan_global_young_roots_Move(s)
  \/ MinorGC_caml_empty_minor_heap_promote_RememberedSet(s)
  \/ MinorGC_caml_empty_minor_heap_promote_LocalRoots(s)
  \/ MinorGC_caml_empty_minor_heap_promote_Arrive(s)
  \/ MinorGC_minor_gc_leave_barrier_Leave(s)
  \/ MinorGC_minor_gc_leave_barrier_Slice(s)
  \/ MinorGC_oldify_one_ReadHeader(s)
  \/ MinorGC_oldify_one_ReadField0(s)
  \/ MinorGC_oldify_one_ReadForwardeeHeader(s)
  \/ MinorGC_oldify_one_ReadForwardeeTag(s)
  \/ MinorGC_try_promote_Alloc(s)
  \/ MinorGC_try_promote_AllocSweep(s)
  \/ MinorGC_try_promote_AloneStore(s)
  \/ MinorGC_try_promote_Cas(s)
  \/ MinorGC_try_promote_StoreForward(s)
  \/ MinorGC_try_promote_StoreHeader(s)
  \/ MinorGC_try_promote_Lost(s)
  \/ MinorGC_try_promote_StoreResult(s)
  \/ MinorGC_Finaliser_Classify(s)
  \/ MinorGC_Finaliser_DeleteOld(s)
  \/ MinorGC_Finaliser_DeleteYoung(s)
  \/ MinorGC_Finaliser_DeletePlain(s)
  \/ MinorGC_Finaliser_Free(s)

MinorGC_ThreadStep(t) ==
  \/ MinorGC_caml_domain_spawn_Register(t)
  \/ MinorGC_domain_create_InitRoots(t)
  \/ MinorGC_domain_create_RemoveRoot(t)
  \/ MinorGC_caml_modify_generational_global_root_Dls(t)
  \/ MinorGC_domain_thread_func_ReleaseCallback(t)
  \/ MinorGC_free_domain_ml_values_Start(t)
  \/ MinorGC_caml_domain_terminate_RemoveRoots(t)
  \/ MinorGC_caml_remove_generational_global_root_Classify(t)
  \/ MinorGC_caml_remove_generational_global_root_DeleteOld(t)
  \/ MinorGC_caml_remove_generational_global_root_DeleteYoung(t)
  \/ MinorGC_RemoveRoots_Finish(t)

MinorGC_Next ==
  \/ \E s \in Slot : MinorGC_SlotStep(s)
  \/ \E t \in Thr : MinorGC_ThreadStep(t)

\* No fault actions: W's finaliser is a normal step (see fragment).
MinorGC_Fault == FALSE

\* Weak fairness per slot and per thread over the steps the code must take:
\* a minor callback, once entered, is driven to its end (STW participants
\* run until the barrier releases, minor_gc.c:848-874), a remover proceeds
\* once roots_mutex is free, a registration in progress completes.
\* Optional environment choices are excluded: the finaliser-running sweeps
\* (AllocSweep, Slice; the plain Alloc is always enabled with AllocSweep)
\* and the mutator's DLS.set.
MinorGC_SlotProgress(s) ==
  MinorGC_SlotStep(s) /\ ~MinorGC_try_promote_AllocSweep(s) /\ ~MinorGC_minor_gc_leave_barrier_Slice(s)
MinorGC_ThreadProgress(t) ==
  MinorGC_ThreadStep(t) /\ ~MinorGC_caml_modify_generational_global_root_Dls(t)
MinorGC_Fairness ==
  /\ \A s \in Slot : WF_MinorGC_FairVars(MinorGC_SlotProgress(s))
  /\ \A t \in Thr : WF_MinorGC_FairVars(MinorGC_ThreadProgress(t))

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
MinorGC_Present(c) ==
  \/ MinorGC_lst[c].pl = "present" \/ MinorGC_lst[c].y = "present" \/ MinorGC_lst[c].o = "present"

\* Brief §5 NoDanglingRoot, part 1 (Scenarios 1, 4; D-1, D-8): every
\* element of a root list that is not marked ROOT_DELETED designates live
\* memory (it will be dereferenced by the next scan, globroots.c:246-247).
MinorGC_RootListsLive ==
  \A c \in MinorGC_Cells : MinorGC_Present(c) => MinorGC_cell[c] = "live"

\* Brief §5 NoDanglingRoot, part 2 (D-9): no root cell is written after free
MinorGC_NoWriteAfterFree == ~MinorGC_uaf

MinorGC_NoDanglingRoot == MinorGC_RootListsLive /\ MinorGC_NoWriteAfterFree

\* Earlier symptom of D-1/D-8: once a removal has finished, the cell is in
\* no list unmarked (globroots.c:42-44: deleted entries are removed).
MinorGC_RemovedRootUnlisted ==
  \A c \in MinorGC_Cells : (MinorGC_cell[c] # "unalloc" /\ ~MinorGC_reg[c]) => ~MinorGC_Present(c)

\* Brief §5 PromotedOnce (Scenario 4): a young block is copied (published) at most once
MinorGC_PromotedOnce == \A b \in MinorGC_Blk : MinorGC_copies[b] <= 1

\* Brief §5 ForwardTargetType (Scenario 4, D-7): a Forward short-circuit never
\* yields a Double, Lazy, Forcing or Forward block
MinorGC_ForwardTargetType == ~MinorGC_badShort

\* Structural: generational-roots invariant of globroots.c:53-56 for
\* registered generational cells: a young value is in the young list.
MinorGC_GenRootsYoungListed ==
  \A c \in MinorGC_Cells \ (IF MinorGC_WKind = "plain" THEN {MinorGC_CW} ELSE {}) :
    (MinorGC_reg[c] /\ MinorGC_cell[c] = "live" /\ MinorGC_IsYoung(MinorGC_mem[c]))
      => MinorGC_lst[c].y # "absent"

\* Structural: domain_alone implies a single participant (minor_gc.c:555)
MinorGC_AloneIsSingle ==
  \A s \in Slot : (MinorGC_cpc[s] # "idle" /\ MinorGC_alone[s]) => Cardinality(stwParticipants) = 1

\* Structural: roots_mutex is held across steps only by the scanning slot
MinorGC_MutexHeldByScanner ==
  MinorGC_rmx # NoSlot => MinorGC_cpc[MinorGC_rmx] \in {"g_plain", "g_young"}

\* Structural: after a completed minor GC no destination refers to the
\* (reused) minor heap: no stale pointer to V or F (minor_gc.c:653-657, :683-688).
MinorGC_NoYoungAfterMinor ==
  (MinorGC_gcDone /\ \A s \in Slot : MinorGC_cpc[s] = "idle")
    => \A d \in {MinorGC_Loc, MinorGC_Rs, MinorGC_CV0} : MinorGC_mem[d] \notin MinorGC_Blk

MinorGC_Structural ==
  /\ MinorGC_GenRootsYoungListed /\ MinorGC_AloneIsSingle
  /\ MinorGC_MutexHeldByScanner /\ MinorGC_NoYoungAfterMinor
=============================================================================
