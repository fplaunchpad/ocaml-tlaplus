------------------------------- MODULE Memprof ------------------------------
(***************************************************************************)
(* Statistical memory profiler (Gc.Memprof) of the OCaml 5 runtime         *)
(* (runtime/memprof.c @ bbe7532598, stdlib/gc.ml:127-200).                 *)
(* Scenario 9 "Memprof tables and profile status under callbacks and       *)
(* remote stop/discard" (ledger D-23, D-24, D-25, MC-9) and the memprof    *)
(* part of Scenario 1 (ledger D-2): per-domain tables, the orphan list and  *)
(* the GC hooks of STW callbacks.                                          *)
(*                                                                         *)
(* One memprof thread state per domain (Core runs one thread per domain;   *)
(* systhreads are not modeled), so per-thread state is indexed by slot.    *)
(*                                                                         *)
(* Granularity. The only cross-domain interleaving points of memprof are   *)
(* the Status load and Set_status store on a shared profile object         *)
(* (memprof.c:406, :414-415), the orphans_lock (memprof.c:989-993,          *)
(* :1010-1016) and poll points (allocations that may service an STW, and   *)
(* OCaml callback code). Domain-local stretches between them are one       *)
(* action. Where a stretch contains several Status loads of the same      *)
(* profile (e.g. validated_config of two tables) they are merged; the      *)
(* fragment lists these merges.                                            *)
(*                                                                         *)
(* Abstractions (listed in the fragment): the table indices es->active,     *)
(* es->evict and es->young are replaced by their meaning (first entry with *)
(* a pending callback; full eviction; all young entries); a GC hook        *)
(* decides survival of all young (resp. old) tracked blocks of the domain  *)
(* at once; CONFIG_STATUS_SAMPLING_MIN is not modeled; the number of        *)
(* entries per domain is bounded (new_entry returns Invalid_index, the     *)
(* code's allocation-failure path, at the bound).                          *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    Memprof_MinCap,      \* scaled MIN_ENTRIES_{DOMAIN,THREAD,ORPHAN}_CAPACITY (memprof.c:537-544)
    Memprof_MaxEntries,  \* bound on entries held by one domain (all its tables)
    Memprof_SubAllocs    \* sub-allocations of a combined allocation (native >= 2, bytecode 1)

ASSUME Memprof_MinCap \in Nat \ {0}
ASSUME Memprof_MaxEntries \in Nat \ {0}
ASSUME Memprof_SubAllocs \in Nat \ {0}

Memprof_Profs == {"p1", "p2"}          \* Gc.Memprof.t config blocks (bounded: 2 starts)
Memprof_NONE == "NONE"                 \* CONFIG_NONE = Val_unit (memprof.c:404)
Memprof_OIds == {"o1", "o2", "o3"}     \* memprof_orphan_table_s objects (bounded)
Memprof_Statuses == {"unused", "sampling", "stopped", "discarded"}
Memprof_Rank(st) == CASE st = "unused" -> 0 [] st = "sampling" -> 1
                      [] st = "stopped" -> 2 [] OTHER -> 3

Memprof_DK(s) == <<"d", s>>            \* domain->entries
Memprof_TK(s) == <<"t", s>>            \* domain->current->entries (the thread table)
Memprof_OK(o) == <<"o", o>>            \* ot->entries
Memprof_NoKey == <<"n", "n">>
Memprof_TabKeys == {Memprof_DK(s) : s \in Slot} \cup {Memprof_TK(s) : s \in Slot}
                   \cup {Memprof_OK(o) : o \in Memprof_OIds}

\* entry_s (memprof.c:459-510): blk "off" = offset into a combined allocation,
\* "young"/"old" = tracked block, "none" = Val_unit. cbs = e->callbacks mask
\* (A alloc, P promote, D dealloc). run = (e->runner != NULL).
Memprof_EntrySet == [blk : {"off", "young", "old", "none"}, prom : BOOLEAN,
                     deal : BOOLEAN, cbs : SUBSET {"A", "P", "D"},
                     del : BOOLEAN, run : BOOLEAN]
Memprof_NewEntry(b) == [blk |-> b, prom |-> FALSE, deal |-> FALSE, cbs |-> {},
                        del |-> FALSE, run |-> FALSE]
\* entries_s (memprof.c:514-533): config, t[0..size-1], capacity, and
\* es->active as a 1-based index act \in 1..size+1 (MI-memprof-2): entries
\* below act have nothing to run; the code's "may have callbacks" test is
\* active < size (memprof.c:1047, :1363, :1846, :1928), true also when act
\* is left on a running entry or after a raise (over-approximate by design,
\* comment at :592).
Memprof_EmptyTab == [cfg |-> Memprof_NONE, ent |-> <<>>, cap |-> 0, act |-> 1]
Memprof_Active(tb) == tb.act <= Len(tb.ent)

Memprof_Locals == [cfg : Memprof_Profs \cup {Memprof_NONE},   \* outer op: rooted config / stop's config
                   p : Memprof_Profs \cup {Memprof_NONE},     \* outer op: start's new config / discard arg
                   ccfg : Memprof_Profs \cup {Memprof_NONE},  \* callback-level stop's config
                   cp : Memprof_Profs \cup {Memprof_NONE},    \* callback-level discard arg
                   res : {"ok", "exn"},                        \* caml_result of the run
                   tab : Memprof_TabKeys \cup {Memprof_NoKey}, \* es of entries_run_callbacks_res
                   ph : {"-", "dom", "thr", "orph", "orl", "sy"}, \* which table run_callbacks is at (orph: before the orphan pre-check :1928; orl: in its loop)
                   i : Nat,                                    \* index taken before an allocation
                   cbk : {"-", "A", "P", "D"},                 \* callback kind running
                   sub : Nat]                                  \* sub-allocations left
Memprof_LocInit == [cfg |-> Memprof_NONE, p |-> Memprof_NONE, ccfg |-> Memprof_NONE,
                    cp |-> Memprof_NONE, res |-> "ok", tab |-> Memprof_NoKey, ph |-> "-",
                    i |-> 0, cbk |-> "-", sub |-> 0]

VARIABLES
    Memprof_status,  \* Field(config, CONFIG_FIELD_STATUS) per profile (memprof.c:406, :414)
    Memprof_hi,      \* ghost: highest status ever stored for the profile
    Memprof_ndisc,   \* ghost: successful Gc.Memprof.discard calls per profile
    Memprof_tab,     \* all entries tables (domain, thread, orphan)
    Memprof_orph,    \* domain->orphans (memprof.c:589), list of orphan table ids
    Memprof_gorph,   \* global orphans list (memprof.c:633)
    Memprof_susp,    \* thread->suspended (memprof.c:550)
    Memprof_pend,    \* domain->pending (memprof.c:595)
    Memprof_opend,   \* domain->orphans_pending (memprof.c:592)
    Memprof_trig,    \* Caml_state->memprof_young_trigger above young_start (minor_gc.c:1084)
    Memprof_op,      \* outer operation of the domain's thread (sub-pc under mact "Memprof")
    Memprof_rc,      \* caml_memprof_run_callbacks_res / entries_run_callbacks_res sub-pc
    Memprof_cb,      \* OCaml callback body sub-pc
    Memprof_loc,     \* C locals of the running operation
    Memprof_gc,      \* GC hook sub-pc of a slot inside an STW callback
    Memprof_bar,     \* minor_gc_end_barrier arrivals (minor_gc.c:731-748)
    Memprof_barRel,  \* minor_gc_end_barrier released
    Memprof_barLeft, \* participants that left the end barrier
    Memprof_cyc,     \* caml_memprof_after_major_gc ran in this finish_cycle callback (MI-cross-1)
    Memprof_bad      \* ghost: undefined behaviour observed

Memprof_vars == <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                  Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                  Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_gc, Memprof_bar,
                  Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
Memprof_FairVars == <<core_vars, Memprof_vars>>

Memprof_BadInit == [idxCap |-> {},       \* sites that used an entry index >= capacity (heap OOB, D-23)
                    idxSize |-> {},      \* sites that used an index >= size (stale index)
                    cfgNone |-> {},      \* sites that read Field(CONFIG_NONE, n) (D-24 SIGSEGV)
                    assertSampling |-> FALSE, \* debug CAMLassert(actually_sampling) :2028
                    xferCfg |-> FALSE,   \* debug CAMLassert(from->config == to->config) :849
                    crash |-> FALSE]     \* MI-3: SIGSEGV at :1390-1391 after a malloc failure in new_domain

Memprof_IdxSites == {"rcr", "ra"}
Memprof_CfgSites == {"sy", "sb", "trig", "ra"}
Memprof_OpSet == {"none", "st_rc", "st_install", "sp_rc", "sp_read", "sp_store", "dc_store",
                  "rc", "sy_sub", "sy_alloc", "sy_rc", "sy_post"}
Memprof_TypeOK ==
  /\ Memprof_status \in [Memprof_Profs -> Memprof_Statuses]
  /\ Memprof_hi \in [Memprof_Profs -> Memprof_Statuses]
  /\ Memprof_ndisc \in [Memprof_Profs -> 0..3]
  /\ \A K \in Memprof_TabKeys :
       /\ Memprof_tab[K].cfg \in Memprof_Profs \cup {Memprof_NONE}
       /\ Memprof_tab[K].cap \in Nat
       /\ Memprof_tab[K].act \in 1..(Len(Memprof_tab[K].ent) + 1)
       /\ Len(Memprof_tab[K].ent) <= 2 * Memprof_MaxEntries
       /\ \A i \in DOMAIN Memprof_tab[K].ent : Memprof_tab[K].ent[i] \in Memprof_EntrySet
  /\ DOMAIN Memprof_tab = Memprof_TabKeys
  /\ Memprof_orph \in [Slot -> Seq(Memprof_OIds)]
  /\ Memprof_gorph \in Seq(Memprof_OIds)
  /\ Memprof_susp \in [Slot -> BOOLEAN]
  /\ Memprof_pend \in [Slot -> BOOLEAN]
  /\ Memprof_opend \in [Slot -> BOOLEAN]
  /\ Memprof_trig \in [Slot -> BOOLEAN]
  /\ Memprof_op \in [Slot -> Memprof_OpSet]
  /\ Memprof_rc \in [Slot -> {"idle", "begin", "loop", "ra_alloc", "cb", "end"}]
  /\ Memprof_cb \in [Slot -> {"none", "body", "stop2", "disc2"}]
  /\ Memprof_loc \in [Slot -> Memprof_Locals]
  /\ Memprof_gc \in [Slot -> {"idle", "trig", "bar", "barwait", "after", "major"}]
  /\ Memprof_bar \subseteq Slot /\ Memprof_barLeft \subseteq Slot
  /\ Memprof_barRel \in BOOLEAN
  /\ Memprof_cyc \in [Slot -> BOOLEAN]
  /\ Memprof_bad \in [idxCap : SUBSET Memprof_IdxSites, idxSize : SUBSET Memprof_IdxSites,
                      cfgNone : SUBSET Memprof_CfgSites,
                      assertSampling : BOOLEAN, xferCfg : BOOLEAN, crash : BOOLEAN]

Memprof_Init ==
  /\ Memprof_status = [p \in Memprof_Profs |-> "unused"]
  /\ Memprof_hi = [p \in Memprof_Profs |-> "unused"]
  /\ Memprof_ndisc = [p \in Memprof_Profs |-> 0]
  /\ Memprof_tab = [K \in Memprof_TabKeys |-> Memprof_EmptyTab]
  /\ Memprof_orph = [s \in Slot |-> <<>>]
  /\ Memprof_gorph = <<>>
  /\ Memprof_susp = [s \in Slot |-> FALSE]
  /\ Memprof_pend = [s \in Slot |-> FALSE]
  /\ Memprof_opend = [s \in Slot |-> FALSE]
  /\ Memprof_trig = [s \in Slot |-> FALSE]
  /\ Memprof_op = [s \in Slot |-> "none"]
  /\ Memprof_rc = [s \in Slot |-> "idle"]
  /\ Memprof_cb = [s \in Slot |-> "none"]
  /\ Memprof_loc = [s \in Slot |-> Memprof_LocInit]
  /\ Memprof_gc = [s \in Slot |-> "idle"]
  /\ Memprof_bar = {} /\ Memprof_barRel = FALSE /\ Memprof_barLeft = {}
  /\ Memprof_cyc = [s \in Slot |-> FALSE]
  /\ Memprof_bad = Memprof_BadInit

(***************************************************************************)
(* Pure table operations (each mirrors one C function)                     *)
(***************************************************************************)
\* entry_delete (memprof.c:731-742)
Memprof_Del(e) == [e EXCEPT !.del = TRUE, !.blk = "none"]

\* entries_ensure (memprof.c:674-695); reallocation failure not modeled here
Memprof_Ensure(tb, g) ==
  IF tb.cap = 0 /\ g = 0 THEN tb
  ELSE LET ns == Len(tb.ent) + g IN
       IF ns <= tb.cap /\ (4 * ns >= tb.cap \/ tb.cap = Memprof_MinCap) THEN tb
       ELSE [tb EXCEPT !.cap = IF 2 * ns < Memprof_MinCap THEN Memprof_MinCap ELSE 2 * ns]

\* entries_evict (memprof.c:747-776): compaction; the runner's running_index
\* follows its entry (:758-763), represented by the run flag's position
\* es->active follows its entry (:769): 1 + the kept entries below it
Memprof_Evict(tb) ==
  Memprof_Ensure([tb EXCEPT !.ent = SelectSeq(tb.ent, LAMBDA e : ~e.del),
                            !.act = 1 + Cardinality({i \in DOMAIN tb.ent :
                                                        i < tb.act /\ ~tb.ent[i].del})], 0)
\* es->active lowered to the first of the indices [I] (:810, :1428-1429)
Memprof_Lower(tb, I) ==
  IF \E i \in I : i < tb.act THEN [tb EXCEPT !.act = CHOOSE i \in I : \A j \in I : i <= j]
  ELSE tb

\* entries_clear_inactive (memprof.c:825-834)
Memprof_ClearInactive(tb) ==
  LET es == tb.ent IN
  Memprof_Evict([tb EXCEPT !.ent = [i \in DOMAIN es |->
                                      IF es[i].run THEN es[i] ELSE Memprof_Del(es[i])]])

\* validated_config (memprof.c:891-899): reads Status(es->config)
Memprof_Validated(tb) ==
  IF tb.cfg # Memprof_NONE /\ Memprof_status[tb.cfg] = "discarded"
    THEN Memprof_ClearInactive([tb EXCEPT !.cfg = Memprof_NONE])
    ELSE tb

\* entries_clear_offsets (memprof.c:799-820)
Memprof_ClearOffsets(tb) ==
  LET es == tb.ent IN
  Memprof_Evict([Memprof_Lower(tb, {i \in DOMAIN es : es[i].blk = "off" /\ "A" \in es[i].cbs})
                 EXCEPT !.ent = [i \in DOMAIN es |->
     IF es[i].blk # "off" THEN es[i]
     ELSE IF "A" \in es[i].cbs
            THEN [es[i] EXCEPT !.blk = "none", !.deal = TRUE]     \* :804-810
            ELSE Memprof_Del(es[i])]])                            \* :811-816

\* entries_transfer (memprof.c:842-886): <<from', to', assertion failed>>
Memprof_Transfer(from, to) ==
  IF Len(from.ent) = 0 THEN <<from, to, FALSE>>                  \* :844-845
  ELSE LET f == Memprof_Validated(from)                          \* :847
           t0 == Memprof_Validated(to)                           \* :848
           t1 == Memprof_Ensure(t0, Len(f.ent))                  \* :851
           moved == [i \in DOMAIN f.ent |->                      \* :857-871
                       IF f.ent[i].cbs = {} THEN Memprof_Del(f.ent[i]) ELSE f.ent[i]]
       IN <<Memprof_Ensure([f EXCEPT !.ent = <<>>, !.act = 1], 0), \* :883-884
            [t1 EXCEPT !.ent = t1.ent \o moved,
                       !.act = IF t1.act = Len(t1.ent) + 1               \* :879-881
                                 THEN f.act + Len(t1.ent) ELSE t1.act],
            f.cfg # t0.cfg>>                                     \* :849

\* A pending callback: the entry at es->active would run one
\* (entries_run_callbacks_res :1855-1884)
Memprof_Pending(e) ==
  /\ ~e.del /\ ~e.run
  /\ \/ "A" \notin e.cbs
     \/ e.prom /\ "P" \notin e.cbs
     \/ e.deal /\ "D" \notin e.cbs
\* the loop :1846-1885 skips (++active) entries at or after es->active
\* that have nothing to run and stops at the first one that has
Memprof_PendFrom(tb) == {i \in DOMAIN tb.ent : i >= tb.act /\ Memprof_Pending(tb.ent[i])}
Memprof_HasPend(tb) == Memprof_PendFrom(tb) # {}
Memprof_FirstPend(tb) == CHOOSE i \in Memprof_PendFrom(tb) :
                           \A j \in Memprof_PendFrom(tb) : i <= j
Memprof_RunIdx(tb) == IF \E i \in DOMAIN tb.ent : tb.ent[i].run
                        THEN CHOOSE i \in DOMAIN tb.ent : tb.ent[i].run ELSE 0

Memprof_SlotKeys(s) == {Memprof_DK(s), Memprof_TK(s)}
                       \cup {Memprof_OK(Memprof_orph[s][j]) : j \in DOMAIN Memprof_orph[s]}
\* thread->running_table: the slot's table holding the running entry
Memprof_RunKey(s) ==
  IF \E K \in Memprof_SlotKeys(s) : Memprof_RunIdx(Memprof_tab[K]) > 0
    THEN CHOOSE K \in Memprof_SlotKeys(s) : Memprof_RunIdx(Memprof_tab[K]) > 0
    ELSE Memprof_NoKey

RECURSIVE Memprof_SumOrph(_)
Memprof_SumOrph(ol) == IF ol = <<>> THEN 0
                       ELSE Len(Memprof_tab[Memprof_OK(Head(ol))].ent) + Memprof_SumOrph(Tail(ol))
\* entries held by domain s (bound Memprof_MaxEntries applies to new entries)
Memprof_Entries(s) ==
  Len(Memprof_tab[Memprof_DK(s)].ent) + Len(Memprof_tab[Memprof_TK(s)].ent)
  + Memprof_SumOrph(Memprof_orph[s])

Memprof_Sampling(c) == c # Memprof_NONE /\ Memprof_status[c] = "sampling"   \* :408-410

\* actually_sampling (memprof.c:911-922) evaluated on a thread table [tt]
Memprof_ActSampling(s, tt) == ~Memprof_susp[s] /\ Memprof_Sampling(Memprof_Validated(tt).cfg)

\* orphan table objects not on any list (model bound: 3 objects)
Memprof_FreeO == {o \in Memprof_OIds :
                      /\ \A x \in Slot : \A j \in DOMAIN Memprof_orph[x] : Memprof_orph[x][j] # o
                      /\ \A j \in DOMAIN Memprof_gorph : Memprof_gorph[j] # o}

Memprof_SetStatus(p, st) ==
  /\ Memprof_status' = [Memprof_status EXCEPT ![p] = st]
  /\ Memprof_hi' = [Memprof_hi EXCEPT ![p] = IF Memprof_Rank(st) > Memprof_Rank(@) THEN st ELSE @]

(***************************************************************************)
(* Composite domain-local procedures, as relations over the slot's state.  *)
(* Each yields a record of new values; actions assign them.                *)
(***************************************************************************)
\* orphans_update_pending (memprof.c:1031-1052) on tables [tb] and list [ol]
Memprof_UpdPending(tb, ol) ==
  LET V(o) == LET v == Memprof_Validated(tb[Memprof_OK(o)]) IN
              IF v.cfg = Memprof_NONE THEN Memprof_ClearInactive(v) ELSE v     \* :1039-1042
      keep(o) == Len(V(o).ent) > 0                                             \* :1043
      inl(o) == \E j \in DOMAIN ol : ol[j] = o
  IN [tab |-> [K \in Memprof_TabKeys |->
                IF K[1] = "o" /\ inl(K[2])
                  THEN IF keep(K[2]) THEN V(K[2]) ELSE Memprof_EmptyTab        \* :1044 destroy
                  ELSE tb[K]],
      orph |-> SelectSeq(ol, LAMBDA o : keep(o)),
      opend |-> \E j \in DOMAIN ol : keep(ol[j]) /\ Memprof_Active(V(ol[j]))]   \* :1047

\* set_action_pending_as_needed (memprof.c:1359-1369)
Memprof_PendAsNeeded(s, tb, opend, susp) ==
  IF susp THEN Memprof_pend[s]
  ELSE Memprof_Active(tb[Memprof_DK(s)]) \/ Len(tb[Memprof_TK(s)].ent) > 0 \/ opend   \* :1363-1365

\* caml_memprof_set_trigger (memprof.c:1975-1990) with thread table tt:
\* actually_sampling validates the thread table (side effect) and then
\* rand_geom reads domain->entries.config (:1193, :1155).
Memprof_TrigVal(s, tt) == Memprof_ActSampling(s, tt)
Memprof_TrigTab(s, tt) == IF Memprof_susp[s] THEN tt ELSE Memprof_Validated(tt)
Memprof_TrigBad(s, tt, dt) == Memprof_ActSampling(s, tt) /\ dt.cfg = Memprof_NONE

\* orphans_create (memprof.c:933-974) on tables tb of slot s, orphan id o.
\* Result: tables, list, assertion flag, created?
Memprof_OrphansCreate(s, tb, ol, o) ==
  LET tt == Memprof_ClearOffsets(tb[Memprof_TK(s)])          \* :938-942
      dt == Memprof_Evict(tb[Memprof_DK(s)])                 \* :944
      total == Len(tt.ent) + Len(dt.ent)
      ot0 == Memprof_Ensure([cfg |-> dt.cfg, ent |-> <<>>, cap |-> 0, act |-> 1], total)  \* :954-956
      x1 == Memprof_Transfer(dt, ot0)                        \* :964
      x2 == Memprof_Transfer(tt, x1[2])                      \* :968
  IN IF total = 0
       THEN [tab |-> [tb EXCEPT ![Memprof_TK(s)] = tt, ![Memprof_DK(s)] = dt],
             orph |-> ol, bad |-> FALSE]                     \* :947-948
       ELSE [tab |-> [tb EXCEPT ![Memprof_TK(s)] = x2[1], ![Memprof_DK(s)] = x1[1],
                                ![Memprof_OK(o)] = x2[2]],
             orph |-> <<o>> \o ol,                           \* :971-972
             bad |-> x1[3] \/ x2[3]]

(***************************************************************************)
(* Domain lifecycle labels owned by this module                            *)
(***************************************************************************)
\* domain.c:906-909 caml_memprof_new_domain (memprof.c:1605-1627): a fresh
\* domain state; the domain and thread tables inherit the parent's
\* domain->entries.config (:1618-1620); rand_init (:1622-1626).
Memprof_caml_memprof_new_domain(t) ==
  /\ pc[t] = "dc_init_memprof"
  /\ ~Memprof_bad.crash
  /\ CoreStep_dc_init_memprof(t, TRUE)
  /\ LET s == S(t)
         c == IF parentOf[t] # NoThr /\ S(parentOf[t]) # NoSlot
                THEN Memprof_tab[Memprof_DK(S(parentOf[t]))].cfg ELSE Memprof_NONE
     IN /\ Memprof_tab' = [Memprof_tab EXCEPT ![Memprof_DK(s)] = [Memprof_EmptyTab EXCEPT !.cfg = c],
                                              ![Memprof_TK(s)] = [Memprof_EmptyTab EXCEPT !.cfg = c]]
        /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = <<>>]
        /\ Memprof_susp' = [Memprof_susp EXCEPT ![s] = FALSE]
        /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] = FALSE]
        /\ Memprof_opend' = [Memprof_opend EXCEPT ![s] = FALSE]
        \* the trigger is computed when the minor heap is set up
        \* (domain.c:944 -> :622); merged here
        /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = Memprof_Sampling(c)]
        /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "none"]
        /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "idle"]
        /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "none"]
        /\ Memprof_loc' = [Memprof_loc EXCEPT ![s] = Memprof_LocInit]
        /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "idle"]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_gorph, Memprof_bar,
                 Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* FAULT (§3.3 malloc failure) in caml_memprof_new_domain. The code's
\* failure path (domain_create returns NULL, memprof.c:1329-1331 / thread_create
\* :1244-1246; domain.c:907-908 goto init_memprof_failure) is dead: both
\* allocations use the raising caml_stat_alloc (:1328, :1243). Out_of_memory
\* is raised on the new domain's C thread, which has no handler;
\* caml_fatal_uncaught_exception calls caml_memprof_update_suspended (:1390)
\* on the NULL Caml_state->memprof and the process dies with SIGSEGV (MI-3,
\* reproduced). Modelled as the code behaves: the thread never leaves
\* dc_init_memprof and the ghost records the crash (the process is gone: the
\* other threads' later steps are an over-approximation).
Memprof_FaultNewDomain(t) ==
  /\ pc[t] = "dc_init_memprof" /\ Runnable(t)
  /\ ~Memprof_bad.crash
  /\ Memprof_bad' = [Memprof_bad EXCEPT !.crash = TRUE]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_gc, Memprof_bar,
                 Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
  /\ UNCHANGED core_vars

\* domain_destroy (memprof.c:1303-1322) of slot s: orphans_create, then
\* orphans_abandon (:978-995, under orphans_lock), then clear the tables.
\* Allocation failure of orphans_create loses the entries (not modeled).
Memprof_NewO == IF Memprof_FreeO = {} THEN "o1" ELSE CHOOSE o \in Memprof_FreeO : TRUE
\* orphans_create needs a fresh table object when there are entries to orphan
Memprof_CanOrphan(s) ==
  Memprof_FreeO # {}
  \/ Len(Memprof_ClearOffsets(Memprof_tab[Memprof_TK(s)]).ent)
     + Len(Memprof_Evict(Memprof_tab[Memprof_DK(s)]).ent) = 0
Memprof_DomainDestroy(s) ==
    /\ Memprof_CanOrphan(s)
    /\ LET oc == Memprof_OrphansCreate(s, Memprof_tab, Memprof_orph[s], Memprof_NewO) IN
       /\ Memprof_tab' = [oc.tab EXCEPT ![Memprof_DK(s)] = Memprof_EmptyTab,
                                        ![Memprof_TK(s)] = Memprof_EmptyTab]
       /\ Memprof_gorph' = oc.orph \o Memprof_gorph                    \* :990-991
       /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = <<>>]            \* :994
       /\ Memprof_bad' = [Memprof_bad EXCEPT !.xferCfg = @ \/ oc.bad]
    \* domain_destroy writes none of domain->pending, domain->orphans_pending,
    \* thread->suspended, Caml_state->memprof_young_trigger (memprof.c:1303-1322,
    \* MI-memprof-4); caml_memprof_new_domain resets them for the next user
    \* of the slot
    /\ UNCHANGED <<Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig>>
    /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_op, Memprof_rc,
                   Memprof_cb, Memprof_loc, Memprof_gc, Memprof_bar, Memprof_barRel,
                   Memprof_barLeft, Memprof_cyc>>

\* domain.c:1030-1031 (creation failure) caml_memprof_delete_domain
Memprof_caml_memprof_delete_domain_Fail(t) ==
  /\ pc[t] = "dcf_memprof_delete"
  /\ CoreStep_dcf_memprof_delete(t)
  /\ Memprof_DomainDestroy(S(t))

\* domain.c:2389-2392 caml_memprof_delete_domain, after the domain left the
\* STW participant set (domain.c:2348) and released all_domains_lock (:2365)
Memprof_caml_memprof_delete_domain(t) ==
  /\ pc[t] = "t_memprof_delete"
  /\ CoreStep_t_memprof_delete(t)
  /\ Memprof_DomainDestroy(S(t))

(***************************************************************************)
(* Mutator operations (stdlib/gc.ml Memprof -> memprof.c:2215-2345)        *)
(* A thread t runs them with its domain lock, at mact "Memprof".           *)
(***************************************************************************)
Memprof_Idle(t) == pc[t] = "run" /\ mact[t] = "none" /\ Free(t) /\ Memprof_op[S(t)] = "none"
Memprof_In(t, o) == pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_op[S(t)] = o

\* Leave the operation: back to plain OCaml code (or the exception raised).
\* res keeps the run's result (MI-memprof-1): the steps that leave are
\* logged at the return of caml_memprof_run_callbacks_res (:1944) and
\* before caml_get_value_or_raise (:2172), where the C local res is still
\* the result; each operation that runs callbacks starts with res "ok"
\* (caml_result res = Result_unit, :1902, :2021).
Memprof_Leave(t) ==
  /\ Core_SetActFrame(t, "none")
  /\ Memprof_op' = [Memprof_op EXCEPT ![S(t)] = "none"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![S(t)] = [Memprof_LocInit EXCEPT !.res = Memprof_loc[S(t)].res]]

Memprof_NextProf == IF Memprof_status["p1"] = "unused" THEN "p1" ELSE "p2"

\* ---- Gc.Memprof.start: caml_memprof_start (memprof.c:2215-2293) ----
\* :2243-2258 allocate the config block (caml_alloc_shr: no poll), status
\* SAMPLING (lambda > 0; SAMPLING_MIN not modeled); :2261 final attempt to
\* run allocation callbacks
Memprof_caml_memprof_start_Begin(t) ==
  LET s == S(t) IN
  /\ Memprof_Idle(t)
  /\ Memprof_status[Memprof_NextProf] = "unused"
  /\ Memprof_SetStatus(Memprof_NextProf, "sampling")
  /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "st_rc"]
  /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "begin"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].p = Memprof_NextProf, ![s].res = "ok"]
  /\ Core_SetActFrame(t, "Memprof")
  /\ UNCHANGED <<Memprof_ndisc, Memprof_tab, Memprof_orph, Memprof_gorph, Memprof_susp,
                 Memprof_pend, Memprof_opend, Memprof_trig, Memprof_cb, Memprof_gc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* :2263-2290 orphans_create, set the configs, rand_init, set_trigger,
\* orphans_update_pending, set_action_pending_as_needed. Shared by the
\* callback-level start (Memprof_CbStart). Needs a free orphan table object
\* (model bound) when there are entries to orphan.
Memprof_Install(s, p, susp) ==
    /\ Memprof_CanOrphan(s)
    /\ LET oc == Memprof_OrphansCreate(s, Memprof_tab, Memprof_orph[s], Memprof_NewO)
           tb1 == [oc.tab EXCEPT ![Memprof_DK(s)].cfg = p, ![Memprof_TK(s)].cfg = p]  \* :2276-2282
           tt == IF susp THEN tb1[Memprof_TK(s)] ELSE Memprof_Validated(tb1[Memprof_TK(s)])
           act == ~susp /\ Memprof_Sampling(Memprof_Validated(tb1[Memprof_TK(s)]).cfg)
           tb2 == [tb1 EXCEPT ![Memprof_TK(s)] = tt]
           up == Memprof_UpdPending(tb2, oc.orph)                                       \* :2289
       IN /\ Memprof_tab' = up.tab
          /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = up.orph]
          /\ Memprof_opend' = [Memprof_opend EXCEPT ![s] = up.opend]
          /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = act]                           \* :2287
          /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] =
                                Memprof_PendAsNeeded(s, up.tab, up.opend, susp)]        \* :2290
          /\ Memprof_bad' = [Memprof_bad EXCEPT !.xferCfg = @ \/ oc.bad,
                                               !.cfgNone = IF act /\ p = Memprof_NONE THEN @ \cup {"trig"} ELSE @]

Memprof_caml_memprof_start_Install(t) ==
  /\ Memprof_In(t, "st_install")
  /\ Memprof_Install(S(t), Memprof_loc[S(t)].p, Memprof_susp[S(t)])
  /\ Memprof_Leave(t)
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_gorph, Memprof_susp,
                 Memprof_rc, Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc>>

\* ---- Gc.Memprof.stop: caml_memprof_stop (memprof.c:2303-2322) ----
Memprof_caml_memprof_stop_Begin(t) ==
  LET s == S(t) IN
  /\ Memprof_Idle(t)
  /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sp_rc"]          \* :2306 run callbacks first
  /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "begin"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].res = "ok"]
  /\ Core_SetActFrame(t, "Memprof")
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* :2312-2315 thread_config (validated_config: Status load) and the
\* Sampling test (Status load); not sampling -> Failure
Memprof_caml_memprof_stop_Read(t) ==
  LET s == S(t)
      tv == Memprof_Validated(Memprof_tab[Memprof_TK(s)])
  IN /\ Memprof_In(t, "sp_read")
     /\ Memprof_tab' = [Memprof_tab EXCEPT ![Memprof_TK(s)] = tv]
     /\ IF Memprof_Sampling(tv.cfg)
          THEN /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sp_store"]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cfg = tv.cfg]
               /\ UNCHANGED core_vars
          ELSE Memprof_Leave(t)                                 \* :2314 caml_failwith
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_rc,
                    Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc,
                    Memprof_bad>>

\* :2316 Set_status(config, STOPPED) (plain store, no re-check: D-25);
\* :2318-2319 caml_memprof_set_trigger, caml_reset_young_limit
Memprof_caml_memprof_stop_Store(t) ==
  LET s == S(t) IN
  /\ Memprof_In(t, "sp_store")
  /\ Memprof_SetStatus(Memprof_loc[s].cfg, "stopped")
  \* the trigger is computed after the store: thread table not sampling
  \* unless another start intervened (impossible: same thread)
  /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = FALSE]
  /\ Memprof_Leave(t)
  /\ UNCHANGED <<Memprof_ndisc, Memprof_tab, Memprof_orph, Memprof_gorph, Memprof_susp,
                 Memprof_pend, Memprof_opend, Memprof_rc, Memprof_cb, Memprof_gc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* ---- Gc.Memprof.discard: caml_memprof_discard (memprof.c:2324-2345) ----
\* Any domain may discard any profile it holds. :2326 Status load; only the
\* STOPPED case continues (the others raise Failure without a state change)
Memprof_caml_memprof_discard_Read(t, p) ==
  LET s == S(t) IN
  /\ Memprof_Idle(t)
  /\ Memprof_status[p] = "stopped"
  /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "dc_store"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].p = p]
  /\ Core_SetActFrame(t, "Memprof")
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_rc, Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* :2342 Set_status(config, DISCARDED)
Memprof_caml_memprof_discard_Store(t) ==
  LET s == S(t) p == Memprof_loc[s].p IN
  /\ Memprof_In(t, "dc_store")
  /\ Memprof_SetStatus(p, "discarded")
  /\ Memprof_ndisc' = [Memprof_ndisc EXCEPT ![p] = IF @ < 3 THEN @ + 1 ELSE @]
  /\ Memprof_Leave(t)
  /\ UNCHANGED <<Memprof_tab, Memprof_orph, Memprof_gorph, Memprof_susp, Memprof_pend,
                 Memprof_opend, Memprof_trig, Memprof_rc, Memprof_cb, Memprof_gc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* ---- pending actions at a poll point: signals.c:368-369 ----
Memprof_caml_memprof_run_callbacks_Begin(t) ==
  LET s == S(t) IN
  /\ Memprof_Idle(t)
  /\ Memprof_pend[s] /\ ~Memprof_susp[s]
  /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "rc"]
  /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "begin"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].res = "ok"]
  /\ Core_SetActFrame(t, "Memprof")
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* ---- caml_memprof_sample_block (memprof.c:1994-2006): an allocation by
\* the runtime (major heap, C, unmarshalling). actually_sampling (validates
\* the thread table); rand_binom (reads domain config :1155/:1193);
\* maybe_track_block: capture_callstack_no_GC (:1681 reads domain config),
\* new_entry in the thread table, set_action_pending_as_needed. One step.
Memprof_caml_memprof_sample_block(t, young) ==
  LET s == S(t)
      tt == Memprof_Validated(Memprof_tab[Memprof_TK(s)])
      dt == Memprof_tab[Memprof_DK(s)]
      full == Memprof_Entries(s) >= Memprof_MaxEntries      \* new_entry -> Invalid_index
      tt2 == IF full THEN tt
             ELSE [Memprof_Ensure(tt, 1) EXCEPT !.ent =
                     Append(tt.ent, Memprof_NewEntry(IF young THEN "young" ELSE "old"))]
      tb == [Memprof_tab EXCEPT ![Memprof_TK(s)] = tt2]
  IN /\ Memprof_Idle(t)
     /\ ~Memprof_susp[s] /\ Memprof_Sampling(tt.cfg)
     /\ Memprof_tab' = tb
     /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] =
                           Memprof_PendAsNeeded(s, tb, Memprof_opend[s], FALSE)]
     /\ Memprof_bad' = [Memprof_bad EXCEPT !.cfgNone =
                          IF dt.cfg = Memprof_NONE THEN @ \cup {"sb"} ELSE @]
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_opend, Memprof_trig, Memprof_op, Memprof_rc,
                    Memprof_cb, Memprof_loc, Memprof_gc, Memprof_bar, Memprof_barRel,
                    Memprof_barLeft, Memprof_cyc>>
     /\ UNCHANGED core_vars

(***************************************************************************)
(* caml_memprof_sample_young (memprof.c:2012-2175), entered from           *)
(* caml_alloc_small_dispatch (minor_gc.c:1084-1087) when an allocation     *)
(* from OCaml crosses the memprof trigger.                                 *)
(***************************************************************************)
\* :2016-2065 config := thread table config (rooted, not validated); debug
\* CAMLassert(actually_sampling) :2028; undo the allocation; update_suspended
\* (true) -> set_trigger sees a suspended thread: trigger reset.
\* [n]: the number of blocks of the combined allocation (argument allocs,
\* memprof.c:2013; 1..Memprof_SubAllocs, MI-memprof-3).
Memprof_caml_memprof_sample_young_Enter(t, n) ==
  LET s == S(t) IN
  /\ Memprof_Idle(t)
  /\ Memprof_trig[s]
  /\ n \in 1..Memprof_SubAllocs
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cfg = Memprof_tab[Memprof_TK(s)].cfg,
                                        ![s].sub = n, ![s].res = "ok"]
  /\ Memprof_bad' = [Memprof_bad EXCEPT !.assertSampling =
                       @ \/ ~Memprof_ActSampling(s, Memprof_tab[Memprof_TK(s)])]
  /\ Memprof_susp' = [Memprof_susp EXCEPT ![s] = TRUE]          \* :2065 -> :1377
  /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = FALSE]         \* :1382 -> :1980
  /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_sub"]
  /\ Core_SetActFrame(t, "Memprof")
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_pend, Memprof_opend, Memprof_rc, Memprof_cb,
                 Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>

\* :2072-2087 one sub-allocation (high to low): if sampled, rand_geom
\* (:2083, reads domain->entries.config at :1193/:1155) and
\* capture_callstack_GC (:1709-1710 Callstack_size(domain->entries.config)),
\* which then allocates (:1714, a poll point: state "sy_alloc").
Memprof_caml_memprof_sample_young_Sub(t, sampled) ==
  LET s == S(t) l == Memprof_loc[s] IN
  /\ Memprof_In(t, "sy_sub")
  /\ l.sub > 0
  /\ IF sampled
       THEN /\ Memprof_bad' = [Memprof_bad EXCEPT !.cfgNone =
                                 IF Memprof_tab[Memprof_DK(s)].cfg = Memprof_NONE
                                   THEN @ \cup {"sy"} ELSE @]
            /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_alloc"]
            /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].sub = l.sub - 1]
            /\ UNCHANGED Memprof_rc
       ELSE /\ UNCHANGED Memprof_bad
            /\ IF l.sub = 1
                 \* :2107 run the callbacks of the thread table
                 THEN /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_rc"]
                      /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "loop"]
                      /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].sub = 0,
                                           ![s].tab = Memprof_TK(s), ![s].ph = "sy"]
                 ELSE /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].sub = l.sub - 1]
                      /\ UNCHANGED <<Memprof_op, Memprof_rc>>
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
  /\ UNCHANGED core_vars

\* :2088-2095 after caml_alloc returned: new_entry(offset) in the thread table
Memprof_caml_memprof_sample_young_NewEntry(t) ==
  LET s == S(t) l == Memprof_loc[s]
      tt == Memprof_tab[Memprof_TK(s)]
      full == Memprof_Entries(s) >= Memprof_MaxEntries
      tt2 == IF full THEN tt
             ELSE [Memprof_Ensure(tt, 1) EXCEPT !.ent = Append(tt.ent, Memprof_NewEntry("off"))]
  IN /\ Memprof_In(t, "sy_alloc")
     /\ Memprof_tab' = [Memprof_tab EXCEPT ![Memprof_TK(s)] = tt2]
     /\ IF l.sub = 0
          THEN /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_rc"]
               /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "loop"]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].tab = Memprof_TK(s), ![s].ph = "sy"]
          ELSE /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_sub"]
               /\ UNCHANGED <<Memprof_rc, Memprof_loc>>
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_cb,
                    Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
     /\ UNCHANGED core_vars

\* :2115-2172 after the callbacks: restarted / cancelled; make room (the
\* caml_poll_gc_work loop :2126-2129 is not modeled); fix offsets and
\* transfer to the domain table, or clear offsets; update_suspended(false)
\* (:2170 -> :1377-1383: set_action_pending_as_needed, set_trigger, which
\* validates the thread table and reads domain->entries.config); raise.
Memprof_caml_memprof_sample_young_Post(t) ==
  LET s == S(t) l == Memprof_loc[s]
      cancelled == l.res = "exn"
      tt0 == Memprof_tab[Memprof_TK(s)]
      fixed == [tt0 EXCEPT !.ent = [i \in DOMAIN tt0.ent |->
                   IF tt0.ent[i].blk = "off" THEN [tt0.ent[i] EXCEPT !.blk = "young"]
                   ELSE tt0.ent[i]]]                                       \* :2154-2161
      x == Memprof_Transfer(fixed, Memprof_tab[Memprof_DK(s)])            \* :2166
      tb1 == IF cancelled
               THEN [Memprof_tab EXCEPT ![Memprof_TK(s)] = Memprof_ClearOffsets(tt0)]  \* :2152
               ELSE [Memprof_tab EXCEPT ![Memprof_TK(s)] = x[1], ![Memprof_DK(s)] = x[2]]
      xbad == ~cancelled /\ x[3]
      \* update_suspended(false)
      tt == tb1[Memprof_TK(s)]
      act == Memprof_Sampling(Memprof_Validated(tt).cfg)
      tb2 == [tb1 EXCEPT ![Memprof_TK(s)] = Memprof_Validated(tt)]
  IN /\ Memprof_In(t, "sy_post")
     /\ Memprof_tab' = tb2
     /\ Memprof_susp' = [Memprof_susp EXCEPT ![s] = FALSE]
     /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] =
                           Memprof_PendAsNeeded(s, tb1, Memprof_opend[s], FALSE)]
     /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = act]
     /\ Memprof_bad' = [Memprof_bad EXCEPT !.xferCfg = @ \/ xbad,
                          !.cfgNone = IF act /\ tb2[Memprof_DK(s)].cfg = Memprof_NONE
                                       THEN @ \cup {"trig"} ELSE @]
     /\ Memprof_Leave(t)
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_opend, Memprof_rc, Memprof_cb, Memprof_gc, Memprof_bar,
                    Memprof_barRel, Memprof_barLeft, Memprof_cyc>>

(***************************************************************************)
(* caml_memprof_run_callbacks_res (memprof.c:1897-1945) and                *)
(* entries_run_callbacks_res (:1840-1888)                                   *)
(***************************************************************************)
\* Return from the run to the operation that called it
Memprof_RcReturn(t, res) ==
  LET s == S(t) o == Memprof_op[s]
      next == CASE o = "st_rc" -> IF res = "exn" THEN "none" ELSE "st_install"
                [] o = "sp_rc" -> IF res = "exn" THEN "none" ELSE "sp_read"
                [] OTHER -> "none"
  IN /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "idle"]
     /\ IF next = "none"
          THEN /\ Memprof_Leave(t)
          ELSE /\ Memprof_op' = [Memprof_op EXCEPT ![s] = next]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].res = "ok", ![s].tab = Memprof_NoKey,
                                    ![s].ph = "-", ![s].i = 0, ![s].cbk = "-"]
               /\ UNCHANGED core_vars

\* :1904 return at once if suspended (inside a callback) or nothing pending;
\* else :1906 orphans_adopt (orphans_lock), :1907 update_suspended(true)
Memprof_caml_memprof_run_callbacks_Enter(t) ==
  LET s == S(t) IN
  /\ pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_rc[s] = "begin"
  /\ IF Memprof_susp[s] \/ ~Memprof_pend[s]
       THEN /\ Memprof_RcReturn(t, "ok")
            /\ UNCHANGED <<Memprof_orph, Memprof_gorph, Memprof_susp, Memprof_trig>>
       ELSE /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = @ \o Memprof_gorph]   \* :1010-1015
            /\ Memprof_gorph' = <<>>
            /\ Memprof_susp' = [Memprof_susp EXCEPT ![s] = TRUE]
            /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = FALSE]
            /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "loop"]
            /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].tab = Memprof_DK(s), ![s].ph = "dom"]
            /\ UNCHANGED <<Memprof_op, core_vars>>
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_pend,
                 Memprof_opend, Memprof_cb, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc, Memprof_bad>>

\* The loop of entries_run_callbacks_res is done for table loc.tab: evict
\* (:1886) and go on: domain -> thread (:1914) -> transfer (:1922) ->
\* orphans (:1925-1939) -> end; or back to sample_young (:2107).
Memprof_RcNextTable(t, tb) ==
  LET s == S(t) l == Memprof_loc[s]
      oidx == IF l.ph \in {"orph", "orl"}
                THEN CHOOSE j \in DOMAIN Memprof_orph[s] : Memprof_orph[s][j] = l.tab[2]
                ELSE 0
  IN CASE l.ph = "dom" ->
            /\ Memprof_tab' = tb
            /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].tab = Memprof_TK(s), ![s].ph = "thr"]
            /\ UNCHANGED <<Memprof_rc, Memprof_op, Memprof_bad, core_vars>>
       [] l.ph = "thr" ->
            LET x == Memprof_Transfer(tb[Memprof_TK(s)], tb[Memprof_DK(s)])
                tb2 == [tb EXCEPT ![Memprof_TK(s)] = x[1], ![Memprof_DK(s)] = x[2]]
            IN /\ Memprof_tab' = tb2
               /\ Memprof_bad' = [Memprof_bad EXCEPT !.xferCfg = @ \/ x[3]]
               /\ IF Memprof_orph[s] = <<>>
                    THEN /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "end"]
                         /\ UNCHANGED Memprof_loc
                    ELSE /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].tab = Memprof_OK(Memprof_orph[s][1]),
                                                               ![s].ph = "orph"]
                         /\ UNCHANGED Memprof_rc
               /\ UNCHANGED <<Memprof_op, core_vars>>
       [] l.ph \in {"orph", "orl"} ->
            /\ Memprof_tab' = tb
            /\ IF oidx = 0 \/ oidx = Len(Memprof_orph[s])
                 THEN /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "end"]
                      /\ UNCHANGED Memprof_loc
                 ELSE /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].tab = Memprof_OK(Memprof_orph[s][oidx + 1]),
                                                            ![s].ph = "orph"]
                      /\ UNCHANGED Memprof_rc
            /\ UNCHANGED <<Memprof_op, Memprof_bad, core_vars>>
       [] OTHER ->   \* "sy": back in sample_young with no exception
            /\ Memprof_tab' = tb
            /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "idle"]
            /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_post"]
            /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].res = "ok"]
            /\ UNCHANGED <<Memprof_bad, core_vars>>

\* One iteration of the while loop :1846-1885 on table es = loc.tab: the
\* loop test active < size (:1846), validated_config (:1850, Status load),
\* skip (++active) entries with nothing to run, select the entry at
\* es->active. For an orphan table (ph "orph") the first step is the
\* pre-check of :1928 (validated_config, active < size): when it fails the
\* table is skipped without the loop's eviction.
Memprof_entries_run_callbacks_Step(t) ==
  LET s == S(t) l == Memprof_loc[s]
      K == l.tab
      tb0 == Memprof_tab[K]
      pre == l.ph = "orph"
      tbv == Memprof_Validated(tb0)
      tb == IF ~pre /\ ~Memprof_Active(tb0) THEN tb0 ELSE tbv
      stop == IF pre THEN tbv.cfg = Memprof_NONE \/ ~Memprof_Active(tbv)
              ELSE ~Memprof_Active(tb0) \/ tbv.cfg = Memprof_NONE
      phx == IF pre THEN "orl" ELSE l.ph
  IN /\ pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_rc[s] = "loop"
     /\ IF stop
          THEN \* :1928 skip (no eviction) / :1851 break / :1846 loop ends, :1886 evict
               Memprof_RcNextTable(t, [Memprof_tab EXCEPT ![K] = IF pre THEN tbv ELSE Memprof_Evict(tb)])
          ELSE IF ~Memprof_HasPend(tb)
          THEN \* the loop skips to the end (active = size), :1886 evict
               Memprof_RcNextTable(t, [Memprof_tab EXCEPT ![K] =
                                         Memprof_Evict([tb EXCEPT !.act = Len(tb.ent) + 1])])
          ELSE LET i == Memprof_FirstPend(tb) e == tb.ent[i]
                   tbi == [tb EXCEPT !.act = i] IN
               CASE "A" \notin e.cbs ->
                      IF Memprof_Sampling(tb.cfg)
                        \* :1860-1861 run_alloc_callback_res: e and i taken, then
                        \* caml_alloc_small (:1811) may run a GC (poll point)
                        THEN /\ Memprof_tab' = [Memprof_tab EXCEPT ![K] = tbi]
                             /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "ra_alloc"]
                             /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].i = i, ![s].ph = phx]
                             /\ UNCHANGED <<Memprof_op, Memprof_cb, Memprof_bad, core_vars>>
                        \* :1863-1866 sampling stopped: drop this entry
                        ELSE /\ Memprof_tab' = [Memprof_tab EXCEPT ![K] =
                                                  [tbi EXCEPT !.ent[i] = Memprof_Del(e)]]
                             /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].ph = phx]
                             /\ UNCHANGED <<Memprof_rc, Memprof_op, Memprof_cb,
                                            Memprof_bad, core_vars>>
                 \* :1867-1871 promote / :1873-1879 dealloc: run_callback_res
                 \* :1742-1748 runner, callback mask, release user_data
                 [] OTHER ->
                      LET k == IF e.prom /\ "P" \notin e.cbs THEN "P" ELSE "D" IN
                      /\ Memprof_tab' = [Memprof_tab EXCEPT ![K] =
                           [tbi EXCEPT !.ent[i] = [e EXCEPT !.run = TRUE, !.cbs = @ \cup {k}]]]
                      /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "cb"]
                      /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "body"]
                      /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cbk = k, ![s].ph = phx]
                      /\ UNCHANGED <<Memprof_op, Memprof_bad, core_vars>>
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_gc,
                    Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
     /\ (Memprof_rc'[s] # "cb" => Memprof_cb' = Memprof_cb)

\* run_alloc_callback_res after its allocations (:1811-1833): the entry
\* pointer and index taken before the allocation are used: fields read,
\* Alloc_minor(es->config) (:1832), then run_callback_res(es, i) (:1736-1748).
\* An index past the (possibly compacted) table is undefined behaviour: the
\* ghost records it and the model abandons the entry.
Memprof_run_alloc_callback_Call(t) ==
  LET s == S(t) l == Memprof_loc[s]
      K == l.tab tb == Memprof_tab[K] i == l.i
      inSize == i <= Len(tb.ent)
  IN /\ pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_rc[s] = "ra_alloc"
     /\ Memprof_bad' = [Memprof_bad EXCEPT !.idxSize = IF ~inSize THEN @ \cup {"ra"} ELSE @,
                                          !.idxCap = IF i > tb.cap THEN @ \cup {"ra"} ELSE @,
                                          !.cfgNone = IF tb.cfg = Memprof_NONE
                                                        THEN @ \cup {"ra"} ELSE @]
     /\ IF inSize /\ ~tb.ent[i].run
          THEN /\ Memprof_tab' = [Memprof_tab EXCEPT ![K].ent[i] =
                                   [tb.ent[i] EXCEPT !.run = TRUE, !.cbs = @ \cup {"A"}]]
               /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "cb"]
               /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "body"]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cbk = "A", ![s].i = 0]
          ELSE /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "loop"]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].i = 0]
               /\ UNCHANGED <<Memprof_tab, Memprof_cb>>
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_op,
                    Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
     /\ UNCHANGED core_vars

\* :1941-1944 end: orphans_update_pending, update_suspended(false)
\* (set_action_pending_as_needed, set_trigger), return res
Memprof_caml_memprof_run_callbacks_End(t) ==
  LET s == S(t)
      up == Memprof_UpdPending(Memprof_tab, Memprof_orph[s])
      tt == up.tab[Memprof_TK(s)]
      act == Memprof_Sampling(Memprof_Validated(tt).cfg)
      tb == [up.tab EXCEPT ![Memprof_TK(s)] = Memprof_Validated(tt)]
  IN /\ pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_rc[s] = "end"
     /\ Memprof_tab' = tb
     /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = up.orph]
     /\ Memprof_opend' = [Memprof_opend EXCEPT ![s] = up.opend]
     /\ Memprof_susp' = [Memprof_susp EXCEPT ![s] = FALSE]
     /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] = Memprof_PendAsNeeded(s, up.tab, up.opend, FALSE)]
     /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = act]
     /\ Memprof_bad' = [Memprof_bad EXCEPT !.cfgNone =
                          IF act /\ tb[Memprof_DK(s)].cfg = Memprof_NONE THEN @ \cup {"trig"} ELSE @]
     /\ Memprof_RcReturn(t, Memprof_loc[s].res)
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_gorph, Memprof_cb,
                    Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>

(***************************************************************************)
(* The OCaml callback (caml_callback_res, memprof.c:1750). Its body is     *)
(* arbitrary OCaml code: it may poll (and so take part in an STW section),  *)
(* call Gc.Memprof.stop / discard / start (memprof.c:306-307), and return  *)
(* Some/None or raise.                                                     *)
(***************************************************************************)
Memprof_InCb(t, c) ==
  pc[t] = "run" /\ mact[t] = "Memprof" /\ Free(t) /\ Memprof_rc[S(t)] = "cb"
  /\ Memprof_cb[S(t)] = c

\* Gc.Memprof.stop in the callback: run_callbacks returns at once (suspended),
\* :2312-2315 thread_config + Sampling (Status loads)
Memprof_CbStop_Read(t) ==
  LET s == S(t) tv == Memprof_Validated(Memprof_tab[Memprof_TK(s)]) IN
  /\ Memprof_InCb(t, "body")
  /\ Memprof_tab' = [Memprof_tab EXCEPT ![Memprof_TK(s)] = tv]
  /\ IF Memprof_Sampling(tv.cfg)
       THEN /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "stop2"]
            /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].ccfg = tv.cfg]
       ELSE UNCHANGED <<Memprof_cb, Memprof_loc>>    \* Failure inside the callback
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                 Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_op,
                 Memprof_rc, Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc,
                 Memprof_bad>>
  /\ UNCHANGED core_vars

\* :2316 Set_status STOPPED; :2318 set_trigger (suspended: not sampling)
Memprof_CbStop_Store(t) ==
  LET s == S(t) IN
  /\ Memprof_InCb(t, "stop2")
  /\ Memprof_SetStatus(Memprof_loc[s].ccfg, "stopped")
  /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = FALSE]
  /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "body"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].ccfg = Memprof_NONE]
  /\ UNCHANGED <<Memprof_ndisc, Memprof_tab, Memprof_orph, Memprof_gorph, Memprof_susp,
                 Memprof_pend, Memprof_opend, Memprof_op, Memprof_rc, Memprof_gc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
  /\ UNCHANGED core_vars

\* Gc.Memprof.discard p in the callback: :2326 Status load
Memprof_CbDiscard_Read(t, p) ==
  LET s == S(t) IN
  /\ Memprof_InCb(t, "body")
  /\ Memprof_status[p] = "stopped"
  /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "disc2"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cp = p]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_op, Memprof_rc, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc, Memprof_bad>>
  /\ UNCHANGED core_vars

\* :2342 Set_status DISCARDED
Memprof_CbDiscard_Store(t) ==
  LET s == S(t) p == Memprof_loc[s].cp IN
  /\ Memprof_InCb(t, "disc2")
  /\ Memprof_SetStatus(p, "discarded")
  /\ Memprof_ndisc' = [Memprof_ndisc EXCEPT ![p] = IF @ < 3 THEN @ + 1 ELSE @]
  /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "body"]
  /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cp = Memprof_NONE]
  /\ UNCHANGED <<Memprof_tab, Memprof_orph, Memprof_gorph, Memprof_susp, Memprof_pend,
                 Memprof_opend, Memprof_trig, Memprof_op, Memprof_rc, Memprof_gc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
  /\ UNCHANGED core_vars

\* Gc.Memprof.start in the callback (:2215-2293, run_callbacks returns at
\* once): the running entry moves to the new orphan table (:864-870).
Memprof_CbStart(t) ==
  LET s == S(t) p == Memprof_NextProf IN
  /\ Memprof_InCb(t, "body")
  /\ Memprof_status[p] = "unused"
  /\ Memprof_SetStatus(p, "sampling")
  /\ Memprof_Install(s, p, TRUE)
  /\ UNCHANGED <<Memprof_ndisc, Memprof_gorph, Memprof_susp, Memprof_op, Memprof_rc,
                 Memprof_cb, Memprof_loc, Memprof_gc, Memprof_bar, Memprof_barRel,
                 Memprof_barLeft, Memprof_cyc>>
  /\ UNCHANGED core_vars

\* The callback returns (r = "some"/"none") or raises (r = "raise", a fault):
\* run_callback_res :1752-1799.
Memprof_run_callback_Return(t, r) ==
  LET s == S(t) l == Memprof_loc[s]
      K == Memprof_RunKey(s)                                 \* :1755 thread->running_table
      tb0 == Memprof_tab[K]
      i == Memprof_RunIdx(tb0)                               \* :1757 thread->running_index
      tb1 == [tb0 EXCEPT !.ent[i].run = FALSE]               \* :1763 e->runner = NULL
      tb2 == Memprof_Validated(tb1)                          \* :1766 validated_config
      exn == r = "raise"
      none == r = "none" \/ l.cbk = "D"                      \* dealloc returns unit
      del == tb2.cfg # Memprof_NONE \/ exn                   \* :1769-1771 early return
      delete == del /\ (exn \/ none)                         \* :1773-1777 entry_delete(es, i)
      e2 == tb2.ent[i]
      tb3 == IF delete /\ i <= Len(tb2.ent)
               THEN [tb2 EXCEPT !.ent[i] = Memprof_Del(tb2.ent[i])]
             ELSE IF del /\ ~exn /\ ~none /\ i < tb2.act               \* :1793-1796 Some
                     /\ (e2.deal \/ (e2.prom /\ l.cbk # "P"))
               THEN [tb2 EXCEPT !.act = i]
             ELSE tb2
      tabA == [Memprof_tab EXCEPT ![K] = tb3]
      \* exception: break out of the loop (:1862/:1872/:1880), evict es (:1886)
      tabB == IF exn THEN [tabA EXCEPT ![l.tab] = Memprof_Evict(tabA[l.tab])] ELSE tabA
  IN /\ Memprof_InCb(t, "body")
     /\ K # Memprof_NoKey
     /\ r = "some" => l.cbk \in {"A", "P"}
     /\ Memprof_tab' = tabB
     /\ Memprof_bad' = [Memprof_bad EXCEPT
                          !.idxSize = IF delete /\ i > Len(tb2.ent) THEN @ \cup {"rcr"} ELSE @,
                          !.idxCap = IF delete /\ i > tb2.cap THEN @ \cup {"rcr"} ELSE @]
     /\ Memprof_cb' = [Memprof_cb EXCEPT ![s] = "none"]
     /\ IF ~exn
          THEN /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "loop"]
               /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cbk = "-"]
               /\ UNCHANGED Memprof_op
          ELSE IF l.ph = "sy"
                 THEN /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "idle"]
                      /\ Memprof_op' = [Memprof_op EXCEPT ![s] = "sy_post"]
                      /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cbk = "-", ![s].res = "exn"]
                 ELSE /\ Memprof_rc' = [Memprof_rc EXCEPT ![s] = "end"]       \* :1911/:1915/:1931 goto end
                      /\ Memprof_loc' = [Memprof_loc EXCEPT ![s].cbk = "-", ![s].res = "exn"]
                      /\ UNCHANGED Memprof_op
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig, Memprof_gc,
                    Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
     /\ UNCHANGED core_vars

\* Poll points inside memprof operations: OCaml callback code, the
\* allocations in run_alloc_callback_res (:1811, :1822; minor_gc.c:1066-1069
\* caml_handle_gc_interrupt) and in capture_callstack_GC (:1714).
Memprof_Poll(t) ==
  LET s == S(t) IN
  /\ pc[t] = "run" /\ mact[t] = "Memprof"
  /\ \/ Memprof_rc[s] = "cb" /\ Memprof_cb[s] = "body"
     \/ Memprof_rc[s] = "ra_alloc"
     \/ Memprof_op[s] = "sy_alloc"
  /\ Core_PollFrame(t)
  /\ UNCHANGED Memprof_vars

(***************************************************************************)
(* GC hooks: callback duties "minor" and "finish_cycle" of a participant s *)
(***************************************************************************)
Memprof_InDuty(s, g) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ "Memprof" \in cbTodo[s]
  /\ stwKind \in {"minor", "finish_cycle"}
  /\ Memprof_gc[s] = g

\* Apply [f] to every table of slot s (after adopting) whose validated config
\* is not NONE (entries_apply_actions :1418-1435, domain_apply_actions :1442-1457)
Memprof_ApplyAll(s, ol, f(_)) ==
  [K \in Memprof_TabKeys |->
     IF K \in {Memprof_DK(s), Memprof_TK(s)} \/ (K[1] = "o" /\ \E j \in DOMAIN ol : ol[j] = K[2])
       THEN LET v == Memprof_Validated(Memprof_tab[K]) IN
            IF v.cfg = Memprof_NONE THEN v ELSE f(v)
       ELSE Memprof_tab[K]]

Memprof_Id(tb) == tb

\* minor_gc.c:667 caml_memprof_scan_roots (memprof.c:1492-1507): orphans_adopt
\* (orphans_lock), validate every table, scan (no table change). The first
\* hook of a minor collection's duty.
Memprof_ScanTables(s) ==
  LET ol == Memprof_orph[s] \o Memprof_gorph IN
  /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = ol]
  /\ Memprof_gorph' = <<>>
  /\ Memprof_tab' = Memprof_ApplyAll(s, ol, Memprof_Id)

Memprof_caml_memprof_scan_roots(s) ==
  /\ Memprof_InDuty(s, "idle")
  /\ Memprof_ScanTables(s)
  /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "trig"]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_susp, Memprof_pend,
                 Memprof_opend, Memprof_trig, Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc,
                 Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
  /\ UNCHANGED core_vars

\* The same hook called by root marking, caml_mark_roots_stw (major_gc.c:1893,
\* branch :3016), from a minor collection that has mark_requested
\* (minor_gc.c:947-948, branch :1781-1782) right after
\* caml_memprof_after_minor_gc, and by compaction (shared_heap.c:1502) at the
\* cycle end (MI-cross-1). Not a step of the duty: the GC-hook label is
\* unchanged. In a minor section the duty already ended; in a finish_cycle
\* section it comes after the first minor collection (gc "major") or, for
\* compaction, after the cycle end's minor collection (duty ended).
Memprof_caml_memprof_scan_roots_Mark(s) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ stwKind \in ScanKinds
  /\ \/ "Memprof" \in cbTodo[s] /\ Memprof_gc[s] = "major" /\ ~Memprof_cyc[s]
     \/ "Memprof" \notin cbTodo[s] /\ Memprof_gc[s] = "idle"
  /\ Memprof_ScanTables(s)
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_susp, Memprof_pend,
                 Memprof_opend, Memprof_trig, Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc,
                 Memprof_gc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc,
                 Memprof_bad>>
  /\ UNCHANGED core_vars

\* minor_gc.c:729 caml_memprof_set_trigger before the end barrier
Memprof_minor_set_trigger(s) ==
  LET tt == Memprof_tab[Memprof_TK(s)]
      act == Memprof_ActSampling(s, tt)
  IN /\ Memprof_InDuty(s, "trig")
     /\ Memprof_trig' = [Memprof_trig EXCEPT ![s] = act]
     /\ Memprof_tab' = [Memprof_tab EXCEPT ![Memprof_TK(s)] = Memprof_TrigTab(s, tt)]
     /\ Memprof_bad' = [Memprof_bad EXCEPT !.cfgNone =
                          IF act /\ Memprof_tab[Memprof_DK(s)].cfg = Memprof_NONE
                            THEN @ \cup {"trig"} ELSE @]
     /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = IF Cardinality(stwParticipants) > 1
                                                  THEN "bar" ELSE "after"]
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_orph, Memprof_gorph,
                    Memprof_susp, Memprof_pend, Memprof_opend, Memprof_op, Memprof_rc,
                    Memprof_cb, Memprof_loc, Memprof_bar, Memprof_barRel, Memprof_barLeft, Memprof_cyc>>
     /\ UNCHANGED core_vars

\* minor_gc.c:741-747 arrive at minor_gc_end_barrier; the last releases it.
\* After arriving, other domains may run mutator code (:748-749).
Memprof_minor_barrier_arrive(s) ==
  LET arr == Memprof_bar \cup {s} IN
  /\ Memprof_InDuty(s, "bar")
  /\ Memprof_bar' = arr
  /\ Memprof_barRel' = (Memprof_barRel \/ arr = stwParticipants)
  /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "barwait"]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_barLeft, Memprof_cyc, Memprof_bad>>
  /\ UNCHANGED core_vars

\* minor_gc.c (caml_empty_minor_heap_promote tail) leave the barrier; the
\* last one to leave resets it (stands for caml_plat_barrier_reset at :908)
Memprof_minor_barrier_leave(s) ==
  LET left == Memprof_barLeft \cup {s}
      done == left = stwParticipants
  IN /\ Memprof_InDuty(s, "barwait") /\ Memprof_barRel
     /\ Memprof_barLeft' = IF done THEN {} ELSE left
     /\ Memprof_bar' = IF done THEN {} ELSE Memprof_bar
     /\ Memprof_barRel' = IF done THEN FALSE ELSE Memprof_barRel
     /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "after"]
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                    Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                    Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_cyc, Memprof_bad>>
     /\ UNCHANGED core_vars

\* Common tail of the after-GC hooks: orphans_update_pending and
\* set_action_pending_as_needed (memprof.c:1558-1559, :1599-1600)
Memprof_AfterTail(s, ol, tb) ==
  LET up == Memprof_UpdPending(tb, ol) IN
  /\ Memprof_tab' = up.tab
  /\ Memprof_orph' = [Memprof_orph EXCEPT ![s] = up.orph]
  /\ Memprof_opend' = [Memprof_opend EXCEPT ![s] = up.opend]
  /\ Memprof_pend' = [Memprof_pend EXCEPT ![s] =
                        Memprof_PendAsNeeded(s, up.tab, up.opend, Memprof_susp[s])]

Memprof_MinorEntry(surv, tb) ==
  [Memprof_Lower(tb, {i \in DOMAIN tb.ent : tb.ent[i].blk = "young"}) EXCEPT !.ent = [i \in DOMAIN tb.ent |->
                 IF tb.ent[i].blk = "young"                       \* :1520
                   THEN IF surv THEN [tb.ent[i] EXCEPT !.blk = "old", !.prom = TRUE]  \* :1521-1524
                        ELSE [tb.ent[i] EXCEPT !.blk = "none", !.deal = TRUE]         \* :1525-1528
                   ELSE tb.ent[i]]]
Memprof_MajorEntry(die, tb) ==
  [Memprof_Lower(tb, {i \in DOMAIN tb.ent : tb.ent[i].blk = "old" /\ die}) EXCEPT !.ent = [i \in DOMAIN tb.ent |->
                 IF tb.ent[i].blk = "old" /\ die                    \* :1570-1576
                   THEN [tb.ent[i] EXCEPT !.blk = "none", !.deal = TRUE]
                   ELSE tb.ent[i]]]

\* minor_gc.c:943 caml_memprof_after_minor_gc (memprof.c:1548-1560), after
\* the end barrier. [surv]: whether this domain's young tracked blocks were
\* promoted or died. Ends the "minor" duty. In a finish_cycle callback the
\* first minor collection (stw_finish_major_cycle's, major_gc.c:2557-2558)
\* continues the duty (gc "major"); the cycle end's own minor collection,
\* after caml_memprof_after_major_gc (major_gc.c:2044-2045, branch :3200),
\* ends it (MI-cross-1).
Memprof_caml_memprof_after_minor_gc(s, surv) ==
  LET ol == Memprof_orph[s] \o Memprof_gorph
      tb == Memprof_ApplyAll(s, ol, LAMBDA x : Memprof_MinorEntry(surv, x))
  IN /\ Memprof_InDuty(s, "after")
     /\ Memprof_gorph' = <<>>
     /\ Memprof_AfterTail(s, ol, tb)
     /\ IF stwKind = "finish_cycle" /\ ~Memprof_cyc[s]
          THEN /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "major"]
               /\ UNCHANGED core_vars
          ELSE /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "idle"]
               /\ Core_CbDutyDone(s, "Memprof")
     /\ Memprof_cyc' = [Memprof_cyc EXCEPT ![s] = FALSE]
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_susp, Memprof_trig,
                    Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_bar,
                    Memprof_barRel, Memprof_barLeft, Memprof_bad>>

\* major_gc.c:2033 caml_memprof_after_major_gc (memprof.c:1589-1601) at the
\* cycle end (stw_try_cycle_all_domains, after can_cycle_all_domains), either
\* after the first minor collection of stw_finish_major_cycle (gc "major") or
\* as the first hook of a stw_try_cycle_all_domains callback (gc "idle"). The
\* cycle end's own minor collection follows (MI-cross-1): the duty goes on.
\* [die]: whether this domain's old tracked blocks were unmarked.
Memprof_caml_memprof_after_major_gc(s, die) ==
  LET ol == Memprof_orph[s] \o Memprof_gorph
      tb == Memprof_ApplyAll(s, ol, LAMBDA x : Memprof_MajorEntry(die, x))
  IN /\ stwKind = "finish_cycle" /\ ~Memprof_cyc[s]
     /\ (Memprof_InDuty(s, "major") \/ Memprof_InDuty(s, "idle"))
     /\ Memprof_gorph' = <<>>
     /\ Memprof_AfterTail(s, ol, tb)
     /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "idle"]
     /\ Memprof_cyc' = [Memprof_cyc EXCEPT ![s] = TRUE]
     /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_susp, Memprof_trig,
                    Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_bar,
                    Memprof_barRel, Memprof_barLeft, Memprof_bad>>
     /\ UNCHANGED core_vars

\* A finish_cycle callback whose major-GC code returned (MajorGC's duty done)
\* without completing a cycle (stw_try_cycle_all_domains with
\* !can_cycle_all_domains, major_gc.c:2022-2024; or stw_finish_major_cycle when
\* the cycle count already moved, :2561) runs no further memprof hook: the duty
\* ends with no code of its own (silent in traces).
Memprof_CycleDutyEnd(s) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ stwKind = "finish_cycle"
  /\ "Memprof" \in cbTodo[s] /\ "MajorGC" \notin cbTodo[s]
  /\ Memprof_gc[s] \in {"idle", "major"}
  \* after caml_memprof_after_major_gc the cycle end's minor collection
  \* always follows (major_gc.c:2044-2045): only after_minor_gc ends the duty
  /\ ~Memprof_cyc[s]
  /\ Core_CbDutyDone(s, "Memprof")
  /\ Memprof_gc' = [Memprof_gc EXCEPT ![s] = "idle"]
  /\ Memprof_cyc' = [Memprof_cyc EXCEPT ![s] = FALSE]
  /\ UNCHANGED <<Memprof_status, Memprof_hi, Memprof_ndisc, Memprof_tab, Memprof_orph,
                 Memprof_gorph, Memprof_susp, Memprof_pend, Memprof_opend, Memprof_trig,
                 Memprof_op, Memprof_rc, Memprof_cb, Memprof_loc, Memprof_bar,
                 Memprof_barRel, Memprof_barLeft, Memprof_bad>>

(***************************************************************************)
(* Next, faults, fairness                                                  *)
(***************************************************************************)
Memprof_ThreadStep(t) ==
  \/ Memprof_caml_memprof_new_domain(t)
  \/ Memprof_caml_memprof_delete_domain_Fail(t)
  \/ Memprof_caml_memprof_delete_domain(t)
  \/ Memprof_caml_memprof_start_Begin(t)
  \/ Memprof_caml_memprof_start_Install(t)
  \/ Memprof_caml_memprof_stop_Begin(t)
  \/ Memprof_caml_memprof_stop_Read(t)
  \/ Memprof_caml_memprof_stop_Store(t)
  \/ \E p \in Memprof_Profs : Memprof_caml_memprof_discard_Read(t, p)
  \/ Memprof_caml_memprof_discard_Store(t)
  \/ Memprof_caml_memprof_run_callbacks_Begin(t)
  \/ \E y \in BOOLEAN : Memprof_caml_memprof_sample_block(t, y)
  \/ \E n \in 1..Memprof_SubAllocs : Memprof_caml_memprof_sample_young_Enter(t, n)
  \/ \E b \in BOOLEAN : Memprof_caml_memprof_sample_young_Sub(t, b)
  \/ Memprof_caml_memprof_sample_young_NewEntry(t)
  \/ Memprof_caml_memprof_sample_young_Post(t)
  \/ Memprof_caml_memprof_run_callbacks_Enter(t)
  \/ Memprof_entries_run_callbacks_Step(t)
  \/ Memprof_run_alloc_callback_Call(t)
  \/ Memprof_caml_memprof_run_callbacks_End(t)
  \/ Memprof_CbStop_Read(t) \/ Memprof_CbStop_Store(t)
  \/ \E p \in Memprof_Profs : Memprof_CbDiscard_Read(t, p)
  \/ Memprof_CbDiscard_Store(t)
  \/ Memprof_CbStart(t)
  \/ \E r \in {"some", "none"} : Memprof_run_callback_Return(t, r)
  \/ Memprof_Poll(t)

Memprof_SlotStep(s) ==
  \/ Memprof_caml_memprof_scan_roots(s)
  \/ Memprof_caml_memprof_scan_roots_Mark(s)
  \/ Memprof_CycleDutyEnd(s)
  \/ Memprof_minor_set_trigger(s)
  \/ Memprof_minor_barrier_arrive(s)
  \/ Memprof_minor_barrier_leave(s)
  \/ \E b \in BOOLEAN : Memprof_caml_memprof_after_minor_gc(s, b)
  \/ \E b \in BOOLEAN : Memprof_caml_memprof_after_major_gc(s, b)

Memprof_Next ==
  \/ \E t \in Thr : Memprof_ThreadStep(t)
  \/ \E s \in Slot : Memprof_SlotStep(s)

\* FAULT (§3.3 asynchronous exception): the callback raises
Memprof_FaultCallbackRaise(t) == Memprof_run_callback_Return(t, "raise")

Memprof_Fault ==
  \E t \in Thr : Memprof_FaultNewDomain(t) \/ Memprof_FaultCallbackRaise(t)

\* GC hooks are finite C code run by the slot's lock holder inside the STW
\* section: weak fairness on each.
Memprof_Fairness == \A s \in Slot : WF_Memprof_FairVars(Memprof_SlotStep(s))

(***************************************************************************)
(* Trace decoding (spec/work/events_memprof.py): a table is logged as a     *)
(* JSON object {cfg, ent: [entry...]}; an entry as {blk, prom, deal,        *)
(* cbs: ["A"|"P"|"D"...], del, run}; profiles as "p1"/"p2" in start order;  *)
(* CONFIG_NONE as "NONE". Orphan tables are compared by content, in list    *)
(* order (the model's table ids o1..o3 are not observable).                *)
(***************************************************************************)
Memprof_DecEnt(j) == [blk |-> j.blk, prom |-> j.prom, deal |-> j.deal,
                      cbs |-> {j.cbs[x] : x \in DOMAIN j.cbs}, del |-> j.del, run |-> j.run]
Memprof_TabIs(tb, j) ==
  /\ tb.cfg = j.cfg
  /\ DOMAIN tb.ent = DOMAIN j.ent
  /\ \A x \in DOMAIN j.ent : tb.ent[x] = Memprof_DecEnt(j.ent[x])
Memprof_OrphIs(tab, ol, js) ==
  /\ Len(ol) = Len(js)
  /\ \A x \in DOMAIN ol : Memprof_TabIs(tab[Memprof_OK(ol[x])], js[x])

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
\* Brief §5 MemprofIndexInBounds (D-23, MC-9): an entry index used after a
\* callback or an allocation is below the table's capacity (else heap OOB)
Memprof_IndexInBounds == Memprof_bad.idxCap = {}
\* weaker: the index is below the table's size (a stale index)
Memprof_IndexInSize == Memprof_bad.idxSize = {}
\* D-24 (MC-9): no Field(CONFIG_NONE, n) read
Memprof_ConfigValidWhenRead == Memprof_bad.cfgNone = {}
\* per site, for hunting: sample_young (:1193/:1155/:1710, D-24), set_trigger's
\* rand_geom (:1980-1981 -> :1193), sample_block (:1155/:1681), and
\* run_alloc_callback_res (:1832, MC-9 sibling)
Memprof_ConfigValid_SampleYoung == "sy" \notin Memprof_bad.cfgNone
Memprof_ConfigValid_AllocCallback == "ra" \notin Memprof_bad.cfgNone
\* per site: run_callback_res :1776 (D-23) vs run_alloc_callback_res :1833 (MC-9 sibling)
Memprof_IndexInBounds_RunCallback == "rcr" \notin Memprof_bad.idxCap
Memprof_IndexInSize_AllocCallback == "ra" \notin Memprof_bad.idxSize
\* debug assertion memprof.c:2028 (upstream issue 15360)
Memprof_SampleYoungAssert == ~Memprof_bad.assertSampling
\* debug assertion memprof.c:849 (D-25 consequence, upstream issue 15364)
Memprof_TransferConfigsEqual == ~Memprof_bad.xferCfg
\* MI-3: a malloc failure while creating a domain's memprof state makes
\* Domain.spawn fail through domain_create's own unwind (domain.c:906-909
\* init_memprof_failure; memprof.c:1329, :1244 NULL checks), never a crash
Memprof_NewDomainFailsCleanly == ~Memprof_bad.crash
\* Brief §5 StatusMonotone (D-25): status only moves sampling -> stopped -> discarded
Memprof_StatusMonotone == \A p \in Memprof_Profs : Memprof_status[p] = Memprof_hi[p]
\* D-25 second variant: discard succeeds at most once (gc.mli:616-617)
Memprof_DiscardOnce == \A p \in Memprof_Profs : Memprof_ndisc[p] <= 1

\* Brief §5 StwVisitsAllOwnedState, memprof part (D-2, Scenario 1): while a
\* scanning callback runs, every domain still holding memprof entries is a
\* participant (orphans on the global list are adopted by
\* participants: memprof.c:1502, :1554, :1595)
\* Only entries that domain_destroy publishes count: a table without entries
\* is dropped (orphans_create returns at once, memprof.c:946-947), so its
\* config root is never used after the window; deleted entries are evicted
\* (:943, :819), offsets without an allocation callback are deleted
\* (:799-819), and entries_transfer deletes every entry that has not run its
\* allocation callback (:858-862).
Memprof_Published(tb) == \E i \in DOMAIN tb.ent : ~tb.ent[i].del /\ tb.ent[i].cbs # {}
Memprof_Holds(s) ==
  \/ Memprof_Published(Memprof_tab[Memprof_DK(s)])
  \/ Memprof_Published(Memprof_tab[Memprof_TK(s)])
  \/ Memprof_orph[s] # <<>>
Memprof_TablesVisited ==
  (\E x \in Slot : spc[x] \in {"s_cb", "h_cb"}) /\ stwKind \in ScanKinds
    => \A s \in Slot : Memprof_Holds(s) => s \in stwParticipants

\* Same, restricted to the cycle-end section (D-2 case (b)/(c): after_major_gc
\* and the compaction scan miss the tables). A plain minor GC after the
\* domain emptied its minor heap (domain.c:2288) misses only old pointers,
\* which a minor GC does not need.
Memprof_TablesVisitedAtCycleEnd ==
  (\E x \in Slot : spc[x] \in {"s_cb", "h_cb"}) /\ stwKind = "finish_cycle"
    => \A s \in Slot : Memprof_Holds(s) => s \in stwParticipants

\* Structural: a domain runs at most one callback; the runner is in one table
Memprof_OneRunner ==
  \A s \in Slot :
    Cardinality({K \in Memprof_SlotKeys(s) : Memprof_RunIdx(Memprof_tab[K]) > 0}) <= 1
    /\ \A K \in Memprof_SlotKeys(s) :
         Cardinality({i \in DOMAIN Memprof_tab[K].ent : Memprof_tab[K].ent[i].run}) <= 1
\* Structural: a running callback has its entry; no entry runs otherwise
Memprof_RunnerIffCallback ==
  \A s \in Slot : (Memprof_rc[s] = "cb") = (Memprof_RunKey(s) # Memprof_NoKey)
\* Structural: the orphan lists hold distinct table objects
Memprof_OrphansDistinct ==
  \A o \in Memprof_OIds :
    Cardinality({xj \in UNION {{<<x, j>> : j \in DOMAIN Memprof_orph[x]} : x \in Slot} :
                   Memprof_orph[xj[1]][xj[2]] = o})
    + Cardinality({j \in DOMAIN Memprof_gorph : Memprof_gorph[j] = o}) <= 1
=============================================================================
