------------------------------- MODULE Fibers -------------------------------
(***************************************************************************)
(* Fibers and continuations of one domain thread (ocaml-specular           *)
(* @ bbe7532598). Scenario 6 "Continuation ownership across reperform and  *)
(* compaction", ledger D-11, brief MC-6, invariant ScannedStackOwned.      *)
(*                                                                         *)
(* Modeled: the stack-switching primitives of runtime/amd64.S:1125-1357    *)
(* (caml_perform, caml_reperform, caml_resume, caml_runstack), the same    *)
(* primitives in arm64 (runtime/arm64.S:1065-1180, identical control flow) *)
(* and their bytecode twins (runtime/interp.c:1284-1416, selected by the   *)
(* constant Fibers_Native = FALSE), caml_continuation_use_noexc            *)
(* (runtime/fiber.c:688-716), caml_free_stack (fiber.c:649-676), and the   *)
(* compaction stack scan of continuations (runtime/shared_heap.c:1122-1126 *)
(* -> fiber.c:321-337 caml_scan_stack), which runs in the cycle-end STW     *)
(* section (runtime/major_gc.c:2067-2068) when compaction is forced.       *)
(*                                                                         *)
(* The fibers live on the main domain's thread MainThr (any domain would   *)
(* do; the main one is always an STW participant unless the Exit module    *)
(* ends it). The OCaml program around the primitives is nondeterministic:  *)
(* at mact = "none" the thread may start a handler (runstack), perform,    *)
(* decline in a handler (reperform), continue the continuation it holds,   *)
(* return from a handler, or return/raise out of a fiber. Every primitive  *)
(* is assembly or interpreter code without a poll point, so each is one    *)
(* atomic step; poll points are in the surrounding OCaml code and are      *)
(* served by Core's caml_handle_gc_interrupt at mact = "none".             *)
(*                                                                         *)
(* Model bounds (structural): stacks {M, F1, F2} (M = the domain's main    *)
(* stack, never freed); continuation objects {K1, K2}; one active effect   *)
(* handler invocation (effc) per stack.                                    *)
(***************************************************************************)
EXTENDS Core

CONSTANT Fibers_Native   \* TRUE: native code (amd64.S/arm64.S); FALSE: bytecode (interp.c)

ASSUME Fibers_Native \in BOOLEAN

Fibers_Stacks == {"M", "F1", "F2"}
Fibers_Conts == {"K1", "K2"}
Fibers_Null == "null"           \* NULL stack pointer / Val_ptr(NULL)
Fibers_NoK == "none"
Fibers_T == MainThr             \* the thread whose fibers are modeled

VARIABLES
    Fibers_cur,    \* Caml_state->current_stack (domain.h; amd64.S Caml_state(current_stack))
    Fibers_par,    \* Stack_parent(stk) = stk->handler->parent (caml/fiber.h:72)
    Fibers_alloc,  \* stack allocated (FALSE: freed to the stack cache, fiber.c:649-676)
    Fibers_kfld,   \* Field(k, 0) of a continuation: Val_ptr(cont_tail) or Val_ptr(NULL)
    Fibers_kst,    \* continuation object: "free" (no object), "live" (reachable), "dead"
    Fibers_effk,   \* continuation held by the effc frame running on a stack, or "none"
    Fibers_marked, \* continuation marked in the current major cycle
    Fibers_scanBad \* ghost: the GC scanned, through a continuation, a stack it does not own

Fibers_vars == <<Fibers_cur, Fibers_par, Fibers_alloc, Fibers_kfld, Fibers_kst,
                 Fibers_effk, Fibers_marked, Fibers_scanBad>>
Fibers_FairVars == <<core_vars, Fibers_vars>>

Fibers_TypeOK ==
  /\ Fibers_cur \in Fibers_Stacks
  /\ Fibers_par \in [Fibers_Stacks -> Fibers_Stacks \cup {Fibers_Null}]
  /\ Fibers_alloc \in [Fibers_Stacks -> BOOLEAN]
  /\ Fibers_kfld \in [Fibers_Conts -> Fibers_Stacks \cup {Fibers_Null}]
  /\ Fibers_kst \in [Fibers_Conts -> {"free", "live", "dead"}]
  /\ Fibers_effk \in [Fibers_Stacks -> Fibers_Conts \cup {Fibers_NoK}]
  /\ Fibers_marked \in [Fibers_Conts -> BOOLEAN]
  /\ Fibers_scanBad \in BOOLEAN

Fibers_Init ==
  /\ Fibers_cur = "M"
  /\ Fibers_par = [x \in Fibers_Stacks |-> Fibers_Null]
  /\ Fibers_alloc = [x \in Fibers_Stacks |-> x = "M"]
  /\ Fibers_kfld = [k \in Fibers_Conts |-> Fibers_Null]
  /\ Fibers_kst = [k \in Fibers_Conts |-> "free"]
  /\ Fibers_effk = [x \in Fibers_Stacks |-> Fibers_NoK]
  /\ Fibers_marked = [k \in Fibers_Conts |-> FALSE]
  /\ Fibers_scanBad = FALSE

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
\* The stacks caml_scan_stack visits from [x] (fiber.c:326-336): follow
\* Stack_parent until NULL or until it loops back to the starting stack.
RECURSIVE Fibers_WalkFrom(_, _, _)
Fibers_WalkFrom(x, start, n) ==
  IF x = Fibers_Null \/ n = 0 THEN {}
  ELSE {x} \cup (IF Fibers_par[x] = start THEN {}
                 ELSE Fibers_WalkFrom(Fibers_par[x], start, n - 1))
Fibers_Walk(x) == Fibers_WalkFrom(x, x, Cardinality(Fibers_Stacks))
\* The running chain: current stack and its ancestors (no cycle expected)
Fibers_RunChain == Fibers_WalkFrom(Fibers_cur, Fibers_Null, Cardinality(Fibers_Stacks))

\* Continuations whose stacks compaction scans: every block live at the end
\* of the cycle (reachable, hence marked, or marked earlier in the cycle and
\* now dead) with a non-NULL stack (shared_heap.c:1122-1126, :1153-1155).
Fibers_Scanned ==
  {k \in Fibers_Conts : Fibers_kst[k] # "free" /\ Fibers_kfld[k] # Fibers_Null
                        /\ (Fibers_kst[k] = "live" \/ Fibers_marked[k])}

\* Brief §5 ScannedStackOwned, per continuation: every stack scanned through
\* k is allocated, is not running, and is reached from no other scanned
\* continuation (caml/fiber.h:162-165: a continuation is a suspended chain).
Fibers_OwnedBy(k, scanned) ==
  LET W == Fibers_Walk(Fibers_kfld[k]) IN
  /\ \A x \in W : Fibers_alloc[x] /\ x \notin Fibers_RunChain
  /\ \A k2 \in scanned \ {k} : W \cap Fibers_Walk(Fibers_kfld[k2]) = {}

\* The fiber thread runs plain OCaml code and holds its domain
Fibers_Running(t) ==
  /\ t = Fibers_T /\ pc[t] = "run" /\ mact[t] = "none" /\ Free(t)

(***************************************************************************)
(* caml_runstack (amd64.S:1284-1357; arm64.S same; bytecode RESUME with a  *)
(* fresh stack, interp.c:1284-1320) after caml_alloc_stack (fiber.c):       *)
(* match_with / try_with / Deep.fiber (stdlib/effect.ml:73-92)              *)
(***************************************************************************)
Fibers_caml_runstack(t, f) ==
  /\ Fibers_Running(t)
  /\ f # "M" /\ ~Fibers_alloc[f]                  \* caml_alloc_stack returns a free stack
  /\ Fibers_alloc' = [Fibers_alloc EXCEPT ![f] = TRUE]
  \* amd64.S:1302-1303 Handler_parent(new) := current_stack; current_stack := new
  /\ Fibers_par' = [Fibers_par EXCEPT ![f] = Fibers_cur]
  /\ Fibers_cur' = f
  /\ Fibers_effk' = [Fibers_effk EXCEPT ![f] = Fibers_NoK]
  /\ UNCHANGED <<Fibers_kfld, Fibers_kst, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

\* The fiber's function returns: LBL(frame_runstack) amd64.S:1333-1352:
\* current_stack := Handler_parent; caml_free_stack(old); handle_value.
\* (bytecode: do_return, interp.c:571ff, same effect). The effc frames on the
\* fiber must have returned first.
Fibers_caml_runstack_Return(t) ==
  /\ Fibers_Running(t)
  /\ Fibers_cur # "M" /\ Fibers_par[Fibers_cur] # Fibers_Null
  /\ Fibers_effk[Fibers_cur] = Fibers_NoK
  /\ Fibers_cur' = Fibers_par[Fibers_cur]                       \* amd64.S:1336-1338
  /\ Fibers_alloc' = [Fibers_alloc EXCEPT ![Fibers_cur] = FALSE] \* :1345 caml_free_stack
  /\ UNCHANGED <<Fibers_par, Fibers_kfld, Fibers_kst, Fibers_effk, Fibers_marked,
                 Fibers_scanBad>>
  /\ UNCHANGED core_vars

\* An exception escapes the fiber (also Effect.Unhandled raised on it):
\* LBL(fiber_exn_handler) amd64.S:1353-1356 then the same path :1335-1352,
\* handle_exn on the parent. An effc frame on the fiber is unwound: the
\* continuation it held becomes unreachable.
Fibers_caml_runstack_Raise(t) ==
  /\ Fibers_Running(t)
  /\ Fibers_cur # "M" /\ Fibers_par[Fibers_cur] # Fibers_Null
  /\ Fibers_cur' = Fibers_par[Fibers_cur]
  /\ Fibers_alloc' = [Fibers_alloc EXCEPT ![Fibers_cur] = FALSE]
  /\ LET k == Fibers_effk[Fibers_cur] IN
       /\ Fibers_effk' = [Fibers_effk EXCEPT ![Fibers_cur] = Fibers_NoK]
       /\ Fibers_kst' = IF k = Fibers_NoK THEN Fibers_kst
                        ELSE [Fibers_kst EXCEPT ![k] = "dead"]
  /\ UNCHANGED <<Fibers_par, Fibers_kfld, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* caml_perform (amd64.S:1125-1206; arm64.S:1065-1115; interp.c:1331-1369) *)
(***************************************************************************)
\* Parent exists (amd64.S:1151-1179): the freshly allocated continuation k
\* gets cont_tail = current (:1133, :1175), Handler_parent(current) :=
\* cont_head = current (:1176), switch to the parent and run its effc.
Fibers_caml_perform(t, k) ==
  /\ Fibers_Running(t)
  /\ Fibers_kst[k] = "free"                          \* caml_alloc of the Cont_tag block
  /\ LET P == Fibers_par[Fibers_cur] IN
     /\ P # Fibers_Null                             \* amd64.S:1151-1153
     /\ Fibers_effk[P] = Fibers_NoK                 \* model bound: one effc per stack
     /\ Fibers_cur' = P                             \* :1170 SWITCH_OCAML_STACKS
     /\ Fibers_kfld' = [Fibers_kfld EXCEPT ![k] = Fibers_cur]          \* :1133/:1175
     /\ Fibers_par' = [Fibers_par EXCEPT ![Fibers_cur] = Fibers_cur]   \* :1176 cont_head
     /\ Fibers_effk' = [Fibers_effk EXCEPT ![P] = k]                    \* :1177-1178 effc k
     /\ Fibers_kst' = [Fibers_kst EXCEPT ![k] = "live"]
  /\ UNCHANGED <<Fibers_alloc, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

\* No parent (amd64.S:1180-1205 LBL(112); arm64.S:1116-1138): switch back to
\* cont_head (= current) and raise Effect.Unhandled. Native: the fresh
\* continuation was initialised at :1133 and is dropped without being
\* cleared; it is young and unreachable, so never marked. Bytecode
\* (interp.c:1337-1342) raises before allocating it.
Fibers_caml_perform_Unhandled(t, k) ==
  /\ Fibers_Running(t)
  /\ Fibers_par[Fibers_cur] = Fibers_Null
  /\ IF Fibers_Native
       THEN /\ Fibers_kst[k] = "free"
            /\ Fibers_kfld' = [Fibers_kfld EXCEPT ![k] = Fibers_cur]   \* :1133
            /\ Fibers_kst' = [Fibers_kst EXCEPT ![k] = "dead"]
       ELSE /\ k = "K1"   \* no continuation allocated; fix k to avoid duplicates
            /\ UNCHANGED <<Fibers_kfld, Fibers_kst>>
  /\ UNCHANGED <<Fibers_cur, Fibers_par, Fibers_alloc, Fibers_effk, Fibers_marked,
                 Fibers_scanBad>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* caml_reperform: the effc running on the current stack P declines        *)
(* (stdlib/effect.ml:77, :89: None -> reperform eff k).                    *)
(* Native amd64.S:1209-1225 then do_perform :1135-1205; arm64.S:1140-1156. *)
(* Bytecode REPERFORMTERM interp.c:1371-1416.                              *)
(***************************************************************************)
\* The parent of P exists: walk up one handler. Native and bytecode agree:
\* parent(cont_tail) := P (amd64.S:1217), k := Val_ptr(P) (:1175),
\* parent(P) := cont_head (:1176), switch to the grand-parent.
Fibers_caml_reperform(t) ==
  /\ Fibers_Running(t)
  /\ LET P == Fibers_cur
         k == Fibers_effk[P]
         T == Fibers_kfld[k]                                 \* amd64.S:1214
         H == Fibers_par[T]                                  \* :1215-1216 cont_head
         PP == Fibers_par[P]                                 \* :1149-1150
     IN /\ k # Fibers_NoK /\ T # Fibers_Null
        /\ PP # Fibers_Null
        /\ Fibers_effk[PP] = Fibers_NoK                      \* model bound
        /\ Fibers_par' = [Fibers_par EXCEPT ![T] = P, ![P] = H]
        /\ Fibers_kfld' = [Fibers_kfld EXCEPT ![k] = P]
        /\ Fibers_cur' = PP
        /\ Fibers_effk' = [Fibers_effk EXCEPT ![P] = Fibers_NoK, ![PP] = k]
  /\ UNCHANGED <<Fibers_alloc, Fibers_kst, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

\* No parent of P (P is the main stack, or a stack whose parent is hidden
\* while a C callback runs, callback.c:55-66).
\* Native (amd64.S:1217 then LBL(112) :1180-1205): parent(cont_tail) := P,
\* switch to cont_head, raise Effect.Unhandled there; Field(k,0) is NOT
\* cleared (ledger D-11).
\* Bytecode (interp.c:1385-1400): caml_continuation_use(k) takes the stack
\* (Field(k,0) := NULL), then do_resume (:1295-1316) makes P the parent of
\* cont_tail and switches to cont_head.
Fibers_caml_reperform_Unhandled(t) ==
  /\ Fibers_Running(t)
  /\ LET P == Fibers_cur
         k == Fibers_effk[P]
         T == Fibers_kfld[k]
         H == Fibers_par[T]
     IN /\ k # Fibers_NoK /\ T # Fibers_Null
        /\ Fibers_par[P] = Fibers_Null
        /\ Fibers_par' = [Fibers_par EXCEPT ![T] = P]
        /\ Fibers_cur' = H
        /\ Fibers_kfld' = IF Fibers_Native THEN Fibers_kfld
                          ELSE [Fibers_kfld EXCEPT ![k] = Fibers_Null]
        /\ Fibers_effk' = [Fibers_effk EXCEPT ![P] = Fibers_NoK]
        /\ Fibers_kst' = [Fibers_kst EXCEPT ![k] = "dead"]  \* effc's frame is abandoned
  /\ UNCHANGED <<Fibers_alloc, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* continue / discontinue k from the effc holding k (effect.ml:57-64):     *)
(* caml_continuation_use_noexc (fiber.c:688-716) then caml_resume          *)
(* (amd64.S:1227-1281; arm64.S; interp.c:1295-1316).                      *)
(***************************************************************************)
Fibers_caml_resume(t) ==
  /\ Fibers_Running(t)
  /\ LET X == Fibers_cur
         k == Fibers_effk[X]
         T == Fibers_kfld[k]
     IN /\ k # Fibers_NoK
        \* fiber.c:705-715: take the stack (CAS to NULL)
        /\ Fibers_kfld' = [Fibers_kfld EXCEPT ![k] = Fibers_Null]
        /\ Fibers_effk' = [Fibers_effk EXCEPT ![X] = Fibers_NoK]
        /\ Fibers_kst' = [Fibers_kst EXCEPT ![k] = "dead"]
        /\ IF T = Fibers_Null
             \* amd64.S:1231-1232, :1276-1279 Continuation_already_resumed
             THEN UNCHANGED <<Fibers_par, Fibers_cur>>
             \* :1235-1236 cont_head := parent(cont_tail); :1263-1265
             \* parent(cont_tail) := current; :1270 switch to cont_head
             ELSE /\ Fibers_par' = [Fibers_par EXCEPT ![T] = X]
                  /\ Fibers_cur' = Fibers_par[T]
  /\ UNCHANGED <<Fibers_alloc, Fibers_marked, Fibers_scanBad>>
  /\ UNCHANGED core_vars

\* The effc returns without resuming k (OCaml code, no runtime counterpart):
\* control returns below the runstack frame; k is dropped, its stacks stay
\* owned by it (they leak).
Fibers_EffcReturn(t) ==
  /\ Fibers_Running(t)
  /\ LET k == Fibers_effk[Fibers_cur] IN
     /\ k # Fibers_NoK
     /\ Fibers_effk' = [Fibers_effk EXCEPT ![Fibers_cur] = Fibers_NoK]
     /\ Fibers_kst' = [Fibers_kst EXCEPT ![k] = "dead"]
  /\ UNCHANGED <<Fibers_cur, Fibers_par, Fibers_alloc, Fibers_kfld, Fibers_marked,
                 Fibers_scanBad>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* Environment: the major GC marks a reachable continuation during the     *)
(* cycle (caml_darken_cont via a root or the mark stack, promotion of a     *)
(* young continuation while marking, or caml_continuation_use_noexc        *)
(* fiber.c:699-701). Abstract: the MajorGC module owns marking.            *)
(***************************************************************************)
Fibers_caml_darken_cont(k) ==
  /\ Fibers_kst[k] = "live" /\ ~Fibers_marked[k]
  /\ Fibers_marked' = [Fibers_marked EXCEPT ![k] = TRUE]
  /\ UNCHANGED <<Fibers_cur, Fibers_par, Fibers_alloc, Fibers_kfld, Fibers_kst,
                 Fibers_effk, Fibers_scanBad>>
  /\ UNCHANGED core_vars

(***************************************************************************)
(* Callback duty "finish_cycle" (stw_finish_major_cycle, major_gc.c:2554-  *)
(* 2575 -> cycle end :2040-2068). On the fiber thread's slot: if compaction *)
(* is forced (gc_ctrl.c:300-309, :2067-2068) compact_update_block scans    *)
(* the stack of every live continuation (shared_heap.c:1122-1126) with      *)
(* gc_regs = NULL; then the cycle flips (caml_cycle_heap, :2064): dead      *)
(* unmarked continuations are garbage, marks are cleared. Other slots have *)
(* no fibers in this model.                                                *)
(***************************************************************************)
Fibers_CycleEnd(s, compact) ==
  /\ spc[s] \in {"s_cb", "h_cb"} /\ "Fibers" \in cbTodo[s]
  /\ stwKind = "finish_cycle"
  /\ Core_CbDutyDone(s, "Fibers")
  /\ IF S(Fibers_T) = s
       THEN LET scanned == Fibers_Scanned
                garbage == {k \in Fibers_Conts : Fibers_kst[k] = "dead" /\ ~Fibers_marked[k]}
            IN /\ Fibers_scanBad' =
                    (Fibers_scanBad \/
                     (compact /\ \E k \in scanned : ~Fibers_OwnedBy(k, scanned)))
               /\ Fibers_kst' = [k \in Fibers_Conts |->
                                   IF k \in garbage THEN "free" ELSE Fibers_kst[k]]
               /\ Fibers_kfld' = [k \in Fibers_Conts |->
                                   IF k \in garbage THEN Fibers_Null ELSE Fibers_kfld[k]]
               /\ Fibers_marked' = [k \in Fibers_Conts |-> FALSE]
       ELSE /\ compact = FALSE
            /\ UNCHANGED <<Fibers_scanBad, Fibers_kst, Fibers_kfld, Fibers_marked>>
  /\ UNCHANGED <<Fibers_cur, Fibers_par, Fibers_alloc, Fibers_effk>>

(***************************************************************************)
(* Next, faults, fairness                                                  *)
(***************************************************************************)
Fibers_Next ==
  \/ \E t \in Thr :
       \/ \E f \in Fibers_Stacks : Fibers_caml_runstack(t, f)
       \/ Fibers_caml_runstack_Return(t)
       \/ Fibers_caml_runstack_Raise(t)
       \/ \E k \in Fibers_Conts : Fibers_caml_perform(t, k)
       \/ \E k \in Fibers_Conts : Fibers_caml_perform_Unhandled(t, k)
       \/ Fibers_caml_reperform(t)
       \/ Fibers_caml_reperform_Unhandled(t)
       \/ Fibers_caml_resume(t)
       \/ Fibers_EffcReturn(t)
  \/ \E k \in Fibers_Conts : Fibers_caml_darken_cont(k)
  \/ \E s \in Slot, c \in BOOLEAN : Fibers_CycleEnd(s, c)

\* No fault of §3.3 is specific to this module: exceptions out of fibers are
\* ordinary program behaviour (Fibers_caml_runstack_Raise).
Fibers_Fault == FALSE

\* The callback duty must finish (it is a finite C function).
Fibers_Fairness == \A s \in Slot : WF_Fibers_FairVars(\E c \in BOOLEAN : Fibers_CycleEnd(s, c))

(***************************************************************************)
(* Invariants                                                              *)
(***************************************************************************)
\* Brief §5 ScannedStackOwned (Scenario 6, ledger D-11, MC-6)
Fibers_ScannedStackOwned == ~Fibers_scanBad

\* Structural: the running chain ends at the main stack and is allocated
Fibers_RunChainSane ==
  /\ "M" \in Fibers_RunChain
  /\ \A x \in Fibers_RunChain : Fibers_alloc[x]
  /\ Fibers_par["M"] = Fibers_Null

\* Structural: a continuation the program can still reach owns its stacks
\* (the bug of D-11 is about an unreachable but marked continuation)
Fibers_LiveContOwned ==
  \A k \in Fibers_Conts :
    (Fibers_kst[k] = "live" /\ Fibers_kfld[k] # Fibers_Null)
      => Fibers_OwnedBy(k, {k2 \in Fibers_Conts : Fibers_kst[k2] = "live"
                                                  /\ Fibers_kfld[k2] # Fibers_Null})
=============================================================================
