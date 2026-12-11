---------------------------- MODULE StdlibPublish ----------------------------
(***************************************************************************)
(* Scenario 12: initialise-then-publish in shared stdlib state             *)
(* (ocaml-specular @ bbe7532598). Ledger rows D-32, D-33, D-34, D-35;      *)
(* brief MC-12; brief section 5 NoHalfBuiltVisible.                        *)
(*                                                                         *)
(* Actors: OCaml threads (systhreads) on two domains "A" and "B". Per      *)
(* domain one thread holds the domain's runtime (master) lock and runs     *)
(* OCaml code (StdlibPublish_run); a same-domain thread switch happens     *)
(* only at a poll point (fault StdlibPublish_FaultPreempt, brief 3.3       *)
(* "systhread preemption"); a signal handler, finaliser or memprof         *)
(* callback that runs code at a poll point is modelled as such a switch    *)
(* to another thread of the domain (an over-approximation: the handler     *)
(* runs to completion before the interrupted code resumes, which is one    *)
(* of the schedules the switch allows). A raising callback is fault        *)
(* StdlibPublish_FaultAsyncRaise (brief 3.3 "asynchronous exception at a   *)
(* poll point"). Threads of different domains interleave at every step.    *)
(*                                                                         *)
(* Interaction with Core: none. Every action conjoins UNCHANGED core_vars. *)
(* Core has one OS thread per domain and no systhreads, so it cannot       *)
(* express two OCaml threads of one domain; the stdlib code modelled here  *)
(* reads no runtime state that Core owns.                                  *)
(*                                                                         *)
(* Poll points (where a switch or an asynchronous raise may happen):       *)
(*  - allocation in OCaml code, native and bytecode (native Ialloc ->      *)
(*    caml_alloc_small_dispatch, runtime/minor_gc.c:1059-1062);            *)
(*  - bytecode only: APPLY*/APPTERM* (runtime/interp.c:475-568 ->          *)
(*    check_stacks :1016-1026 -> CHECK_SIGNALS :1028-1035) and POPTRAP     *)
(*    (:945-951, checked inside the trap). C_CALL (:1041-1080) and RETURN  *)
(*    without a stack switch (:571-611) do not poll.                       *)
(***************************************************************************)
EXTENDS Core

CONSTANTS
    StdlibPublish_ThA,      \* OCaml threads of domain A (model values)
    StdlibPublish_ThB,      \* OCaml threads of domain B (may be {})
    StdlibPublish_Ops,      \* operation kinds the threads may run (workload)
    StdlibPublish_MaxOps,   \* operations per thread (workload bound)
    StdlibPublish_Bytecode  \* TRUE: bytecode interpreter poll points

StdlibPublish_Th == StdlibPublish_ThA \cup StdlibPublish_ThB
StdlibPublish_Doms == {"A", "B"}
StdlibPublish_Dom(u) == IF u \in StdlibPublish_ThA THEN "A" ELSE "B"
StdlibPublish_ThOf(d) == IF d = "A" THEN StdlibPublish_ThA ELSE StdlibPublish_ThB
\* Trace decoding (events_stdlibpublish.py): an OCaml thread with trace tid x
\* is the model value named p<x> (trace cfgs: ThA = {p300, ...}, ThB =
\* {p310, ...}); -1 encodes "none".
StdlibPublish_ThOfTid(x) ==
  IF x = -1 THEN "none"
  ELSE CHOOSE v \in StdlibPublish_ThA \cup StdlibPublish_ThB : ToString(v) = "p" \o ToString(x)

StdlibPublish_AllOps == {"oo", "lazy", "cache", "dls_get", "dls_set", "dls_grow"}
ASSUME StdlibPublish_Ops \subseteq StdlibPublish_AllOps
ASSUME StdlibPublish_MaxOps \in Nat
ASSUME StdlibPublish_Bytecode \in BOOLEAN
ASSUME StdlibPublish_ThA \cap StdlibPublish_ThB = {} /\ StdlibPublish_ThA # {}

\* DLS values: <<thread, operation number>>, or StdlibPublish_None
\* (Obj_opt.none, stdlib/domain.ml:75)
StdlibPublish_None == <<>>
StdlibPublish_Val == (StdlibPublish_Th \X (1..StdlibPublish_MaxOps)) \cup {StdlibPublish_None}
\* Trace decoding of a DLS slot value: [] = none, [tid, n] = <<thread, n>>
StdlibPublish_DecVal(v) ==
  IF v = <<>> THEN StdlibPublish_None ELSE <<StdlibPublish_ThOfTid(v[1]), v[2]>>
\* DLS arrays of domain A: 0 is the initial 8-slot array (domain.ml:91-93);
\* every maybe_grow attempt allocates one more (domain.ml:122-142)
StdlibPublish_MaxArr == 1 + Cardinality(StdlibPublish_ThA) * StdlibPublish_MaxOps
StdlibPublish_ArrId == 0..StdlibPublish_MaxArr

VARIABLES
    StdlibPublish_run,     \* per domain: thread holding the runtime lock
    StdlibPublish_pc,      \* per thread: "idle" or the step of its operation
    StdlibPublish_nops,    \* per thread: operations started
    StdlibPublish_snap,    \* per thread: DLS array the operation read (local [st])
    StdlibPublish_node,    \* per thread: class-table node the operation reached
    \* CamlinternalOO class-table chain under one inherited key
    \* (camlinternalOO.ml:402-448): the node of the earlier parent A0 is
    \* filled; ooNext is A0's [next] field; a node created by thread u has
    \* key A1 (the new parent) and data ooData[u]
    StdlibPublish_ooNext,  \* "empty" or the thread whose node is linked (:445)
    StdlibPublish_ooData,  \* per creator thread: "none","empty","filled"
    \* The Ephemeron.MakeSeeded prng lazy (ephemeron.ml:105)
    StdlibPublish_lzTag,   \* "lazy","forcing","forward" (block tag)
    StdlibPublish_lzField, \* field 0: "thunk","unit","value","raise"
    \* make_class_store's per-class cache (camlinternalOO.ml:337-342)
    StdlibPublish_cache0,  \* init_table.env_init set (field 0, tested by
                           \* translclass.ml:1249)
    StdlibPublish_cache1,  \* init_table.class_init set (field 1)
    \* Domain.DLS of domain A (domain.ml:59-180), keys kLow (index < 8)
    \* and kHigh (index >= 8, forces a grow)
    StdlibPublish_dls,     \* current DLS array (get_dls_state, domain.ml:83)
    StdlibPublish_nArr,    \* arrays allocated so far
    StdlibPublish_arrLow,  \* per array: slot of kLow
    StdlibPublish_arrLarge,\* per array: has a slot for kHigh
    \* ghosts
    StdlibPublish_dlsLogical, \* value the last completed get-init or set of kLow established
    StdlibPublish_bad      \* set of half-built observations made

StdlibPublish_vars == <<StdlibPublish_run, StdlibPublish_pc, StdlibPublish_nops,
    StdlibPublish_snap, StdlibPublish_node, StdlibPublish_ooNext, StdlibPublish_ooData,
    StdlibPublish_lzTag, StdlibPublish_lzField, StdlibPublish_cache0,
    StdlibPublish_cache1, StdlibPublish_dls, StdlibPublish_nArr,
    StdlibPublish_arrLow, StdlibPublish_arrLarge, StdlibPublish_dlsLogical,
    StdlibPublish_bad>>
StdlibPublish_FairVars == <<core_vars, StdlibPublish_vars>>

StdlibPublish_PcLabels == {"idle",
  "oo_walk", "oo_check", "oo_alloc", "oo_link", "oo_build",
  "lz_tag", "lz_call", "lz_cas", "lz_apply", "lz_try", "lz_thunk", "lz_poptrap",
  "c_check", "c_use", "c_init", "c_store1", "c_store0",
  "g_start", "g_init", "g_reread", "g_cas",
  "s_start", "s_some",
  "h_read", "h_alloc"}

StdlibPublish_BadKinds == {"oo_assert", "lazy_undefined", "lazy_stale_exn",
                           "lazy_confused", "cache_half", "dls_assert"}

\* Poll points of the program points above. A thread "at" label l is about
\* to execute the step named l; if l is a poll point, the switch or raise
\* happens before that step.
StdlibPublish_PollNative == {
  "idle",       \* plain OCaml code between operations
  "oo_alloc",   \* camlinternalOO.ml:444 allocation of the new node
  "oo_build",   \* camlinternalOO.ml:423 allocation in build_path
  "lz_thunk",   \* Random.State.make_self_init (allocations, loop)
  "c_init",     \* create_table / class_init allocate (camlinternalOO.ml:338-340)
  "g_init",     \* init () and Obj_opt.some (domain.ml:167-168)
  "h_alloc"}    \* compute_new_size / Array.make / Array.blit (domain.ml:128-132)
StdlibPublish_PollBytecodeOnly == {
  "lz_call",    \* APPLY force_lazy_block (camlinternalLazy.ml:78; lambda/matching.ml:2192-2204)
  "lz_apply",   \* APPLY do_force_block after update_to_forcing (:74)
  "lz_poptrap", \* POPTRAP of do_force_block's try (:48-52; interp.c:945-951)
  "g_cas",      \* APPLY array_compare_and_set (domain.ml:179; interp.c:475-479)
  "s_some"}     \* APPLY1 Obj_opt.some (domain.ml:149)
StdlibPublish_PollPts ==
  StdlibPublish_PollNative \cup
  (IF StdlibPublish_Bytecode THEN StdlibPublish_PollBytecodeOnly ELSE {})

StdlibPublish_TypeOK ==
  /\ StdlibPublish_run \in [StdlibPublish_Doms -> StdlibPublish_Th \cup {"none"}]
  /\ StdlibPublish_pc \in [StdlibPublish_Th -> StdlibPublish_PcLabels]
  /\ StdlibPublish_nops \in [StdlibPublish_Th -> 0..StdlibPublish_MaxOps]
  /\ StdlibPublish_snap \in [StdlibPublish_Th -> StdlibPublish_ArrId]
  /\ StdlibPublish_node \in [StdlibPublish_Th -> StdlibPublish_Th \cup {"none"}]
  /\ StdlibPublish_ooNext \in StdlibPublish_Th \cup {"empty"}
  /\ StdlibPublish_ooData \in [StdlibPublish_Th -> {"none", "empty", "filled"}]
  /\ StdlibPublish_lzTag \in {"lazy", "forcing", "forward"}
  /\ StdlibPublish_lzField \in {"thunk", "unit", "value", "raise"}
  /\ StdlibPublish_cache0 \in BOOLEAN /\ StdlibPublish_cache1 \in BOOLEAN
  /\ StdlibPublish_dls \in StdlibPublish_ArrId
  /\ StdlibPublish_nArr \in 1..(StdlibPublish_MaxArr + 1)
  /\ StdlibPublish_arrLow \in [StdlibPublish_ArrId -> StdlibPublish_Val]
  /\ StdlibPublish_arrLarge \in [StdlibPublish_ArrId -> BOOLEAN]
  /\ StdlibPublish_dlsLogical \in StdlibPublish_Val
  /\ StdlibPublish_bad \subseteq StdlibPublish_BadKinds

StdlibPublish_Init ==
  /\ StdlibPublish_run = [d \in StdlibPublish_Doms |->
                            IF StdlibPublish_ThOf(d) = {} THEN "none"
                            ELSE CHOOSE u \in StdlibPublish_ThOf(d) : TRUE]
  /\ StdlibPublish_pc = [u \in StdlibPublish_Th |-> "idle"]
  /\ StdlibPublish_nops = [u \in StdlibPublish_Th |-> 0]
  /\ StdlibPublish_snap = [u \in StdlibPublish_Th |-> 0]
  /\ StdlibPublish_node = [u \in StdlibPublish_Th |-> "none"]
  \* an earlier evaluation with parent A0 completed (D-32 trigger)
  /\ StdlibPublish_ooNext = "empty"
  /\ StdlibPublish_ooData = [u \in StdlibPublish_Th |-> "none"]
  /\ StdlibPublish_lzTag = "lazy" /\ StdlibPublish_lzField = "thunk"
  /\ StdlibPublish_cache0 = FALSE /\ StdlibPublish_cache1 = FALSE
  \* a domain starts with 8 slots (domain.ml:91-93): kLow fits, kHigh not
  /\ StdlibPublish_dls = 0 /\ StdlibPublish_nArr = 1
  /\ StdlibPublish_arrLow = [a \in StdlibPublish_ArrId |-> StdlibPublish_None]
  /\ StdlibPublish_arrLarge = [a \in StdlibPublish_ArrId |-> FALSE]
  /\ StdlibPublish_dlsLogical = StdlibPublish_None
  /\ StdlibPublish_bad = {}

(***************************************************************************)
(* Helpers                                                                 *)
(***************************************************************************)
\* u holds its domain's runtime lock: it may run OCaml code
StdlibPublish_Runs(u) == StdlibPublish_run[StdlibPublish_Dom(u)] = u
StdlibPublish_At(u, l) == StdlibPublish_Runs(u) /\ StdlibPublish_pc[u] = l
StdlibPublish_Go(u, l) == StdlibPublish_pc' = [StdlibPublish_pc EXCEPT ![u] = l]
StdlibPublish_Bad(k) == StdlibPublish_bad' = StdlibPublish_bad \cup {k}
StdlibPublish_SetSnap(u, x) == StdlibPublish_snap' = [StdlibPublish_snap EXCEPT ![u] = x]
StdlibPublish_MyVal(u) == <<u, StdlibPublish_nops[u]>>

StdlibPublish_UC_oo == UNCHANGED <<StdlibPublish_ooNext, StdlibPublish_ooData>>
StdlibPublish_UC_lz == UNCHANGED <<StdlibPublish_lzTag, StdlibPublish_lzField>>
StdlibPublish_UC_cache == UNCHANGED <<StdlibPublish_cache0, StdlibPublish_cache1>>
StdlibPublish_UC_dls == UNCHANGED <<StdlibPublish_dls, StdlibPublish_nArr, StdlibPublish_arrLow,
                         StdlibPublish_arrLarge, StdlibPublish_dlsLogical>>
StdlibPublish_UC_shared == StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls
\* step that moves the pc only
StdlibPublish_Step(u, from, to) ==
  /\ StdlibPublish_At(u, from)
  /\ StdlibPublish_Go(u, to)
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node,
                 StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

(***************************************************************************)
(* Starting an operation (workload, bounded by StdlibPublish_MaxOps)       *)
(***************************************************************************)
StdlibPublish_FirstLabel(k) ==
  CASE k = "oo" -> "oo_walk" [] k = "lazy" -> "lz_tag" [] k = "cache" -> "c_check"
    [] k = "dls_get" -> "g_start" [] k = "dls_set" -> "s_start"
    [] k = "dls_grow" -> "h_read"

StdlibPublish_Begin(u, k) ==
  /\ StdlibPublish_At(u, "idle")
  /\ k \in StdlibPublish_Ops
  /\ StdlibPublish_nops[u] < StdlibPublish_MaxOps
  \* Domain.DLS is per domain; only domain A's DLS is modelled
  /\ k \in {"dls_get", "dls_set", "dls_grow"} => u \in StdlibPublish_ThA
  /\ StdlibPublish_nops' = [StdlibPublish_nops EXCEPT ![u] = @ + 1]
  /\ StdlibPublish_Go(u, StdlibPublish_FirstLabel(k))
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* return to plain OCaml code
StdlibPublish_Ret(u) ==
  /\ StdlibPublish_Go(u, "idle")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node>>

(***************************************************************************)
(* D-32: CamlinternalOO.lookup_tables with a new parent key A1             *)
(* (camlinternalOO.ml:450-455 -> lookup_keys :431-448 with i = 0; the      *)
(* functor body calls it on every evaluation, translclass.ml:1253-1260)    *)
(***************************************************************************)
\* :435 get_key A0 != A1; :441 get_next A0
StdlibPublish_oo_walk(u) ==
  /\ StdlibPublish_At(u, "oo_walk")
  /\ IF StdlibPublish_ooNext = "empty"
       THEN /\ StdlibPublish_Go(u, "oo_alloc")        \* :443 Empty
            /\ UNCHANGED StdlibPublish_node
       ELSE /\ StdlibPublish_Go(u, "oo_check")        \* :442 Cons, key A1 (:435)
            /\ StdlibPublish_node' = [StdlibPublish_node EXCEPT ![u] = StdlibPublish_ooNext]
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :436 get_data of the node with key A1
StdlibPublish_oo_check(u) ==
  /\ StdlibPublish_At(u, "oo_check")
  /\ IF StdlibPublish_ooData[StdlibPublish_node[u]] = "filled"
       THEN UNCHANGED StdlibPublish_bad                \* :438-439 found
       ELSE StdlibPublish_Bad("oo_assert")             \* :437 assert false
  /\ StdlibPublish_Ret(u)
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :444 allocation of the node (poll point before it), then :445 set_next
StdlibPublish_oo_alloc(u) == StdlibPublish_Step(u, "oo_alloc", "oo_link")

StdlibPublish_oo_link(u) ==
  /\ StdlibPublish_At(u, "oo_link")
  /\ StdlibPublish_ooData' = [StdlibPublish_ooData EXCEPT ![u] = "empty"]  \* :444 data = Empty
  /\ StdlibPublish_ooNext' = u                                             \* :445 plain store
  /\ StdlibPublish_Go(u, "oo_build")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

\* :446 build_path (i-1 = -1): :423 allocation (poll point), loop empty,
\* :428 set_data node res
StdlibPublish_oo_fill(u) ==
  /\ StdlibPublish_At(u, "oo_build")
  /\ StdlibPublish_ooData' = [StdlibPublish_ooData EXCEPT ![u] = "filled"]
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED <<StdlibPublish_ooNext, StdlibPublish_bad>>
  /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

(***************************************************************************)
(* D-34: Lazy.force of Ephemeron.MakeSeeded's prng (ephemeron.ml:105-109)   *)
(* %lazy_force inline tag test, then force_lazy_block                      *)
(* (camlinternalLazy.ml:69-79), do_force_block (:44-56)                    *)
(***************************************************************************)
\* inline tag test of %lazy_force (lambda/matching.ml:2210-2280; camlinternalLazy.ml:96-105 has the
\* same tests): Forward -> field 0; Lazy/Forcing -> force_lazy_block
StdlibPublish_lz_tag(u) ==
  /\ StdlibPublish_At(u, "lz_tag")
  /\ IF StdlibPublish_lzTag = "forward"
       THEN /\ IF StdlibPublish_lzField = "value"
                 THEN UNCHANGED StdlibPublish_bad
                 \* field 0 of a Forward block is not a value of the type
                 ELSE StdlibPublish_Bad("lazy_confused")
            /\ StdlibPublish_Ret(u)
       ELSE /\ StdlibPublish_Go(u, "lz_call")
            /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node,
                           StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* APPLY force_lazy_block (bytecode poll point)
StdlibPublish_lz_call(u) == StdlibPublish_Step(u, "lz_call", "lz_cas")

\* :72 update_to_forcing (runtime/obj.c:277-286, CAS Lazy -> Forcing)
StdlibPublish_lz_cas(u) ==
  /\ StdlibPublish_At(u, "lz_cas")
  /\ IF StdlibPublish_lzTag = "lazy"
       THEN /\ StdlibPublish_lzTag' = "forcing"
            /\ StdlibPublish_Go(u, "lz_apply")
            /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node,
                           StdlibPublish_bad>>
       ELSE /\ StdlibPublish_Bad("lazy_undefined")      \* :75 raise Undefined
            /\ StdlibPublish_Ret(u)
            /\ UNCHANGED StdlibPublish_lzTag
  /\ UNCHANGED StdlibPublish_lzField
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

\* :74 APPLY do_force_block (bytecode poll point, outside the try)
StdlibPublish_lz_apply(u) == StdlibPublish_Step(u, "lz_apply", "lz_try")

\* :46-49 read the closure, release it, enter the try and call it
StdlibPublish_lz_try(u) ==
  /\ StdlibPublish_At(u, "lz_try")
  /\ IF StdlibPublish_lzField = "thunk"
       THEN /\ StdlibPublish_lzField' = "unit"           \* :47 release
            /\ StdlibPublish_Go(u, "lz_thunk")
            /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node,
                           StdlibPublish_bad, StdlibPublish_lzTag>>
       ELSE \* memoised (fun () -> raise e): raises at once; handler :53-56
            /\ StdlibPublish_lzField' = "raise"
            /\ StdlibPublish_lzTag' = "lazy"             \* reset_to_lazy (obj.c:254-260)
            /\ StdlibPublish_Bad("lazy_stale_exn")
            /\ StdlibPublish_Ret(u)
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

\* :50-51 thunk returned: set field 0, update_to_forward (obj.c:262-268);
\* no poll between them (Obj.set_field, noalloc C call)
StdlibPublish_lz_ret(u) ==
  /\ StdlibPublish_At(u, "lz_thunk")
  /\ StdlibPublish_lzField' = "value"
  /\ StdlibPublish_lzTag' = IF StdlibPublish_lzTag = "forcing" THEN "forward"
                            ELSE StdlibPublish_lzTag   \* obj_update_tag fails (obj.c:242)
  /\ StdlibPublish_Go(u, "lz_poptrap")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

\* POPTRAP of the try (bytecode poll point inside the trap), return result
StdlibPublish_lz_exit(u) ==
  /\ StdlibPublish_At(u, "lz_poptrap")
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED StdlibPublish_bad
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

(***************************************************************************)
(* MC-12 sibling: the class cache of a class not under a functor           *)
(* (translclass.ml:1236-1249 Lifthenelse(lfield cached 0, (), update));    *)
(* make_class_store (camlinternalOO.ml:337-342) stores field 1 then 0.     *)
(***************************************************************************)
StdlibPublish_c_check(u) ==
  /\ StdlibPublish_At(u, "c_check")
  /\ StdlibPublish_Go(u, IF StdlibPublish_cache0 THEN "c_use" ELSE "c_init")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* translclass.ml:1270-1273 uses field 1 of the cache
StdlibPublish_c_use(u) ==
  /\ StdlibPublish_At(u, "c_use")
  /\ IF StdlibPublish_cache1 THEN UNCHANGED StdlibPublish_bad
     ELSE StdlibPublish_Bad("cache_half")
  /\ StdlibPublish_Ret(u)
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

StdlibPublish_c_init(u) == StdlibPublish_Step(u, "c_init", "c_store1")

StdlibPublish_c_store1(u) ==       \* camlinternalOO.ml:341
  /\ StdlibPublish_At(u, "c_store1")
  /\ StdlibPublish_cache1' = TRUE
  /\ StdlibPublish_Go(u, "c_store0")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ UNCHANGED StdlibPublish_cache0 /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

StdlibPublish_c_store0(u) ==       \* camlinternalOO.ml:342
  /\ StdlibPublish_At(u, "c_store0")
  /\ StdlibPublish_cache0' = TRUE
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED <<StdlibPublish_bad, StdlibPublish_cache1>>
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

(***************************************************************************)
(* D-33: Domain.DLS.get kLow (stdlib/domain.ml:161-180)                    *)
(***************************************************************************)
\* :162 maybe_grow returns the current array (kLow in range, :124-126; no
\* poll between get_dls_state and the return); :163 obj = st.(idx)
StdlibPublish_g_start(u) ==
  /\ StdlibPublish_At(u, "g_start")
  /\ LET obj == StdlibPublish_arrLow[StdlibPublish_dls]
     IN IF obj # StdlibPublish_None
          THEN /\ StdlibPublish_Ret(u)                     \* :164-165
               /\ UNCHANGED StdlibPublish_bad
          ELSE /\ StdlibPublish_Go(u, "g_init")              \* :167 init ()
               /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_bad,
                              StdlibPublish_snap, StdlibPublish_node>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :167-168 init () and Obj_opt.some (poll points); :178 st = get_dls_state ()
StdlibPublish_g_reread(u) ==
  /\ StdlibPublish_At(u, "g_init")
  /\ StdlibPublish_SetSnap(u, StdlibPublish_dls)
  /\ StdlibPublish_Go(u, "g_cas")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_bad, StdlibPublish_node>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :179 array_compare_and_set st idx obj new_obj (:152-159; no poll inside
\* for a non-float array); obj is none (:163-166)
StdlibPublish_g_cas(u) ==
  /\ StdlibPublish_At(u, "g_cas")
  /\ LET st == StdlibPublish_snap[u] IN
     IF StdlibPublish_arrLow[st] = StdlibPublish_None
       THEN /\ StdlibPublish_arrLow' = [StdlibPublish_arrLow EXCEPT ![st] = StdlibPublish_MyVal(u)]
            /\ StdlibPublish_dlsLogical' = StdlibPublish_MyVal(u)   \* :180 returns v
            /\ UNCHANGED StdlibPublish_bad
       ELSE \* :183-186 someone initialised it: return st.(idx)
            /\ UNCHANGED <<StdlibPublish_arrLow, StdlibPublish_dlsLogical, StdlibPublish_bad>>
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED <<StdlibPublish_dls, StdlibPublish_nArr, StdlibPublish_arrLarge>>
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ UNCHANGED core_vars

(***************************************************************************)
(* D-35: Domain.DLS.set kLow v (stdlib/domain.ml:144-149)                  *)
(***************************************************************************)
\* :145 st = maybe_grow idx (current array, no poll after the read)
StdlibPublish_s_start(u) ==
  /\ StdlibPublish_At(u, "s_start")
  /\ StdlibPublish_SetSnap(u, StdlibPublish_dls)
  /\ StdlibPublish_Go(u, "s_some")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_bad, StdlibPublish_node>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :149 Obj_opt.some (APPLY1, bytecode poll point), then st.(idx) <- ...
StdlibPublish_s_store(u) ==
  /\ StdlibPublish_At(u, "s_some")
  /\ StdlibPublish_arrLow' = [StdlibPublish_arrLow EXCEPT ![StdlibPublish_snap[u]] =
                                StdlibPublish_MyVal(u)]
  /\ StdlibPublish_dlsLogical' = StdlibPublish_MyVal(u)
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED <<StdlibPublish_dls, StdlibPublish_nArr, StdlibPublish_arrLarge, StdlibPublish_bad>>
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ UNCHANGED core_vars

(***************************************************************************)
(* First DLS.get/set on kHigh: maybe_grow (stdlib/domain.ml:122-142)       *)
(* The store of kHigh's own value afterwards is not modelled (it does not  *)
(* touch kLow).                                                            *)
(***************************************************************************)
\* :123-126. maybe_grow always binds st = get_dls_state () (:123), the
\* current array, also when it is already large enough and is returned
\* at once (:125) (MI-rtev-1).
StdlibPublish_h_read(u) ==
  /\ StdlibPublish_At(u, "h_read")
  /\ StdlibPublish_SetSnap(u, StdlibPublish_dls)
  /\ StdlibPublish_Go(u, IF StdlibPublish_arrLarge[StdlibPublish_dls]
                          THEN "idle"                    \* :125 idx < sz: return st
                          ELSE "h_alloc")
  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_bad,
                 StdlibPublish_node>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* :131 Array.make, :132 Array.blit (its APPLY polls before the copy), :139
\* compare_and_set_dls_state (noalloc): copy and CAS with no poll between
StdlibPublish_h_copycas(u) ==
  /\ StdlibPublish_At(u, "h_alloc")
  /\ StdlibPublish_nArr <= StdlibPublish_MaxArr
  /\ LET st == StdlibPublish_snap[u]
         a == StdlibPublish_nArr
     IN /\ StdlibPublish_arrLow' = [StdlibPublish_arrLow EXCEPT ![a] = StdlibPublish_arrLow[st]]
        /\ StdlibPublish_arrLarge' = [StdlibPublish_arrLarge EXCEPT ![a] = TRUE]
        /\ StdlibPublish_nArr' = a + 1
        /\ IF StdlibPublish_dls = st
             THEN /\ StdlibPublish_dls' = a                 \* :140 new_st
                  /\ StdlibPublish_Ret(u)
             ELSE /\ UNCHANGED StdlibPublish_dls           \* :141 retry
                  /\ StdlibPublish_Go(u, "h_read")
                  /\ UNCHANGED <<StdlibPublish_run, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node>>
  /\ UNCHANGED <<StdlibPublish_dlsLogical, StdlibPublish_bad>>
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_lz /\ StdlibPublish_UC_cache /\ UNCHANGED core_vars

(***************************************************************************)
(* Faults (brief 3.3)                                                      *)
(***************************************************************************)
\* Systhread preemption (or a signal handler / finaliser / memprof callback
\* running OCaml code) at a poll point: another thread of the domain runs.
StdlibPublish_FaultPreempt(u, w) ==
  /\ StdlibPublish_Runs(u)
  /\ StdlibPublish_pc[u] \in StdlibPublish_PollPts
  /\ w \in StdlibPublish_ThOf(StdlibPublish_Dom(u)) \ {u}
  /\ StdlibPublish_run' = [StdlibPublish_run EXCEPT ![StdlibPublish_Dom(u)] = w]
  /\ UNCHANGED <<StdlibPublish_pc, StdlibPublish_nops, StdlibPublish_snap, StdlibPublish_node, StdlibPublish_bad>>
  /\ StdlibPublish_UC_shared /\ UNCHANGED core_vars

\* Asynchronous exception at a poll point inside an operation: unwind.
\* What the unwind leaves behind, per poll point:
StdlibPublish_FaultAsyncRaise(u) ==
  /\ StdlibPublish_Runs(u)
  /\ StdlibPublish_pc[u] \in StdlibPublish_PollPts \ {"idle"}
  /\ LET l == StdlibPublish_pc[u] IN
     \* inside do_force_block's try: handler :53-56 memoises the raise and
     \* resets the tag; at lz_poptrap the tag is already Forward, so
     \* reset_to_lazy's obj_update_tag fails (obj.c:242) and the Forward
     \* block keeps the raising closure in field 0
     /\ IF l \in {"lz_thunk", "lz_poptrap"}
          THEN /\ StdlibPublish_lzField' = "raise"
               /\ StdlibPublish_lzTag' = IF StdlibPublish_lzTag = "forcing" THEN "lazy"
                                         ELSE StdlibPublish_lzTag
          \* lz_apply: outside the try, the tag stays Forcing; oo_build: the
          \* node stays linked with data Empty; others leave nothing behind
          ELSE StdlibPublish_UC_lz
  /\ StdlibPublish_Ret(u)
  /\ UNCHANGED StdlibPublish_bad
  /\ StdlibPublish_UC_oo /\ StdlibPublish_UC_cache /\ StdlibPublish_UC_dls /\ UNCHANGED core_vars

StdlibPublish_Fault ==
  \E u \in StdlibPublish_Th :
    \/ \E w \in StdlibPublish_Th : StdlibPublish_FaultPreempt(u, w)
    \/ StdlibPublish_FaultAsyncRaise(u)

(***************************************************************************)
(* Next                                                                    *)
(***************************************************************************)
StdlibPublish_ThreadStep(u) ==
  \/ \E k \in StdlibPublish_Ops : StdlibPublish_Begin(u, k)
  \/ StdlibPublish_oo_walk(u) \/ StdlibPublish_oo_check(u) \/ StdlibPublish_oo_alloc(u)
  \/ StdlibPublish_oo_link(u) \/ StdlibPublish_oo_fill(u)
  \/ StdlibPublish_lz_tag(u) \/ StdlibPublish_lz_call(u) \/ StdlibPublish_lz_cas(u)
  \/ StdlibPublish_lz_apply(u) \/ StdlibPublish_lz_try(u) \/ StdlibPublish_lz_ret(u)
  \/ StdlibPublish_lz_exit(u)
  \/ StdlibPublish_c_check(u) \/ StdlibPublish_c_use(u) \/ StdlibPublish_c_init(u)
  \/ StdlibPublish_c_store1(u) \/ StdlibPublish_c_store0(u)
  \/ StdlibPublish_g_start(u) \/ StdlibPublish_g_reread(u) \/ StdlibPublish_g_cas(u)
  \/ StdlibPublish_s_start(u) \/ StdlibPublish_s_store(u)
  \/ StdlibPublish_h_read(u) \/ StdlibPublish_h_copycas(u)

StdlibPublish_Next == \E u \in StdlibPublish_Th : StdlibPublish_ThreadStep(u)

\* No liveness property in this module.
StdlibPublish_Fairness == TRUE

(***************************************************************************)
(* Invariants. Brief 5 NoHalfBuiltVisible, one per ledger row.             *)
(***************************************************************************)
\* D-32: no evaluator reads a linked class-table node whose data is Empty
StdlibPublish_NoOOHalfBuilt == "oo_assert" \notin StdlibPublish_bad
\* D-34: no randomised create sees the lazy in Forcing (Undefined), a
\* memoised stale exception, or a Forward block holding the raiser
StdlibPublish_NoLazyHalfBuilt ==
  StdlibPublish_bad \cap {"lazy_undefined", "lazy_stale_exn", "lazy_confused"} = {}
\* the three D-34 outcomes separately (diagnosis runs)
StdlibPublish_NoLazyUndefined == "lazy_undefined" \notin StdlibPublish_bad
StdlibPublish_NoLazyStaleExn == "lazy_stale_exn" \notin StdlibPublish_bad
\* MC-12 candidate (bytecode POPTRAP): a Forward lazy never holds the raiser
StdlibPublish_NoLazyConfused == "lazy_confused" \notin StdlibPublish_bad
\* sibling (expected to hold): the class cache is filled before it is published
StdlibPublish_CacheFilledBeforeVisible == "cache_half" \notin StdlibPublish_bad
\* D-33 / D-35: the last value DLS.get established by its initialiser or
\* DLS.set stored is in the domain's live DLS array
StdlibPublish_DlsNoLostUpdate ==
  StdlibPublish_dlsLogical # StdlibPublish_None =>
    StdlibPublish_arrLow[StdlibPublish_dls] = StdlibPublish_dlsLogical
StdlibPublish_NoHalfBuiltVisible ==
  /\ StdlibPublish_NoOOHalfBuilt /\ StdlibPublish_NoLazyHalfBuilt
  /\ StdlibPublish_CacheFilledBeforeVisible /\ StdlibPublish_DlsNoLostUpdate

\* Structural: the running thread of a domain belongs to it
StdlibPublish_RunOwn ==
  \A d \in StdlibPublish_Doms :
    StdlibPublish_run[d] = "none" \/ StdlibPublish_run[d] \in StdlibPublish_ThOf(d)
\* Structural: the live DLS array has a slot for kLow and arrays only grow
StdlibPublish_DlsLive == StdlibPublish_dls < StdlibPublish_nArr
=============================================================================
