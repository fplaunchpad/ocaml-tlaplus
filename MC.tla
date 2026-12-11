--------------------------------- MODULE MC ---------------------------------
(***************************************************************************)
(* Model-checking layer for the OCaml runtime suite.                       *)
(*                                                                         *)
(* Bounds only the fault-injection actions of modeling brief §3.3, one     *)
(* counter per fault class (base.tla Fault_<class>):                       *)
(*   threadCreate  pthread_create fails (domain thread, backup thread)     *)
(*   malloc        allocation failure on a reported-error path             *)
(*   terminate     a domain's function returns/raises at any point         *)
(*   asyncExn      an asynchronous exception at a poll point               *)
(*   preempt       a systhread switch at a poll point                      *)
(*   signal        a POSIX signal arrives                                  *)
(*   fork          Unix.fork                                               *)
(* Every normal (reactive or workload) step of base.tla passes through     *)
(* unbounded; workloads are bounded inside the modules by their own        *)
(* constants (e.g. MajorGC_MaxCycles, Memprof_MaxEntries, *_MaxOps).       *)
(***************************************************************************)
EXTENDS base

CONSTANTS
    MaxThreadCreate, MaxMalloc, MaxTerminate, MaxAsyncExn,
    MaxPreempt, MaxSignal, MaxFork,
    MCLiveThr      \* domain threads that may be spawned (workload bound)

VARIABLE faultCounters
faultVars == <<faultCounters>>
mcVars == <<vars, faultCounters>>

FaultClasses == {"threadCreate", "malloc", "terminate", "asyncExn",
                 "preempt", "signal", "fork"}
FaultMax == [threadCreate |-> MaxThreadCreate, malloc |-> MaxMalloc,
             terminate |-> MaxTerminate, asyncExn |-> MaxAsyncExn,
             preempt |-> MaxPreempt, signal |-> MaxSignal, fork |-> MaxFork]

Bump(c) == /\ faultCounters[c] < FaultMax[c]
           /\ faultCounters' = [faultCounters EXCEPT ![c] = @ + 1]

MCFault_threadCreate == Bump("threadCreate") /\ Fault_threadCreate
MCFault_malloc       == Bump("malloc")       /\ Fault_malloc
MCFault_terminate    == Bump("terminate")    /\ Fault_terminate
MCFault_asyncExn     == Bump("asyncExn")     /\ Fault_asyncExn
MCFault_preempt      == Bump("preempt")      /\ Fault_preempt
MCFault_signal       == Bump("signal")       /\ Fault_signal
MCFault_fork         == Bump("fork")         /\ Fault_fork

MCInit ==
  /\ Init
  /\ faultCounters = [c \in FaultClasses |-> 0]

MCNext ==
  \/ NormalNext /\ UNCHANGED faultVars
  \/ MCFault_threadCreate \/ MCFault_malloc \/ MCFault_terminate
  \/ MCFault_asyncExn \/ MCFault_preempt \/ MCFault_signal \/ MCFault_fork

MCSpec == MCInit /\ [][MCNext]_mcVars

\* Liveness: fault counters stay (faults stop once spent); fairness only on
\* non-fault steps (base.tla Fairness, with each assumption's code citation
\* in Core.tla / the module).
LiveSpec == MCSpec /\ Fairness

\* State constraint for safety configs (never used with LiveSpec):
\*  - workload: threads outside MCLiveThr are never spawned;
\*  - once the process has exited (Exit module), nothing further happens in
\*    it (Exit fragment, "Core change requests" 1: Core is not yet gated).
MCConstraint ==
  /\ \A t \in Thr \ MCLiveThr : pc[t] = "unborn"
  /\ ("Exit" \in Enabled => Exit_proc # "dead")

MCTypeOK == TypeOK /\ faultCounters \in [FaultClasses -> Nat]

(***************************************************************************)
(* Invariant groups                                                        *)
(***************************************************************************)
\* Structural: modeling errors, must hold in every configuration
StructuralCore == Core_LeaderConsistent /\ Core_ActiveIsRunning

\* Scenario properties (brief §5) are named in the cfgs directly:
\*  S1  StwVisitsAllOwnedState, DomainEventsPaired, MinorGC_NoDanglingRoot,
\*      MinorGC_RemovedRootUnlisted, Memprof_TablesVisitedAtCycleEnd
\*  S2  MajorGC_PhaseRule, MajorGC_PhaseLeftAtZero, MajorGC_CountersExact;
\*      liveness MajorGC_MajorCycleProgress
\*  S3  NonBlock_NoGcInsideNoGcRegion
\*  S4  MinorGC_NoDanglingRoot, MinorGC_PromotedOnce, MinorGC_ForwardTargetType
\*  S5  MajorGC_EpheKeyLiveOrNone (+ MC-5 EpheCheckLiveOrNone, EpheDataLiveOrNone)
\*  S6  Fibers_ScannedStackOwned
\*  S7  Exit_NoDoubleFreeSigStack, Exit_NoSignalOnFreedStack, ... (Exit_*)
\*  S8  Signals_*; liveness Signals_SignalEventuallyHandled
\*  S9  Memprof_IndexInBounds, Memprof_ConfigValidWhenRead,
\*      Memprof_StatusMonotone, Memprof_DiscardOnce
\*  S10 ForkChild_*; liveness ForkChild_ChildJoinOrDestroyTerminates
\*  S11 RuntimeEvents_LifecycleEventsBalanced, RuntimeEvents_CursorSnapshotComplete;
\*      liveness RuntimeEvents_CursorEventuallyValid
\*  S12 StdlibPublish_NoHalfBuiltVisible
=============================================================================
