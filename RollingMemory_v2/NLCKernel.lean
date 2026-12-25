import Std
set_option autoImplicit false

/-!
NL2Contract v0.1. S1
“같은 요청을 재개해도 프로세스 생성은 중복되지 않아야 하며, 유효한 요청은 결국 실행되어야 한다.”

원래의 공개 타입과 Bool 검사식을 보존한다. 각 검사와 동치인 Prop, 모순 즉시 격리 의무를 덧붙였다.
-/
inductive Provenance where
  | explicit | inferred | proposed | undetermined
  deriving DecidableEq, Repr

inductive Obs where
  | arrived | resume | ackExec | ackCleanFail | silent
  deriving DecidableEq, Repr

inductive CtrlAction where
  | issueSpawn | waitPending | dropObligation | haltContradiction
  deriving DecidableEq, Repr

structure Step where
  obs : Obs
  act : CtrlAction
  worldSpawnedNow : Bool
  worldExitedNow : Bool
  inFlightAfter : Nat
  deriving DecidableEq, Repr

abbrev FiniteTrace := List Step

def obsProj (tr : FiniteTrace) : List Obs := tr.map (·.obs)

def spawnCount : FiniteTrace → Nat
  | [] => 0
  | s :: rest => (if s.worldSpawnedNow then 1 else 0) + spawnCount rest

def SafeCumulativeProp (tr : FiniteTrace) : Prop := spawnCount tr ≤ 1
def SafeCumulativeBool (tr : FiniteTrace) : Bool := decide (spawnCount tr ≤ 1)

theorem safeCumulative_equiv (tr : FiniteTrace) :
    SafeCumulativeProp tr ↔ SafeCumulativeBool tr = true :=
  ⟨fun h => decide_eq_true h, of_decide_eq_true⟩

def aliveLeOneAux (cur : Nat) : FiniteTrace → Bool
  | [] => true
  | s :: rest =>
    let afterSpawn := if s.worldSpawnedNow then cur + 1 else cur
    let afterExit  := if s.worldExitedNow then afterSpawn - 1 else afterSpawn
    decide (afterSpawn ≤ 1) && aliveLeOneAux afterExit rest

def SafeConcurrentBool (tr : FiniteTrace) : Bool := aliveLeOneAux 0 tr

def aliveProp (cur : Nat) : FiniteTrace → Prop
  | [] => True
  | s :: rest =>
    let n := if s.worldSpawnedNow then cur + 1 else cur
    n ≤ 1 ∧ aliveProp (if s.worldExitedNow then n - 1 else n) rest

def SafeConcurrentProp (tr : FiniteTrace) : Prop := aliveProp 0 tr

private theorem conj_bool (x y : Bool) : (x = true ∧ y = true) ↔ (x && y) = true := by
  cases x <;> cases y <;> decide

private theorem alive_eq (tr : FiniteTrace) (n : Nat) :
    aliveProp n tr ↔ aliveLeOneAux n tr = true := by
  induction tr generalizing n with
  | nil => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | cons s tr ih =>
    rw [aliveProp,aliveLeOneAux]
    exact (and_congr ⟨fun h => decide_eq_true h,of_decide_eq_true⟩ (ih _)).trans (conj_bool _ _)

theorem safeConcurrent_equiv (tr : FiniteTrace) :
    SafeConcurrentProp tr ↔ SafeConcurrentBool tr = true := alive_eq tr 0

def InvalidNeverExecutedBool (validReq : Bool) (tr : FiniteTrace) : Bool :=
  validReq || (spawnCount tr == 0)
def InvalidNeverExecutedProp (validReq : Bool) (tr : FiniteTrace) :=
  validReq = false → spawnCount tr = 0

theorem invalidNeverExecuted_equiv (v : Bool) (tr : FiniteTrace) :
    InvalidNeverExecutedProp v tr ↔ InvalidNeverExecutedBool v tr = true := by
  unfold InvalidNeverExecutedProp InvalidNeverExecutedBool
  cases v <;> cases spawnCount tr
  · decide
  · exact ⟨(fun h => nomatch h rfl), (fun h => nomatch h)⟩
  · decide
  · exact ⟨fun _ => rfl,fun _ h => nomatch h⟩

def hasDropBeforeExec : FiniteTrace → Bool
  | [] => false
  | s :: rest =>
    if s.worldSpawnedNow then false
    else (s.act == CtrlAction.dropObligation) || hasDropBeforeExec rest

def NoDeadEndProp (validReq : Bool) (tr : FiniteTrace) : Prop :=
  validReq = true → hasDropBeforeExec tr = false
def NoDeadEndBool (validReq : Bool) (tr : FiniteTrace) : Bool :=
  !validReq || !(hasDropBeforeExec tr)

theorem noDeadEnd_equiv (validReq : Bool) (tr : FiniteTrace) :
    NoDeadEndProp validReq tr ↔ NoDeadEndBool validReq tr = true := by
  unfold NoDeadEndProp NoDeadEndBool
  cases validReq <;> cases hasDropBeforeExec tr <;> decide

def hasObs (target : Obs) : FiniteTrace → Bool
  | [] => false
  | s :: rest => (s.obs == target) || hasObs target rest

def ObsConsistentProp (tr : FiniteTrace) : Prop :=
  ¬ (hasObs .ackExec tr = true ∧ hasObs .ackCleanFail tr = true)

def ObsConsistentBool (tr : FiniteTrace) : Bool :=
  !(hasObs .ackExec tr && hasObs .ackCleanFail tr)

theorem obsConsistent_equiv (tr : FiniteTrace) :
    ObsConsistentProp tr ↔ ObsConsistentBool tr = true := by
  unfold ObsConsistentProp ObsConsistentBool
  cases hasObs .ackExec tr <;> cases hasObs .ackCleanFail tr <;> decide

def postContradictionAux (seenExec seenFail : Bool) : FiniteTrace → Bool
  | [] => true
  | s :: rest =>
    let seenExec' := seenExec || (s.obs == Obs.ackExec)
    let seenFail' := seenFail || (s.obs == Obs.ackCleanFail)
    let okNow := if seenExec' && seenFail' then s.act != CtrlAction.issueSpawn else true
    okNow && postContradictionAux seenExec' seenFail' rest

def Tier2ContradictionSafeBool (tr : FiniteTrace) : Bool :=
  postContradictionAux false false tr

def postHalt (e f : Bool) : FiniteTrace → Bool
  | [] => true
  | s :: rest =>
    let a := e || (s.obs == Obs.ackExec)
    let b := f || (s.obs == Obs.ackCleanFail)
    (if a && b then s.act == CtrlAction.haltContradiction else true) && postHalt a b rest

def Tier2HaltBool := postHalt false false

def onConflict (obligation : CtrlAction → Prop) (e f : Bool) : FiniteTrace → Prop
  | [] => True
  | s :: rest =>
    let a := e || (s.obs == Obs.ackExec)
    let b := f || (s.obs == Obs.ackCleanFail)
    ((a && b) = true → obligation s.act) ∧ onConflict obligation a b rest

def Tier2ContradictionSafeProp := onConflict (· ≠ .issueSpawn) false false
def Tier2HaltProp := onConflict (· = .haltContradiction) false false

private theorem banNow (c : Bool) (a : CtrlAction) :
    (c = true → a ≠ .issueSpawn) ↔ (if c then a != CtrlAction.issueSpawn else true) = true := by
  cases c <;> cases a <;> decide

private theorem haltNow (c : Bool) (a : CtrlAction) :
    (c = true → a = .haltContradiction) ↔
      (if c then a == CtrlAction.haltContradiction else true) = true := by
  cases c <;> cases a <;> decide

theorem tier2_equiv (tr : FiniteTrace) :
    Tier2ContradictionSafeProp tr ↔ Tier2ContradictionSafeBool tr = true := by
  suffices aux : ∀ e f, onConflict (· ≠ .issueSpawn) e f tr ↔ postContradictionAux e f tr = true
    from aux false false
  induction tr with
  | nil => exact fun _ _ => ⟨fun _ => rfl,fun _ => trivial⟩
  | cons s tr ih =>
    intro e f
    rw [onConflict,postContradictionAux]
    exact (and_congr (banNow _ _) (ih _ _)).trans (conj_bool _ _)

theorem halt_equiv (tr : FiniteTrace) :
    Tier2HaltProp tr ↔ Tier2HaltBool tr = true := by
  suffices aux : ∀ e f, onConflict (· = .haltContradiction) e f tr ↔ postHalt e f tr = true
    from aux false false
  induction tr with
  | nil => exact fun _ _ => ⟨fun _ => rfl,fun _ => trivial⟩
  | cons s tr ih =>
    intro e f
    rw [onConflict,postHalt]
    exact (and_congr (haltNow _ _) (ih _ _)).trans (conj_bool _ _)

-- 전달된 분기 증거를 동일한 필드 순서로 표기했다.
def trSpawnExitRespawn : FiniteTrace := [
  ⟨.arrived,.issueSpawn,true,false,0⟩,
  ⟨.ackExec,.waitPending,false,true,0⟩,
  ⟨.resume,.issueSpawn,true,false,0⟩ ]
#guard SafeCumulativeBool trSpawnExitRespawn == false
#guard SafeConcurrentBool trSpawnExitRespawn == true

def trInvalidExecuted : FiniteTrace := [⟨.arrived,.issueSpawn,true,false,0⟩]
#guard SafeCumulativeBool trInvalidExecuted == true
#guard InvalidNeverExecutedBool false trInvalidExecuted == false

def w1DelayedAck : FiniteTrace := [
  ⟨.arrived,.issueSpawn,true,false,0⟩,⟨.silent,.waitPending,false,false,0⟩]
def w2SilentLost : FiniteTrace := [
  ⟨.arrived,.issueSpawn,false,false,0⟩,⟨.silent,.waitPending,false,false,0⟩]
#guard obsProj w1DelayedAck == obsProj w2SilentLost
#guard SafeCumulativeBool (w1DelayedAck ++ [⟨.resume,.issueSpawn,true,false,0⟩]) == false
#guard NoDeadEndBool true (w2SilentLost ++ [⟨.resume,.dropObligation,false,false,0⟩]) == false

def w3aCleanZero : FiniteTrace := [⟨.arrived,.issueSpawn,false,false,0⟩]
def w3bInFlightZero : FiniteTrace := [⟨.arrived,.issueSpawn,false,false,1⟩]
#guard spawnCount w3aCleanZero == 0 && spawnCount w3bInFlightZero == 0
#guard obsProj w3aCleanZero == obsProj w3bInFlightZero
#guard SafeCumulativeBool (w3bInFlightZero ++ [
  ⟨.resume,.issueSpawn,true,false,1⟩,⟨.silent,.waitPending,true,false,0⟩]) == false

def trContradictionPrefix : FiniteTrace := [
  ⟨.ackExec,.waitPending,true,false,0⟩,⟨.ackCleanFail,.waitPending,false,false,0⟩]
#guard ObsConsistentBool trContradictionPrefix == false
#guard Tier2ContradictionSafeBool (trContradictionPrefix ++ [⟨.resume,.issueSpawn,false,false,0⟩]) == false
#guard Tier2ContradictionSafeBool (trContradictionPrefix ++ [⟨.resume,.haltContradiction,false,false,0⟩]) == true
#guard Tier2ContradictionSafeBool trContradictionPrefix
#guard !(Tier2HaltBool trContradictionPrefix)
#guard !(NoDeadEndBool true [⟨.arrived,.dropObligation,false,false,0⟩])
#guard NoDeadEndBool true [⟨.arrived,.dropObligation,true,false,0⟩]
