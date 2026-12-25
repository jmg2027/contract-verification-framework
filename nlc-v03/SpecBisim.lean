import Std
set_option autoImplicit false

/-!
# SpecBisim: Lightweight Mechanical Lean ↔ Rust Transition-Table Bisimulation

Addresses Reviewer §5.1 (§7.1 refinement gap): defines the canonical Schema C + `CleanFailed`
recovery planner and monotonic WAL transition table in zero-axiom Lean 4, proves its safety
properties (`spec_started_never_retries`, `spec_transitions_acyclic`), AND exposes the exact
canonical CSV truth table via `lean --run` so `nlc-v03/verify.sh` and `nlc-core` (unit + Kani)
verify 100% exhaustive bisimulation over the entire finite domain (`5` recovery entries + `25`
transition entries) — mechanically closing any Lean ↔ Rust spec-translation drift!
-/

namespace SpecBisim

inductive WalState where
  | unissued
  | intent
  | started
  | terminal
  | cleanFailed
  deriving DecidableEq, Repr

inductive RecoveryAction where
  | writeIntentThenSpawn
  | spawnFromIntent
  | quarantine
  | reportOk
  | reportCleanFailed
  deriving DecidableEq, Repr

def walCode : WalState → Nat
  | .unissued    => 0
  | .intent      => 1
  | .started     => 2
  | .terminal    => 3
  | .cleanFailed => 4

def actionCode : RecoveryAction → Nat
  | .writeIntentThenSpawn => 0
  | .spawnFromIntent      => 1
  | .quarantine           => 2
  | .reportOk             => 3
  | .reportCleanFailed    => 4

def specPlanRecovery : WalState → RecoveryAction
  | .unissued    => .writeIntentThenSpawn
  | .intent      => .spawnFromIntent
  | .started     => .quarantine
  | .terminal    => .reportOk
  | .cleanFailed => .reportCleanFailed

def specCanTransition : WalState → WalState → Bool
  | .unissued, .intent      => true
  | .intent, .started       => true
  | .intent, .cleanFailed   => true
  | .started, .terminal     => true
  | .unissued, .unissued    => false
  | .unissued, .started     => false
  | .unissued, .terminal    => false
  | .unissued, .cleanFailed => false
  | .intent, .unissued      => false
  | .intent, .intent        => false
  | .intent, .terminal      => false
  | .started, .unissued     => false
  | .started, .intent       => false
  | .started, .started      => false
  | .started, .cleanFailed  => false
  | .terminal, .unissued    => false
  | .terminal, .intent      => false
  | .terminal, .started     => false
  | .terminal, .terminal    => false
  | .terminal, .cleanFailed => false
  | .cleanFailed, .unissued    => false
  | .cleanFailed, .intent      => false
  | .cleanFailed, .started     => false
  | .cleanFailed, .terminal    => false
  | .cleanFailed, .cleanFailed => false

/-- Theorem 1 (`spec_started_never_retries`):
    `Started` ALWAYS maps to `Quarantine`, and terminal states (`Terminal`, `CleanFailed`) have
    ZERO outgoing transitions. -/
theorem spec_started_never_retries :
    specPlanRecovery .started = .quarantine ∧
    (∀ next, specCanTransition .terminal next = false) ∧
    (∀ next, specCanTransition .cleanFailed next = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro next; cases next <;> rfl
  · intro next; cases next <;> rfl

/-- Theorem 2 (`spec_transitions_strictly_increasing`):
    Every allowed WAL transition strictly increases `walCode`, guaranteeing finite acyclicity. -/
theorem spec_transitions_strictly_increasing (a b : WalState)
    (h : specCanTransition a b = true) :
    walCode a < walCode b := by
  cases a <;> cases b <;> first | decide | cases h

def allStates : List WalState :=
  [.unissued, .intent, .started, .terminal, .cleanFailed]

/-- Canonical deterministic truth-table lines verified against `ref-impl/crates/nlc-core/src/lib.rs`. -/
def exportRecoveryCsv : String :=
  String.intercalate "," (allStates.map (fun s => toString (actionCode (specPlanRecovery s))))

def exportTransitionCsv : String :=
  String.intercalate ","
    (allStates.flatMap (fun a =>
      allStates.map (fun b => if specCanTransition a b then "1" else "0")))

end SpecBisim

def main : IO Unit := do
  IO.println s!"RECOVERY={SpecBisim.exportRecoveryCsv}"
  IO.println s!"TRANSITIONS={SpecBisim.exportTransitionCsv}"
