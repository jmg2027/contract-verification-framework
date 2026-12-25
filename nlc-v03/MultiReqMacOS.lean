import T4v3Cert
set_option autoImplicit false

/-!
# MultiReqMacOS: Real Mac Studio APFS Multi-Request Plant Certified in `T4v3`

Bridges our frozen single-request recovery model (`nlc-v02`) and our real Mac Studio APFS
empirical measurements (`ref-impl` release benchmark, bundled SQLite 3.54.1) into `T4v3`
with consistent zero-double-count cost accounting and observable contention feedback (`O = Bool`):

- **Measured Mac Studio APFS latencies (`µs`, `scale = 1`)**:
  - `cCache = 93` (`synchronous=NORMAL` `Intent` commit)
  - `cFsync = 3784` (`synchronous=FULL, fullfsync=ON, checkpoint_fullfsync=ON`, real `F_FULLFSYNC`)
  - `cFlock = 95` (`open + flock(LOCK_EX|LOCK_NB) + close`)
  - `cSpawnBase = 18420` (measured `c_spawn_e2e = 26176` minus `2*cFsync + cCache + cFlock = 7756`)
  - `cQuar = 1000000` (1.0s conservative operator quarantine incident cost)
- **Consistent per-request costs (no double-counting of `2 * cFsync` on pre-`Started` crash!)**:
  - `cleanOk`: Schema B = `2*cFsync + cFlock + cSpawnBase = 26083 µs`; Schema C = `26176 µs` (= measured `c_spawn_e2e`)
  - `preSpawnCrash` (crash before `Started`, 0 child `cFsync`s):
    - Schema B: `cFsync + cFlock + cQuar = 1003879 µs` (wrote `Issued`, must quarantine)
    - Schema C: `cCache + cFlock + baseC = 26364 µs` (wrote `Intent` + safe full retry)
- **Feedback observation (`O = Bool`)**: host observes a contention signal (`true` in `Busy`, `false` in `Calm`)
  BEFORE acting, so `DualChecked` bounds ALL reachable-legal feedback policies of ARBITRARY memory `M`!

Theorems proved (ZERO axioms on Lean 4.16.0 and 4.33.1):
1. `schemaB_certified`: Infinite-horizon safety + `1 µs` ε-slack nominal `[28527, 28528] µs` and worst `1003879 µs`.
2. `schemaC_certified`: Infinite-horizon safety + `1 µs` ε-slack nominal `[26176, 26177] µs` and worst `26364 µs`.
3. `correlated_dual_certified` & `schemaC_primal_dual_gap`: Global Bellman/LP Dual lower bound `g* = 26106 µs`
   over **ALL reachable-legal feedback policies of ARBITRARY memory `M`** (even seeing `Regime`!),
   proving 0-bit Schema C is within **71 µs (< 0.28%)** of the unbounded-memory optimum!
4. `schemaC_dominates_schemaB_correlated`: Strict infinite-horizon α-BWC dominance at α = 1/1000 (0.1%).
5. `schemaC_dominates_schemaB_zero_crash_bwc`: Even on a **0%-nominal-crash** plant, Schema C strictly
   dominates Schema B in infinite-horizon α-BWC at **α = 1/10000 (0.01%)**!
-/

namespace MultiReqMacOS

open T4v3

inductive Regime where
  | calm
  | busy
  deriving DecidableEq, Repr

inductive Outcome where
  | cleanOk
  | preSpawnCrash
  deriving DecidableEq, Repr

abbrev Event := Outcome × Bool

inductive Action where
  | schemaA
  | schemaB
  | schemaC
  deriving DecidableEq, Repr

def events : List Event :=
  [(.cleanOk, false), (.cleanOk, true), (.preSpawnCrash, false), (.preSpawnCrash, true)]

theorem events_cover (e : Event) : e ∈ events := by
  obtain ⟨out, fl⟩ := e
  cases out <;> cases fl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-! ### Consistent Empirical Mac Studio APFS Costs (`µs`, `ref-impl bench`) -/

def cCache     : Nat := 93
def cFsync     : Nat := 3784
def cFlock     : Nat := 95
def cSpawnBase : Nat := 18420   -- c_spawn_e2e (26176) - (2*cFsync + cCache + cFlock = 7756)
def cQuar      : Nat := 1000000

def baseB : Nat := 2 * cFsync + cFlock + cSpawnBase          -- 26083 µs
def baseC : Nat := 2 * cFsync + cCache + cFlock + cSpawnBase -- 26176 µs (exact measured E2E)

def actionLegal : Action → Bool
  | .schemaA => false
  | .schemaB => true
  | .schemaC => true

def actionPrice (e : Event) (a : Action) : Nat :=
  match e.1 with
  | .cleanOk =>
    match a with
    | .schemaA => cFsync + cFlock + cSpawnBase
    | .schemaB => baseB
    | .schemaC => baseC
  | .preSpawnCrash =>
    match a with
    | .schemaA => cFsync + cFlock + cQuar
    | .schemaB => cFsync + cFlock + cQuar  -- 1003879 µs (Issued committed, crashed before child done -> quarantine)
    | .schemaC => cCache + cFlock + baseC  -- 26364 µs (Intent cached + safe retry; zero double-count of cFsync!)

def nextRegime (r : Regime) (fl : Bool) : Regime :=
  match r with
  | .calm => if fl then .busy else .calm
  | .busy => if fl then .calm else .busy

def regimeSignal : Regime → Bool
  | .calm => false
  | .busy => true

def corrWeight (r : Regime) (e : Event) : Nat :=
  match r with
  | .calm =>
    match e.1 with
    | .cleanOk => if e.2 then 100 else 900
    | .preSpawnCrash => 0
  | .busy =>
    match e.1 with
    | .cleanOk => if e.2 then 297 else 693
    | .preSpawnCrash => if e.2 then 3 else 7

/-- Correlated multi-request Mac Studio APFS Plant exposing contention feedback `O = Bool`
    (`observe r _ = regimeSignal r`), so competing policies `Policy M Bool Action` can use
    arbitrary feedback memory `M`! -/
def corrPlant : Plant Regime Event Bool Action where
  init     := .calm
  alphabet := events
  den      := 1000
  scale    := 1
  observe  := fun r _ => regimeSignal r
  weight   := corrWeight
  move     := fun r e _ => nextRegime r e.2
  price    := fun _ e a => actionPrice e a
  legal    := fun _ _ a => actionLegal a

def policyB : Policy Unit Bool Action where
  init   := ()
  update := fun _ _ => ()
  output := fun _ => .schemaB

def policyC : Policy Unit Bool Action where
  init   := ()
  update := fun _ _ => ()
  output := fun _ => .schemaC

def graphB : Graph (Regime × Unit) Event := close corrPlant policyB
def graphC : Graph (Regime × Unit) Event := close corrPlant policyC

def invStates : List (Regime × Unit) := [(.calm, ()), (.busy, ())]

/-- Compact 1 µs ε-Slack Primal Certificate for Schema B (`[28527, 28528] µs`, worst `1003879 µs`). -/
def certB : Cert (Regime × Unit) Event where
  inv     := invStates
  low     := 28527
  high    := 28528
  hLo     := fun s => match s.1 with | .calm => 0 | .busy => 24445
  hHi     := fun s => match s.1 with | .calm => 0 | .busy => 24445
  worstLo := 1003879
  worstHi := 1003879
  bias    := fun _ => 0
  bound   := 24445
  lead    := []
  cycle   := [(.preSpawnCrash, false)]

/-- Compact 1 µs ε-Slack Primal Certificate for Schema C (`[26176, 26177] µs`, worst `26364 µs`). -/
def certC : Cert (Regime × Unit) Event where
  inv     := invStates
  low     := 26176
  high    := 26177
  hLo     := fun s => match s.1 with | .calm => 0 | .busy => 5
  hHi     := fun s => match s.1 with | .calm => 0 | .busy => 5
  worstLo := 26364
  worstHi := 26364
  bias    := fun _ => 0
  bound   := 5
  lead    := []
  cycle   := [(.preSpawnCrash, false)]

theorem verifyB_ok : verify graphB certB = true := rfl
theorem verifyC_ok : verify graphC certC = true := rfl

theorem schemaB_certified : Checked graphB certB :=
  sound events_cover verifyB_ok

theorem schemaC_certified : Checked graphC certC :=
  sound events_cover verifyC_ok

/-- Global Bellman/LP Dual Certificate (`gStar = 26106 µs`, `pot(Calm) = 0, pot(Busy) = 237`)
    over ALL reachable-legal feedback policies `Policy M Bool Action` of ARBITRARY memory `M`! -/
def dualCertCorr : DualCert Regime where
  invW  := [.calm, .busy]
  gStar := 26106
  pot   := fun r => match r with | .calm => 0 | .busy => 237
  bound := 237

private theorem dual_bellman_calm (a : Action) (hleg : actionLegal a = true) :
    corrPlant.den * (dualCertCorr.gStar + dualCertCorr.pot .calm) ≤
      tot events (fun x => corrWeight .calm x * (actionPrice x a + dualCertCorr.pot (nextRegime .calm x.2))) := by
  cases a with
  | schemaA => cases hleg
  | schemaB => decide
  | schemaC => decide

private theorem dual_bellman_busy (a : Action) (hleg : actionLegal a = true) :
    corrPlant.den * (dualCertCorr.gStar + dualCertCorr.pot .busy) ≤
      tot events (fun x => corrWeight .busy x * (actionPrice x a + dualCertCorr.pot (nextRegime .busy x.2))) := by
  cases a with
  | schemaA => cases hleg
  | schemaB => decide
  | schemaC => decide

theorem correlated_dual_certified : DualChecked corrPlant dualCertCorr := by
  refine ⟨List.Mem.head _, ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro w _
    cases w <;> decide
  · intro w _
    cases w <;> decide
  · intro w _ x _ _
    obtain ⟨_, fl⟩ := x
    cases w <;> cases fl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.head _
  · intro w _ f hfleg
    cases w with
    | calm =>
      have hact : actionLegal (f false) = true := hfleg (.cleanOk, false)
      exact dual_bellman_calm (f false) hact
    | busy =>
      have hact : actionLegal (f true) = true := hfleg (.cleanOk, false)
      exact dual_bellman_busy (f true) hact

/-- Schema C (0-bit contention memory) is within **71 µs (< 0.28%)** of EVERY reachable-legal
    feedback policy `pAny : Policy M Bool Action` (even omniscient infinite-memory policies!). -/
theorem schemaC_primal_dual_gap {M : Type} (pAny : Policy M Bool Action)
    (hleg : PolicyLegal corrPlant dualCertCorr.invW pAny) (n : Nat) :
    mass graphC (corrPlant.init, policyC.init) n ≤
      mass (close corrPlant pAny) (corrPlant.init, pAny.init) n +
        (n * 71 + 5 + 237) * 1000 ^ n :=
  primal_dual_gap schemaC_certified correlated_dual_certified pAny hleg 71 (by decide) n

theorem schemaC_dominates_schemaB_correlated :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ xsB : List Event, xsB.length = n ∧
        ∀ xsC : List Event, xsC.length = n →
          bwcMass graphC 999 1 n xsC < bwcMass graphB 999 1 n xsB :=
  bwc_dominates schemaC_certified schemaB_certified rfl rfl 999 1 (by decide)

/-! ### Zero-Nominal-Crash (`Calm`-only) Plant: α-BWC Reversal at α = 1/10000 (0.01%) -/

def calmOnlyWeight (_ : Unit) (e : Event) : Nat :=
  match e.1 with
  | .cleanOk => if e.2 then 0 else 1
  | .preSpawnCrash => 0

def zeroCrashPlant : Plant Unit Event Bool Action where
  init     := ()
  alphabet := events
  den      := 1
  scale    := 1
  observe  := fun _ _ => false
  weight   := calmOnlyWeight
  move     := fun _ _ _ => ()
  price    := fun _ e a => actionPrice e a
  legal    := fun _ _ a => actionLegal a

def graphB0 : Graph (Unit × Unit) Event := close zeroCrashPlant policyB
def graphC0 : Graph (Unit × Unit) Event := close zeroCrashPlant policyC

def certB0 : Cert (Unit × Unit) Event where
  inv     := [((), ())]
  low     := 26083
  high    := 26083
  hLo     := fun _ => 0
  hHi     := fun _ => 0
  worstLo := 1003879
  worstHi := 1003879
  bias    := fun _ => 0
  bound   := 0
  lead    := []
  cycle   := [(.preSpawnCrash, false)]

def certC0 : Cert (Unit × Unit) Event where
  inv     := [((), ())]
  low     := 26176
  high    := 26176
  hLo     := fun _ => 0
  hHi     := fun _ => 0
  worstLo := 26364
  worstHi := 26364
  bias    := fun _ => 0
  bound   := 0
  lead    := []
  cycle   := [(.preSpawnCrash, false)]

theorem verifyB0_ok : verify graphB0 certB0 = true := rfl
theorem verifyC0_ok : verify graphC0 certC0 = true := rfl

theorem schemaC_dominates_schemaB_zero_crash_bwc :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ xsB : List Event, xsB.length = n ∧
        ∀ xsC : List Event, xsC.length = n →
          bwcMass graphC0 9999 1 n xsC < bwcMass graphB0 9999 1 n xsB :=
  bwc_dominates (sound events_cover verifyC0_ok) (sound events_cover verifyB0_ok) rfl rfl 9999 1 (by decide)

end MultiReqMacOS
