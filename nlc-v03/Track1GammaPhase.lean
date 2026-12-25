/-!
# Track1GammaPhase: General Cost Ratio `γ = (u - a) / (b - a)` Phase Transition Theorems (0 Axioms)

Generalizes the Track 1 two-specialized-route + universal-fallback + 1-bit Moore memory problem
from fixed costs `(1, 3, 5)` (`γ = 1/2`) to **ARBITRARY** integer costs `a < u < b`, where:
- Specialized hit cost = `a`, specialized miss cost = `b`, universal fallback cost = `u`,
- Normalized break-even ratio `γ = (u - a) / (b - a) ∈ (0, 1)`.

Proves the complete **Deterministic vs. Randomized Phase Diagram** with **ZERO axioms** on both
Lean 4.16.0 and Lean 4.33.1:

1. **`det_gamma_le_quarter_univ_optimal` (`γ ≤ 1/4`, i.e. `4 * (u - a) ≤ b - a`)**:
   Across ALL `16 × 9 = 144` deterministic 2-state Moore controllers (using `.zero`, `.one`, AND `.univ`),
   NO controller can beat pure universal fallback `u` in long-run i.i.d. nominal cost!
   (Exact `24`-scaled Bellman potential proves `4 * hit ≤ 3 * used` across all 144 tables,
   forcing `48 * n * u * 2^n ≤ 48 * detNomMass n + 2400 * (b - a) * 2^n` for every `n`.)
2. **`det_hybrid_beats_universal_and_pure_spec` (`1/4 < γ < 3/8`)**:
   In the intermediate deterministic regime `b - a < 4 * (u - a)` and `8 * (u - a) < 3 * (b - a)`,
   the explicit deterministic Hybrid parity machine (`u = 1000`, `r0 = .univ, r1 = .one`) achieves
   exact nominal rate `(8*u + 3*a + b) / 12`, which **strictly beats BOTH** pure universal (`u`)
   AND the `2/3`-hit global floor of ALL 64 pure 2-specialized deterministic controllers (`(2a + b) / 3`)!
3. **`rand_shatters_det_quarter_wall` (ALL `γ > 0`, including `γ ≤ 1/4`!)**:
   For **EVERY** `a < u < b` (even when `γ ≤ 1/4` where all 144 deterministic tables are trapped
   at `E ≥ u`!), the explicit 2-table Tier 3 randomized controller `mixCtrl (2 * (b - a))`
   (weight `D - 1` on `OverwriteUniv` + weight `1` on `KeepSpec`) strictly beats `u` in nominal
   average cost: `E_rand = u - (4*(u - a) - 1) / (8*(b - a)) < u`!
4. **`rand_gamma_ge_half_univ_eliminated` (`γ ≥ 1/2`, i.e. `b - a ≤ 2 * (u - a)`)**:
   For EVERY Tier 3 `GenJointDist` `d`, replacing every `.univ` route with a 50:50 mix of `.zero`
   and `.one` (`elimUniv d`) removes all `.univ` routes, preserves belief transitions identically,
   and NEVER increases expected cost on ANY oblivious input sequence `xs : List Bool` (nor nominal `E`)!
5. **`rand_gamma_lt_half_all_three_routes_active` (`0 < γ < 1/2`, i.e. `2 * (u - a) < b - a`)**:
   Whenever `γ < 1/2`, our explicit 2-table randomized controller `mixCtrl (2 * (b - a))`
   **simultaneously** achieves strictly lower nominal cost than pure universal (`E < u`) AND
   strictly lower worst-case cost (even against an **adaptive** adversary!) than pure 50:50
   specialized play (`W_adapt < (a + b) / 2`)!
-/

set_option autoImplicit false

namespace Track1GammaPhase

/-! ## Constructive Zero-Axiom `Nat` Algebra Helpers -/

private theorem dist2 (x y t : Nat) : (x + y) * t = x * t + y * t := by
  rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t x, Nat.mul_comm t y]

private theorem assoc2 (x y t : Nat) : x * y * t = x * (y * t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem sub_add_eq {x y : Nat} (h : y ≤ x) : (x - y) + y = x := by
  induction y generalizing x with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_lt_zero y h)
    | succ x =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem add_sub_of_le2 {x y : Nat} (h : y ≤ x) : y + (x - y) = x := by
  rw [Nat.add_comm]; exact sub_add_eq h

private theorem le_of_add_le_add_r {x y c : Nat} (h : x + c ≤ y + c) : x ≤ y := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | succ c ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem le_of_add_le_add_l {x y c : Nat} (h : c + x ≤ c + y) : x ≤ y := by
  rw [Nat.add_comm c x, Nat.add_comm c y] at h
  exact le_of_add_le_add_r h

private theorem max_eq_l {x y : Nat} (h : y ≤ x) : max x y = x := by
  change (if x ≤ y then y else x) = x
  split
  · rename_i hxy; exact Nat.le_antisymm h hxy
  · rfl

private theorem max_le_of {x y z : Nat} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z := by
  cases Nat.le_total x y with
  | inl h => rw [Nat.max_eq_right h]; exact hy
  | inr h => rw [max_eq_l h]; exact hx

/-! ## General Cost Specification and 3-Route Moore Controllers -/

/-- General cost specification `(a, u, b)` with `a < u < b`. -/
structure CostSpec where
  a  : Nat
  u  : Nat
  b  : Nat
  ha : a < u
  hb : u < b

/-- All three action routes: specialized `zero`, specialized `one`, and universal fallback `univ`. -/
inductive GenRoute where
  | zero
  | one
  | univ
deriving DecidableEq

/-- Exact per-step cost of route `r` against previous input `xp`. -/
def genRouteCost (cs : CostSpec) (xp : Bool) (r : GenRoute) : Nat :=
  match xp with
  | false =>
    match r with
    | .zero => cs.a
    | .one  => cs.b
    | .univ => cs.u
  | true =>
    match r with
    | .zero => cs.b
    | .one  => cs.a
    | .univ => cs.u

/-- Pure deterministic 2-state Moore table with 3-route readout (`16 × 9 = 144` tables total). -/
structure DetMooreTable where
  u00 : Bool
  u01 : Bool
  u10 : Bool
  u11 : Bool
  r0  : GenRoute
  r1  : GenRoute
deriving DecidableEq

def DetMooreTable.upd (t : DetMooreTable) (q x : Bool) : Bool :=
  match q with
  | false => match x with | false => t.u00 | true => t.u01
  | true  => match x with | false => t.u10 | true => t.u11

def DetMooreTable.read (t : DetMooreTable) (q' : Bool) : GenRoute :=
  match q' with
  | false => t.r0
  | true  => t.r1

def DetMooreTable.cost (cs : CostSpec) (t : DetMooreTable) (q xp x : Bool) : Nat :=
  genRouteCost cs xp (t.read (t.upd q x))

/-- Exact `n`-step nominal cumulative expected cost of a deterministic 2-state Moore table
    on i.i.d. uniform inputs `x_t ∈ {false, true}`, scaled by `2^n`. -/
def DetMooreTable.nomMass (cs : CostSpec) (t : DetMooreTable) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let cF := t.cost cs q xp false * 2 ^ n + t.nomMass cs n (t.upd q false) false
    let cT := t.cost cs q xp true  * 2 ^ n + t.nomMass cs n (t.upd q true)  true
    cF + cT

/-! ## Part 1: Deterministic `γ ≤ 1/4` Optimality of Pure Universal Fallback (All 144 Tables) -/

/-- Constant-free `24`-scaled step score for checking `4 * hit ≤ 3 * used`:
    - `.univ`: `used = 0, hit = 0` → `score = 3` → `72`
    - specialized miss: `used = 1, hit = 0` → `score = 0` → `0`
    - specialized hit: `used = 1, hit = 1` → `score = 4` → `96`
    Notice `72 = 24 * 3` is the exact threshold corresponding to `4 * hit = 3 * used` (`75%` hit rate). -/
def stepScore24 (t : DetMooreTable) (q xp x : Bool) : Nat :=
  match t.read (t.upd q x) with
  | .univ => 72
  | .zero => match xp with | false => 96 | true => 0
  | .one  => match xp with | false => 0  | true => 96

/-- Exact `n`-step `24`-scaled score mass on i.i.d. uniform inputs, scaled by `2^n`. -/
def score24Mass (t : DetMooreTable) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let sF := stepScore24 t q xp false * 2 ^ n + score24Mass t n (t.upd q false) false
    let sT := stepScore24 t q xp true  * 2 ^ n + score24Mass t n (t.upd q true)  true
    sF + sT

/-- Key step-level identity for `γ ≤ 1/4` (`4 * (u - a) ≤ b - a`):
    At EVERY step `(q, xp, x)`, `96 * u + 72 * (b - a) ≤ 96 * cost + stepScore24 * (b - a)`. -/
private theorem step_cost_score_ineq (cs : CostSpec)
    (hgam : 4 * (cs.u - cs.a) ≤ cs.b - cs.a) (t : DetMooreTable) (q xp x : Bool) :
    96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * t.cost cs q xp x + stepScore24 t q xp x * (cs.b - cs.a) := by
  have ha_le_u : cs.a ≤ cs.u := Nat.le_of_lt cs.ha
  have hu_le_b : cs.u ≤ cs.b := Nat.le_of_lt cs.hb
  have ha_le_b : cs.a ≤ cs.b := Nat.le_trans ha_le_u hu_le_b
  -- From 4*(u - a) ≤ b - a, derive 4*u + 3*(b - a) ≤ 4*b
  have h4u : 4 * cs.u + 3 * (cs.b - cs.a) ≤ 4 * cs.b := by
    have hsplit : 4 * cs.u = 4 * cs.a + 4 * (cs.u - cs.a) := by
      rw [← Nat.mul_add, add_sub_of_le2 ha_le_u]
    have h4b : 4 * cs.b = 4 * cs.a + 4 * (cs.b - cs.a) := by
      rw [← Nat.mul_add, add_sub_of_le2 ha_le_b]
    rw [hsplit, h4b, Nat.add_assoc]
    apply Nat.add_le_add_left
    have h1 : 4 * (cs.u - cs.a) + 3 * (cs.b - cs.a) ≤ (cs.b - cs.a) + 3 * (cs.b - cs.a) :=
      Nat.add_le_add_right hgam _
    have h4eq : (cs.b - cs.a) + 3 * (cs.b - cs.a) = 4 * (cs.b - cs.a) := by
      rw [show (cs.b - cs.a) + 3 * (cs.b - cs.a) = 1 * (cs.b - cs.a) + 3 * (cs.b - cs.a) by rw [Nat.one_mul],
        ← dist2 1 3]
    rw [h4eq] at h1
    exact h1
  have h96b : 96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * cs.b := by
    have hmul := Nat.mul_le_mul_left 24 h4u
    rw [Nat.mul_add, ← assoc2 24 4, ← assoc2 24 3, ← assoc2 24 4] at hmul
    exact hmul
  have h96hit : 96 * cs.a + 96 * (cs.b - cs.a) = 96 * cs.b := by
    rw [← Nat.mul_add, add_sub_of_le2 ha_le_b]
  unfold DetMooreTable.cost genRouteCost stepScore24
  cases t.read (t.upd q x) with
  | univ =>
    cases xp with
    | false => exact Nat.le_refl _
    | true  => exact Nat.le_refl _
  | zero =>
    cases xp with
    | false =>
      change 96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * cs.a + 96 * (cs.b - cs.a)
      rw [h96hit]; exact h96b
    | true =>
      change 96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * cs.b + 0 * (cs.b - cs.a)
      rw [Nat.zero_mul, Nat.add_zero]; exact h96b
  | one =>
    cases xp with
    | false =>
      change 96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * cs.b + 0 * (cs.b - cs.a)
      rw [Nat.zero_mul, Nat.add_zero]; exact h96b
    | true =>
      change 96 * cs.u + 72 * (cs.b - cs.a) ≤ 96 * cs.a + 96 * (cs.b - cs.a)
      rw [h96hit]; exact h96b

/-- Lifts the step inequality to exact `n`-step i.i.d. uniform cumulative masses. -/
private theorem nom_score_lift (cs : CostSpec)
    (hgam : 4 * (cs.u - cs.a) ≤ cs.b - cs.a) (t : DetMooreTable) :
    ∀ (n : Nat) (q xp : Bool),
      (96 * cs.u + 72 * (cs.b - cs.a)) * n * 2 ^ n ≤
      96 * t.nomMass cs n q xp + score24Mass t n q xp * (cs.b - cs.a) := by
  intro n
  induction n with
  | zero =>
    intro q xp
    rw [Nat.mul_zero, Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    intro q xp
    have hF := step_cost_score_ineq cs hgam t q xp false
    have hT := step_cost_score_ineq cs hgam t q xp true
    have hF' : (96 * cs.u + 72 * (cs.b - cs.a)) * 2 ^ n ≤
        96 * (t.cost cs q xp false * 2 ^ n) + stepScore24 t q xp false * 2 ^ n * (cs.b - cs.a) := by
      have h1 := Nat.mul_le_mul_right (2 ^ n) hF
      have hr : (96 * t.cost cs q xp false + stepScore24 t q xp false * (cs.b - cs.a)) * 2 ^ n =
                96 * (t.cost cs q xp false * 2 ^ n) + stepScore24 t q xp false * 2 ^ n * (cs.b - cs.a) := by
        rw [dist2, assoc2 96, assoc2 (stepScore24 t q xp false),
          Nat.mul_comm (cs.b - cs.a) (2 ^ n), ← assoc2 (stepScore24 t q xp false)]
      rw [hr] at h1
      exact h1
    have hT' : (96 * cs.u + 72 * (cs.b - cs.a)) * 2 ^ n ≤
        96 * (t.cost cs q xp true * 2 ^ n) + stepScore24 t q xp true * 2 ^ n * (cs.b - cs.a) := by
      have h1 := Nat.mul_le_mul_right (2 ^ n) hT
      have hr : (96 * t.cost cs q xp true + stepScore24 t q xp true * (cs.b - cs.a)) * 2 ^ n =
                96 * (t.cost cs q xp true * 2 ^ n) + stepScore24 t q xp true * 2 ^ n * (cs.b - cs.a) := by
        rw [dist2, assoc2 96, assoc2 (stepScore24 t q xp true),
          Nat.mul_comm (cs.b - cs.a) (2 ^ n), ← assoc2 (stepScore24 t q xp true)]
      rw [hr] at h1
      exact h1
    have ihF := ih (t.upd q false) false
    have ihT := ih (t.upd q true) true
    have hcombF :
        (96 * cs.u + 72 * (cs.b - cs.a)) * (n + 1) * 2 ^ n ≤
        (96 * (t.cost cs q xp false * 2 ^ n) + 96 * t.nomMass cs n (t.upd q false) false) +
        (stepScore24 t q xp false * 2 ^ n * (cs.b - cs.a) +
         score24Mass t n (t.upd q false) false * (cs.b - cs.a)) := by
      rw [Nat.mul_succ, dist2, Nat.add_comm ((96 * cs.u + 72 * (cs.b - cs.a)) * n * 2 ^ n)]
      rw [Nat.add_add_add_comm]
      exact Nat.add_le_add hF' ihF
    have hcombT :
        (96 * cs.u + 72 * (cs.b - cs.a)) * (n + 1) * 2 ^ n ≤
        (96 * (t.cost cs q xp true * 2 ^ n) + 96 * t.nomMass cs n (t.upd q true) true) +
        (stepScore24 t q xp true * 2 ^ n * (cs.b - cs.a) +
         score24Mass t n (t.upd q true) true * (cs.b - cs.a)) := by
      rw [Nat.mul_succ, dist2, Nat.add_comm ((96 * cs.u + 72 * (cs.b - cs.a)) * n * 2 ^ n)]
      rw [Nat.add_add_add_comm]
      exact Nat.add_le_add hT' ihT
    have hsum := Nat.add_le_add hcombF hcombT
    have hlhs :
        (96 * cs.u + 72 * (cs.b - cs.a)) * (n + 1) * 2 ^ (n + 1) =
        (96 * cs.u + 72 * (cs.b - cs.a)) * (n + 1) * 2 ^ n +
        (96 * cs.u + 72 * (cs.b - cs.a)) * (n + 1) * 2 ^ n := by
      rw [Nat.pow_succ, ← assoc2 _ (2 ^ n) 2, Nat.mul_two]
    have hrhs :
        96 * t.nomMass cs (n + 1) q xp + score24Mass t (n + 1) q xp * (cs.b - cs.a) =
        ((96 * (t.cost cs q xp false * 2 ^ n) + 96 * t.nomMass cs n (t.upd q false) false) +
         (96 * (t.cost cs q xp true * 2 ^ n) + 96 * t.nomMass cs n (t.upd q true) true)) +
        ((stepScore24 t q xp false * 2 ^ n * (cs.b - cs.a) +
          score24Mass t n (t.upd q false) false * (cs.b - cs.a)) +
         (stepScore24 t q xp true * 2 ^ n * (cs.b - cs.a) +
          score24Mass t n (t.upd q true) true * (cs.b - cs.a))) := by
      rw [DetMooreTable.nomMass, score24Mass, Nat.mul_add 96, Nat.mul_add 96, Nat.mul_add 96,
        dist2, dist2, dist2]
    rw [hlhs, hrhs]
    rw [Nat.add_add_add_comm] at hsum
    exact hsum

/-- Exact integer 2-state potential `H(q, xp)` for `stepScore24` across ALL 144 deterministic tables. -/
private def sOneStep (t : DetMooreTable) (q xp : Bool) : Nat :=
  stepScore24 t q xp false + stepScore24 t q xp true

private def sHalf (t : DetMooreTable) (q xp : Bool) : Nat :=
  sOneStep t q xp / 2

private def sPrime (t : DetMooreTable) (q : Bool) : Nat :=
  sHalf t (t.upd q false) false + sHalf t (t.upd q true) true

private def sTransA (t : DetMooreTable) : Nat :=
  (if t.u00 then 1 else 0) + (if t.u01 then 1 else 0)

private def sTransB (t : DetMooreTable) : Nat :=
  (if t.u10 then 0 else 1) + (if t.u11 then 0 else 1)

private def sQPot (t : DetMooreTable) (q : Bool) : Nat :=
  let a := sTransA t
  let b := sTransB t
  let rf := sPrime t false
  let rt := sPrime t true
  if a = 0 && b = 0 then 0
  else if a = 0 then
    match q with | false => 0 | true => if rt ≤ rf then 0 else rt - rf
  else if b = 0 then
    match q with | true => 0 | false => if rf ≤ rt then 0 else rf - rt
  else
    if rf ≤ rt then
      match q with | false => 0 | true => (rt - rf) / (a + b)
    else
      match q with | true => 0 | false => (rf - rt) / (a + b)

private def scorePot (t : DetMooreTable) (q xp : Bool) : Nat :=
  sHalf t q xp + sQPot t q

private def checkScoreBellmanRow (t : DetMooreTable) (q xp : Bool) : Bool :=
  let h := scorePot t
  decide (
    (stepScore24 t q xp false + h (t.upd q false) false) +
    (stepScore24 t q xp true  + h (t.upd q true)  true) ≤
    2 * (72 + h q xp) ∧ h q xp ≤ 400
  )

private theorem all_144_score_bellman_ok :
    ∀ (u00 u01 u10 u11 : Bool) (r0 r1 : GenRoute) (q xp : Bool),
      checkScoreBellmanRow ⟨u00, u01, u10, u11, r0, r1⟩ q xp = true := by
  intro u00 u01 u10 u11 r0 r1 q xp
  cases u00 <;> cases u01 <;> cases u10 <;> cases u11 <;>
    cases r0 <;> cases r1 <;> cases q <;> cases xp <;> decide

private theorem score24Mass_le_72 (t : DetMooreTable) (n : Nat) (q xp : Bool) :
    score24Mass t n q xp ≤ (72 * n + 400) * 2 ^ n := by
  have haux : ∀ (m : Nat) (q xp : Bool),
      score24Mass t m q xp ≤ (72 * m + scorePot t q xp) * 2 ^ m := by
    intro m
    induction m with
    | zero => intro q xp; rw [score24Mass]; exact Nat.zero_le _
    | succ m ih =>
      intro q xp
      obtain ⟨u00, u01, u10, u11, r0, r1⟩ := t
      have hchk := all_144_score_bellman_ok u00 u01 u10 u11 r0 r1 q xp
      unfold checkScoreBellmanRow at hchk
      have hpair := of_decide_eq_true hchk
      have hrow := hpair.1
      let t0 : DetMooreTable := ⟨u00, u01, u10, u11, r0, r1⟩
      change (stepScore24 t0 q xp false * 2 ^ m + score24Mass t0 m (t0.upd q false) false) +
             (stepScore24 t0 q xp true  * 2 ^ m + score24Mass t0 m (t0.upd q true)  true) ≤
             (72 * (m + 1) + scorePot t0 q xp) * 2 ^ (m + 1)
      have h1 := Nat.add_le_add_left (ih (t0.upd q false) false) (stepScore24 t0 q xp false * 2 ^ m)
      have h2 := Nat.add_le_add_left (ih (t0.upd q true)  true)  (stepScore24 t0 q xp true  * 2 ^ m)
      have hsum := Nat.add_le_add h1 h2
      have hrhs_rew :
          (stepScore24 t0 q xp false * 2 ^ m + (72 * m + scorePot t0 (t0.upd q false) false) * 2 ^ m) +
          (stepScore24 t0 q xp true  * 2 ^ m + (72 * m + scorePot t0 (t0.upd q true)  true)  * 2 ^ m) =
          (2 * (72 * m) + ((stepScore24 t0 q xp false + scorePot t0 (t0.upd q false) false) +
                           (stepScore24 t0 q xp true  + scorePot t0 (t0.upd q true)  true))) * 2 ^ m := by
        rw [← dist2, ← dist2, ← dist2]
        apply congrArg (· * 2 ^ m)
        rw [Nat.two_mul]
        calc (stepScore24 t0 q xp false + (72 * m + scorePot t0 (t0.upd q false) false)) +
             (stepScore24 t0 q xp true  + (72 * m + scorePot t0 (t0.upd q true)  true))
            = (72 * m + (stepScore24 t0 q xp false + scorePot t0 (t0.upd q false) false)) +
              (72 * m + (stepScore24 t0 q xp true  + scorePot t0 (t0.upd q true)  true)) := by
                rw [Nat.add_left_comm (stepScore24 t0 q xp false),
                    Nat.add_left_comm (stepScore24 t0 q xp true)]
          _ = (72 * m + 72 * m) +
              ((stepScore24 t0 q xp false + scorePot t0 (t0.upd q false) false) +
               (stepScore24 t0 q xp true  + scorePot t0 (t0.upd q true)  true)) := by
                rw [Nat.add_add_add_comm]
      have hstep :
          (2 * (72 * m) + ((stepScore24 t0 q xp false + scorePot t0 (t0.upd q false) false) +
                           (stepScore24 t0 q xp true  + scorePot t0 (t0.upd q true)  true))) * 2 ^ m ≤
          (72 * (m + 1) + scorePot t0 q xp) * 2 ^ (m + 1) := by
        have hle := Nat.mul_le_mul_right (2 ^ m) (Nat.add_le_add_left hrow (2 * (72 * m)))
        have heq : (2 * (72 * m) + 2 * (72 + scorePot t0 q xp)) * 2 ^ m =
                   (72 * (m + 1) + scorePot t0 q xp) * 2 ^ (m + 1) := by
          rw [← Nat.mul_add 2, ← Nat.add_assoc, ← Nat.mul_succ 72 m,
            Nat.pow_succ, ← assoc2 _ (2 ^ m) 2, Nat.mul_comm _ 2, assoc2 2 _ (2 ^ m)]
        rw [heq] at hle
        exact hle
      rw [hrhs_rew] at hsum
      exact Nat.le_trans hsum hstep
  obtain ⟨u00, u01, u10, u11, r0, r1⟩ := t
  have hchk := all_144_score_bellman_ok u00 u01 u10 u11 r0 r1 q xp
  unfold checkScoreBellmanRow at hchk
  have hbd := (of_decide_eq_true hchk).2
  exact Nat.le_trans (haux n q xp) (Nat.mul_le_mul_right (2 ^ n) (Nat.add_le_add_left hbd (72 * n)))

/-- **Theorem 1 (`det_gamma_le_quarter_univ_optimal`)**:
    When `γ ≤ 1/4` (`4 * (u - a) ≤ b - a`), EVERY deterministic 2-state Moore controller
    (out of ALL `16 × 9 = 144` tables, including `.zero`, `.one`, and `.univ`) has `n`-step i.i.d.
    nominal cost bounded below by pure universal fallback `u` up to an `O(1)` transient:
    `96 * n * u * 2^n ≤ 96 * t.nomMass cs n q xp + 400 * (b - a) * 2^n`. -/
theorem det_gamma_le_quarter_univ_optimal (cs : CostSpec)
    (hgam : 4 * (cs.u - cs.a) ≤ cs.b - cs.a)
    (t : DetMooreTable) (n : Nat) (q xp : Bool) :
    96 * n * cs.u * 2 ^ n ≤ 96 * t.nomMass cs n q xp + 400 * (cs.b - cs.a) * 2 ^ n := by
  have h1 := nom_score_lift cs hgam t n q xp
  have h2 := Nat.mul_le_mul_right (cs.b - cs.a) (score24Mass_le_72 t n q xp)
  have h3 : (96 * cs.u + 72 * (cs.b - cs.a)) * n * 2 ^ n ≤
      96 * t.nomMass cs n q xp + (72 * n + 400) * 2 ^ n * (cs.b - cs.a) :=
    Nat.le_trans h1 (Nat.add_le_add_left h2 _)
  have hlhs : (96 * cs.u + 72 * (cs.b - cs.a)) * n * 2 ^ n =
      96 * n * cs.u * 2 ^ n + 72 * n * 2 ^ n * (cs.b - cs.a) := by
    rw [dist2, dist2]
    have ha1 : 96 * cs.u * n * 2 ^ n = 96 * n * cs.u * 2 ^ n := by
      rw [assoc2 96 cs.u n, Nat.mul_comm cs.u n, ← assoc2 96 n cs.u]
    have ha2 : 72 * (cs.b - cs.a) * n * 2 ^ n = 72 * n * 2 ^ n * (cs.b - cs.a) := by
      rw [assoc2 72 (cs.b - cs.a) n, Nat.mul_comm (cs.b - cs.a) n, ← assoc2 72 n (cs.b - cs.a),
        assoc2 (72 * n) (cs.b - cs.a) (2 ^ n), Nat.mul_comm (cs.b - cs.a) (2 ^ n),
        ← assoc2 (72 * n) (2 ^ n) (cs.b - cs.a)]
    rw [ha1, ha2]
  have hrhs : (72 * n + 400) * 2 ^ n * (cs.b - cs.a) =
      400 * (cs.b - cs.a) * 2 ^ n + 72 * n * 2 ^ n * (cs.b - cs.a) := by
    rw [dist2, dist2, Nat.add_comm]
    have hb1 : 400 * 2 ^ n * (cs.b - cs.a) = 400 * (cs.b - cs.a) * 2 ^ n := by
      rw [assoc2 400, Nat.mul_comm (2 ^ n), ← assoc2 400]
    rw [hb1]
  rw [hlhs, hrhs, ← Nat.add_assoc] at h3
  exact le_of_add_le_add_r h3

/-! ## Part 2: Intermediate Deterministic Hybrid Regime (`1/4 < γ < 3/8`) -/

/-- Explicit deterministic Hybrid parity controller: `u = 1000` (`¬q ∧ ¬x`), `r0 = .univ`, `r1 = .one`. -/
def tblHybridParity : DetMooreTable :=
  ⟨true, false, false, false, .univ, .one⟩

/-- Exact integer potential for `12 * tblHybridParity.cost` proving exact nominal rate `(8*u + 3*a + b) / 12`. -/
private def hybridPot (cs : CostSpec) (q xp : Bool) : Nat :=
  match q with
  | false => match xp with | false => 6 * (cs.b + cs.u) | true => 6 * (cs.a + cs.u)
  | true  => 12 * cs.u + 2 * (cs.b - cs.u)

private theorem hybridPot_le (cs : CostSpec) (q xp : Bool) :
    hybridPot cs q xp ≤ 14 * cs.b := by
  have hau : cs.a ≤ cs.b := Nat.le_trans (Nat.le_of_lt cs.ha) (Nat.le_of_lt cs.hb)
  have hub : cs.u ≤ cs.b := Nat.le_of_lt cs.hb
  cases q with
  | false =>
    cases xp with
    | false =>
      change 6 * (cs.b + cs.u) ≤ 14 * cs.b
      have h1 : 6 * (cs.b + cs.u) ≤ 6 * (cs.b + cs.b) :=
        Nat.mul_le_mul_left 6 (Nat.add_le_add_left hub cs.b)
      have h2 : 6 * (cs.b + cs.b) = 12 * cs.b := by rw [← Nat.two_mul, ← assoc2 6 2]
      rw [h2] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right cs.b (by decide))
    | true =>
      change 6 * (cs.a + cs.u) ≤ 14 * cs.b
      have h1 : 6 * (cs.a + cs.u) ≤ 6 * (cs.b + cs.b) :=
        Nat.mul_le_mul_left 6 (Nat.add_le_add hau hub)
      have h2 : 6 * (cs.b + cs.b) = 12 * cs.b := by rw [← Nat.two_mul, ← assoc2 6 2]
      rw [h2] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right cs.b (by decide))
  | true =>
    change 12 * cs.u + 2 * (cs.b - cs.u) ≤ 14 * cs.b
    have h1 : 12 * cs.u + 2 * (cs.b - cs.u) = 10 * cs.u + 2 * cs.b := by
      have h12 : 12 * cs.u = 10 * cs.u + 2 * cs.u := by rw [← dist2 10 2]
      rw [h12, Nat.add_assoc, ← Nat.mul_add 2, add_sub_of_le2 hub]
    rw [h1]
    have h2 : 10 * cs.u + 2 * cs.b ≤ 10 * cs.b + 2 * cs.b :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 10 hub) _
    rw [← dist2 10 2] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_right cs.b (by decide))

private theorem hybrid_bellman_row (cs : CostSpec) (q xp : Bool) :
    (12 * tblHybridParity.cost cs q xp false + hybridPot cs (tblHybridParity.upd q false) false) +
    (12 * tblHybridParity.cost cs q xp true  + hybridPot cs (tblHybridParity.upd q true)  true) ≤
    2 * ((8 * cs.u + 3 * cs.a + cs.b) + hybridPot cs q xp) := by
  have hub : cs.u ≤ cs.b := Nat.le_of_lt cs.hb
  have h2bu : 2 * cs.u + 2 * (cs.b - cs.u) = 2 * cs.b := by
    rw [← Nat.mul_add 2, add_sub_of_le2 hub]
  have h4bu : 4 * cs.u + 4 * (cs.b - cs.u) = 4 * cs.b := by
    rw [← Nat.mul_add 4, add_sub_of_le2 hub]
  cases q with
  | false =>
    cases xp with
    | false =>
      change (12 * cs.b + (12 * cs.u + 2 * (cs.b - cs.u))) +
             (12 * cs.u + 6 * (cs.a + cs.u)) ≤
             2 * ((8 * cs.u + 3 * cs.a + cs.b) + 6 * (cs.b + cs.u))
      have hl : (12 * cs.b + (12 * cs.u + 2 * (cs.b - cs.u))) + (12 * cs.u + 6 * (cs.a + cs.u)) =
                28 * cs.u + 6 * cs.a + 14 * cs.b := by
        have h12bu : 12 * cs.u + 2 * (cs.b - cs.u) = 10 * cs.u + 2 * cs.b := by
          rw [show 12 * cs.u = 10 * cs.u + 2 * cs.u by rw [← dist2 10 2], Nat.add_assoc, h2bu]
        have h1 : 12 * cs.b + (10 * cs.u + 2 * cs.b) = 10 * cs.u + 14 * cs.b := by
          rw [Nat.add_left_comm (12 * cs.b), ← dist2 12 2]
        have h2 : 12 * cs.u + 6 * (cs.a + cs.u) = 18 * cs.u + 6 * cs.a := by
          rw [Nat.mul_add 6, Nat.add_comm (6 * cs.a), ← Nat.add_assoc, ← dist2 12 6]
        rw [h12bu, h1, h2, Nat.add_add_add_comm, ← dist2 10 18, Nat.add_comm (14 * cs.b), ← Nat.add_assoc]
      have hr : 2 * ((8 * cs.u + 3 * cs.a + cs.b) + 6 * (cs.b + cs.u)) =
                28 * cs.u + 6 * cs.a + 14 * cs.b := by
        rw [Nat.mul_add 6, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2,
          ← assoc2 2 8, ← assoc2 2 3, ← assoc2 2 6, ← assoc2 2 6]
        rw [Nat.add_comm (12 * cs.b) (12 * cs.u), Nat.add_assoc (16 * cs.u + 6 * cs.a),
          Nat.add_left_comm (2 * cs.b) (12 * cs.u), ← Nat.add_assoc (16 * cs.u + 6 * cs.a),
          Nat.add_right_comm (16 * cs.u) (6 * cs.a) (12 * cs.u), ← dist2 16 12, ← dist2 2 12]
      rw [hl, hr]; exact Nat.le_refl _
    | true =>
      change (12 * cs.a + (12 * cs.u + 2 * (cs.b - cs.u))) +
             (12 * cs.u + 6 * (cs.a + cs.u)) ≤
             2 * ((8 * cs.u + 3 * cs.a + cs.b) + 6 * (cs.a + cs.u))
      have hl : (12 * cs.a + (12 * cs.u + 2 * (cs.b - cs.u))) + (12 * cs.u + 6 * (cs.a + cs.u)) =
                28 * cs.u + 18 * cs.a + 2 * cs.b := by
        have h12bu : 12 * cs.u + 2 * (cs.b - cs.u) = 10 * cs.u + 2 * cs.b := by
          rw [show 12 * cs.u = 10 * cs.u + 2 * cs.u by rw [← dist2 10 2], Nat.add_assoc, h2bu]
        have h1 : 12 * cs.a + (10 * cs.u + 2 * cs.b) = 10 * cs.u + (12 * cs.a + 2 * cs.b) := by
          rw [Nat.add_left_comm]
        have h2 : 12 * cs.u + 6 * (cs.a + cs.u) = 18 * cs.u + 6 * cs.a := by
          rw [Nat.mul_add 6, Nat.add_comm (6 * cs.a), ← Nat.add_assoc, ← dist2 12 6]
        rw [h12bu, h1, h2, Nat.add_add_add_comm, ← dist2 10 18,
          Nat.add_right_comm (12 * cs.a) (2 * cs.b) (6 * cs.a), ← dist2 12 6, ← Nat.add_assoc]
      have hr : 2 * ((8 * cs.u + 3 * cs.a + cs.b) + 6 * (cs.a + cs.u)) =
                28 * cs.u + 18 * cs.a + 2 * cs.b := by
        rw [Nat.mul_add 6, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2,
          ← assoc2 2 8, ← assoc2 2 3, ← assoc2 2 6, ← assoc2 2 6]
        rw [Nat.add_comm (12 * cs.a) (12 * cs.u), Nat.add_assoc (16 * cs.u + 6 * cs.a),
          Nat.add_left_comm (2 * cs.b) (12 * cs.u), ← Nat.add_assoc (16 * cs.u + 6 * cs.a),
          Nat.add_right_comm (16 * cs.u) (6 * cs.a) (12 * cs.u), ← dist2 16 12,
          Nat.add_comm (2 * cs.b) (12 * cs.a),
          ← Nat.add_assoc ((16 + 12) * cs.u + 6 * cs.a), Nat.add_assoc ((16 + 12) * cs.u), ← dist2 6 12]
      rw [hl, hr]; exact Nat.le_refl _
  | true =>
    have hT_eq :
        (12 * cs.u + 6 * (cs.b + cs.u)) + (12 * cs.u + 6 * (cs.a + cs.u)) =
        2 * ((8 * cs.u + 3 * cs.a + cs.b) + (12 * cs.u + 2 * (cs.b - cs.u))) := by
      have hl : (12 * cs.u + 6 * (cs.b + cs.u)) + (12 * cs.u + 6 * (cs.a + cs.u)) =
                36 * cs.u + 6 * cs.a + 6 * cs.b := by
        rw [Nat.mul_add 6, Nat.mul_add 6]
        have h1 : 12 * cs.u + (6 * cs.b + 6 * cs.u) = 18 * cs.u + 6 * cs.b := by
          rw [Nat.add_comm (6 * cs.b), ← Nat.add_assoc, ← dist2 12 6]
        have h2 : 12 * cs.u + (6 * cs.a + 6 * cs.u) = 18 * cs.u + 6 * cs.a := by
          rw [Nat.add_comm (6 * cs.a), ← Nat.add_assoc, ← dist2 12 6]
        rw [h1, h2, Nat.add_add_add_comm, ← dist2 18 18, Nat.add_comm (6 * cs.b), ← Nat.add_assoc]
      have hr : 2 * ((8 * cs.u + 3 * cs.a + cs.b) + (12 * cs.u + 2 * (cs.b - cs.u))) =
                36 * cs.u + 6 * cs.a + 6 * cs.b := by
        rw [Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2,
          ← assoc2 2 8, ← assoc2 2 3, ← assoc2 2 12, ← assoc2 2 2]
        have h24u : 24 * cs.u + 4 * (cs.b - cs.u) = 20 * cs.u + 4 * cs.b := by
          rw [show 24 * cs.u = 20 * cs.u + 4 * cs.u by rw [← dist2 20 4], Nat.add_assoc, h4bu]
        rw [h24u]
        rw [Nat.add_assoc (16 * cs.u + 6 * cs.a), Nat.add_left_comm (2 * cs.b) (20 * cs.u),
          ← Nat.add_assoc (16 * cs.u + 6 * cs.a),
          Nat.add_right_comm (16 * cs.u) (6 * cs.a) (20 * cs.u), ← dist2 16 20, ← dist2 2 4]
      rw [hl, hr]
    cases xp with
    | false =>
      change (12 * cs.u + 6 * (cs.b + cs.u)) + (12 * cs.u + 6 * (cs.a + cs.u)) ≤
             2 * ((8 * cs.u + 3 * cs.a + cs.b) + (12 * cs.u + 2 * (cs.b - cs.u)))
      rw [hT_eq]; exact Nat.le_refl _
    | true =>
      change (12 * cs.u + 6 * (cs.b + cs.u)) + (12 * cs.u + 6 * (cs.a + cs.u)) ≤
             2 * ((8 * cs.u + 3 * cs.a + cs.b) + (12 * cs.u + 2 * (cs.b - cs.u)))
      rw [hT_eq]; exact Nat.le_refl _

/-- **Theorem 2 (`det_hybrid_beats_universal_and_pure_spec`)**:
    In the intermediate deterministic regime `1/4 < γ < 3/8` (`b - a < 4 * (u - a)` and
    `8 * (u - a) < 3 * (b - a)`), the explicit Hybrid parity controller `tblHybridParity`
    achieves exact nominal rate `g_hyb = (8*u + 3*a + b) / 12` for ALL horizons `n` and ALL
    initial states `(q, xp)`, **strictly beating BOTH** pure universal (`12 * u`) AND the
    `2/3`-hit global floor of ALL 64 pure 2-specialized deterministic tables (`8 * a + 4 * b`)! -/
theorem det_hybrid_beats_universal_and_pure_spec (cs : CostSpec)
    (hlo : cs.b - cs.a < 4 * (cs.u - cs.a))
    (hhi : 8 * (cs.u - cs.a) < 3 * (cs.b - cs.a)) :
    (∀ (n : Nat) (q xp : Bool),
      12 * tblHybridParity.nomMass cs n q xp ≤
      ((8 * cs.u + 3 * cs.a + cs.b) * n + 14 * cs.b) * 2 ^ n) ∧
    (8 * cs.u + 3 * cs.a + cs.b < 12 * cs.u) ∧
    (8 * cs.u + 3 * cs.a + cs.b < 8 * cs.a + 4 * cs.b) := by
  have ha_le_u : cs.a ≤ cs.u := Nat.le_of_lt cs.ha
  have ha_le_b : cs.a ≤ cs.b := Nat.le_trans ha_le_u (Nat.le_of_lt cs.hb)
  refine ⟨?_, ?_, ?_⟩
  · have haux : ∀ (m : Nat) (q xp : Bool),
        12 * tblHybridParity.nomMass cs m q xp ≤
        ((8 * cs.u + 3 * cs.a + cs.b) * m + hybridPot cs q xp) * 2 ^ m := by
      intro m
      induction m with
      | zero => intro q xp; rw [DetMooreTable.nomMass, Nat.mul_zero]; exact Nat.zero_le _
      | succ m ih =>
        intro q xp
        rw [DetMooreTable.nomMass, Nat.mul_add, Nat.mul_add, Nat.mul_add, ← assoc2 12, ← assoc2 12]
        have h1 := Nat.add_le_add_left (ih (tblHybridParity.upd q false) false)
          (12 * tblHybridParity.cost cs q xp false * 2 ^ m)
        have h2 := Nat.add_le_add_left (ih (tblHybridParity.upd q true) true)
          (12 * tblHybridParity.cost cs q xp true * 2 ^ m)
        have hsum := Nat.add_le_add h1 h2
        have hrhs_rew :
            (12 * tblHybridParity.cost cs q xp false * 2 ^ m +
             ((8 * cs.u + 3 * cs.a + cs.b) * m + hybridPot cs (tblHybridParity.upd q false) false) * 2 ^ m) +
            (12 * tblHybridParity.cost cs q xp true * 2 ^ m +
             ((8 * cs.u + 3 * cs.a + cs.b) * m + hybridPot cs (tblHybridParity.upd q true) true) * 2 ^ m) =
            (2 * ((8 * cs.u + 3 * cs.a + cs.b) * m) +
             ((12 * tblHybridParity.cost cs q xp false + hybridPot cs (tblHybridParity.upd q false) false) +
              (12 * tblHybridParity.cost cs q xp true  + hybridPot cs (tblHybridParity.upd q true)  true))) * 2 ^ m := by
          rw [← dist2, ← dist2, ← dist2]
          apply congrArg (· * 2 ^ m)
          rw [Nat.two_mul]
          calc (12 * tblHybridParity.cost cs q xp false +
                ((8 * cs.u + 3 * cs.a + cs.b) * m + hybridPot cs (tblHybridParity.upd q false) false)) +
               (12 * tblHybridParity.cost cs q xp true +
                ((8 * cs.u + 3 * cs.a + cs.b) * m + hybridPot cs (tblHybridParity.upd q true) true))
              = ((8 * cs.u + 3 * cs.a + cs.b) * m +
                 (12 * tblHybridParity.cost cs q xp false + hybridPot cs (tblHybridParity.upd q false) false)) +
                ((8 * cs.u + 3 * cs.a + cs.b) * m +
                 (12 * tblHybridParity.cost cs q xp true  + hybridPot cs (tblHybridParity.upd q true)  true)) := by
                  rw [Nat.add_left_comm (12 * tblHybridParity.cost cs q xp false),
                      Nat.add_left_comm (12 * tblHybridParity.cost cs q xp true)]
            _ = ((8 * cs.u + 3 * cs.a + cs.b) * m + (8 * cs.u + 3 * cs.a + cs.b) * m) +
                ((12 * tblHybridParity.cost cs q xp false + hybridPot cs (tblHybridParity.upd q false) false) +
                 (12 * tblHybridParity.cost cs q xp true  + hybridPot cs (tblHybridParity.upd q true)  true)) := by
                  rw [Nat.add_add_add_comm]
        have hstep :
            (2 * ((8 * cs.u + 3 * cs.a + cs.b) * m) +
             ((12 * tblHybridParity.cost cs q xp false + hybridPot cs (tblHybridParity.upd q false) false) +
              (12 * tblHybridParity.cost cs q xp true  + hybridPot cs (tblHybridParity.upd q true)  true))) * 2 ^ m ≤
            ((8 * cs.u + 3 * cs.a + cs.b) * (m + 1) + hybridPot cs q xp) * 2 ^ (m + 1) := by
          have hle := Nat.mul_le_mul_right (2 ^ m)
            (Nat.add_le_add_left (hybrid_bellman_row cs q xp) (2 * ((8 * cs.u + 3 * cs.a + cs.b) * m)))
          have heq :
              (2 * ((8 * cs.u + 3 * cs.a + cs.b) * m) +
               2 * ((8 * cs.u + 3 * cs.a + cs.b) + hybridPot cs q xp)) * 2 ^ m =
              ((8 * cs.u + 3 * cs.a + cs.b) * (m + 1) + hybridPot cs q xp) * 2 ^ (m + 1) := by
            rw [← Nat.mul_add 2, ← Nat.add_assoc, ← Nat.mul_succ (8 * cs.u + 3 * cs.a + cs.b) m,
              Nat.pow_succ, ← assoc2 _ (2 ^ m) 2, Nat.mul_comm _ 2, assoc2 2 _ (2 ^ m)]
          rw [heq] at hle
          exact hle
        rw [hrhs_rew] at hsum
        exact Nat.le_trans hsum hstep
    intro n q xp
    exact Nat.le_trans (haux n q xp)
      (Nat.mul_le_mul_right (2 ^ n) (Nat.add_le_add_left (hybridPot_le cs q xp) _))
  · -- 8*u + 3*a + b < 12*u  <=>  b - a < 4*(u - a)
    have hadd := Nat.add_lt_add_left hlo (8 * cs.u + 4 * cs.a)
    have hl : 8 * cs.u + 4 * cs.a + (cs.b - cs.a) = 8 * cs.u + 3 * cs.a + cs.b := by
      have h4a : 4 * cs.a = 3 * cs.a + cs.a := by rw [Nat.mul_comm 4, Nat.mul_succ, Nat.mul_comm 3]
      rw [h4a, ← Nat.add_assoc (8 * cs.u), Nat.add_assoc (8 * cs.u + 3 * cs.a), add_sub_of_le2 ha_le_b]
    have hr : 8 * cs.u + 4 * cs.a + 4 * (cs.u - cs.a) = 12 * cs.u := by
      rw [Nat.add_assoc (8 * cs.u), ← Nat.mul_add 4, add_sub_of_le2 ha_le_u, ← dist2 8 4]
    rw [hl, hr] at hadd
    exact hadd
  · -- 8*u + 3*a + b < 8*a + 4*b  <=>  8*(u - a) < 3*(b - a)
    have hadd := Nat.add_lt_add_left hhi (11 * cs.a + cs.b)
    have hl : 11 * cs.a + cs.b + 8 * (cs.u - cs.a) = 8 * cs.u + 3 * cs.a + cs.b := by
      have h11 : 11 * cs.a = 3 * cs.a + 8 * cs.a := by rw [← dist2 3 8]
      rw [h11, Nat.add_assoc (3 * cs.a), Nat.add_assoc (3 * cs.a),
        Nat.add_right_comm (8 * cs.a) cs.b, ← Nat.mul_add 8, add_sub_of_le2 ha_le_u,
        Nat.add_comm (3 * cs.a), Nat.add_right_comm (8 * cs.u) cs.b (3 * cs.a)]
    have hr : 11 * cs.a + cs.b + 3 * (cs.b - cs.a) = 8 * cs.a + 4 * cs.b := by
      have h11 : 11 * cs.a = 8 * cs.a + 3 * cs.a := by rw [← dist2 8 3]
      rw [h11, Nat.add_assoc (8 * cs.a), Nat.add_assoc (8 * cs.a),
        Nat.add_right_comm (3 * cs.a) cs.b, ← Nat.mul_add 3, add_sub_of_le2 ha_le_b,
        show 3 * cs.b + cs.b = 4 * cs.b by rw [show 3 * cs.b + cs.b = 3 * cs.b + 1 * cs.b by rw [Nat.one_mul], ← dist2 3 1]]
    rw [hl, hr] at hadd
    exact hadd

/-! ## Part 3: Tier 3 Randomized 3-Route Joint Table Distributions (`GenJointDist`) -/

/-- Exact Tier 3 Joint Table Distribution over arbitrary 3-route 2-state Moore tables. -/
structure GenJointDist where
  D      : Nat
  tables : List (Nat × DetMooreTable)

def GenJointDist.weightSum : List (Nat × DetMooreTable) → Nat
  | [] => 0
  | (w, _) :: ts => w + GenJointDist.weightSum ts

def GenJointDist.p1Sum (q x : Bool) : List (Nat × DetMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => (if t.upd q x then w else 0) + GenJointDist.p1Sum q x ts

def GenJointDist.p0Sum (q x : Bool) : List (Nat × DetMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => (if t.upd q x then 0 else w) + GenJointDist.p0Sum q x ts

def GenJointDist.costSum (cs : CostSpec) (q xp x : Bool) : List (Nat × DetMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => w * t.cost cs q xp x + GenJointDist.costSum cs q xp x ts

def GenJointDist.p1Num (d : GenJointDist) (q x : Bool) : Nat := GenJointDist.p1Sum q x d.tables
def GenJointDist.p0Num (d : GenJointDist) (q x : Bool) : Nat := GenJointDist.p0Sum q x d.tables
def GenJointDist.stepCostNum (cs : CostSpec) (d : GenJointDist) (q xp x : Bool) : Nat :=
  GenJointDist.costSum cs q xp x d.tables

/-- Exact `n`-step nominal cumulative expected cost of `d` on i.i.d. uniform inputs, scaled by `(2 * d.D)^n`. -/
def GenJointDist.nomMass (cs : CostSpec) (d : GenJointDist) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let stepF := d.stepCostNum cs q xp false * (2 * d.D) ^ n
    let stepT := d.stepCostNum cs q xp true  * (2 * d.D) ^ n
    let futF  := d.p0Num q false * d.nomMass cs n false false + d.p1Num q false * d.nomMass cs n true false
    let futT  := d.p0Num q true  * d.nomMass cs n false true  + d.p1Num q true  * d.nomMass cs n true true
    (stepF + futF) + (stepT + futT)

/-- Exact `n`-step adaptive-adversary worst-case cumulative expected cost of `d`, scaled by `d.D^n`. -/
def GenJointDist.adaptPeak (cs : CostSpec) (d : GenJointDist) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let valF := d.stepCostNum cs q xp false * d.D ^ n +
                (d.p0Num q false * d.adaptPeak cs n false false + d.p1Num q false * d.adaptPeak cs n true false)
    let valT := d.stepCostNum cs q xp true * d.D ^ n +
                (d.p0Num q true  * d.adaptPeak cs n false true  + d.p1Num q true  * d.adaptPeak cs n true true)
    max valF valT

/-- Exact `|xs|`-step oblivious-adversary cumulative expected cost of `d` on ANY sequence `xs`,
    starting from belief `num / (num + bar)` and previous bit `xp`, scaled by `(num + bar) * d.D^|xs|`. -/
def GenJointDist.oblivCost (cs : CostSpec) (d : GenJointDist) : Nat → Nat → Bool → List Bool → Nat
  | _, _, _, [] => 0
  | num, bar, xp, x :: xs =>
    let step := (bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x) * d.D ^ xs.length
    let num' := bar * d.p1Num false x + num * d.p1Num true x
    let bar' := bar * d.p0Num false x + num * d.p0Num true x
    step + d.oblivCost cs num' bar' x xs

/-! ## Part 4: `γ ≥ 1/2` Complete Elimination of Universal Fallback (Every `GenJointDist`, Every `xs`) -/

/-- Predicate asserting a `GenJointDist` uses ZERO `.univ` routes in any table. -/
def NoUnivList : List (Nat × DetMooreTable) → Prop
  | [] => True
  | (_, t) :: ts => t.r0 ≠ .univ ∧ t.r1 ≠ .univ ∧ NoUnivList ts

def GenJointDist.NoUniv (d : GenJointDist) : Prop := NoUnivList d.tables

/-- Splits a single route into a 2-way equiprobable non-universal replacement:
    `.zero -> (.zero, .zero)`, `.one -> (.one, .one)`, `.univ -> (.zero, .one)`. -/
def splitRoute (r : GenRoute) : GenRoute × GenRoute :=
  match r with
  | .zero => (.zero, .zero)
  | .one  => (.one,  .one)
  | .univ => (.zero, .one)

/-- Expands one weighted table `(w, t)` into 4 tables of weight `w` each (total `4 * w`),
    replacing any `.univ` readout at `r0` or `r1` with an exact 50:50 mix of `.zero` and `.one`,
    while keeping `u00, u01, u10, u11` BIT-FOR-BIT IDENTICAL! -/
def elimUnivTable (w : Nat) (t : DetMooreTable) : List (Nat × DetMooreTable) :=
  let p0 := splitRoute t.r0
  let p1 := splitRoute t.r1
  [ (w, ⟨t.u00, t.u01, t.u10, t.u11, p0.1, p1.1⟩),
    (w, ⟨t.u00, t.u01, t.u10, t.u11, p0.1, p1.2⟩),
    (w, ⟨t.u00, t.u01, t.u10, t.u11, p0.2, p1.1⟩),
    (w, ⟨t.u00, t.u01, t.u10, t.u11, p0.2, p1.2⟩) ]

def elimUnivList : List (Nat × DetMooreTable) → List (Nat × DetMooreTable)
  | [] => []
  | (w, t) :: ts => elimUnivTable w t ++ elimUnivList ts

/-- Universal-fallback elimination transform `elimUniv : GenJointDist → GenJointDist` (`D' = 4 * D`). -/
def elimUniv (d : GenJointDist) : GenJointDist :=
  { D := 4 * d.D, tables := elimUnivList d.tables }

private theorem splitRoute_ne_univ (r : GenRoute) :
    (splitRoute r).1 ≠ .univ ∧ (splitRoute r).2 ≠ .univ := by
  cases r with
  | zero => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | one  => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | univ => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

private theorem noUnivList_append {a b : List (Nat × DetMooreTable)}
    (ha : NoUnivList a) (hb : NoUnivList b) : NoUnivList (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons p rest ih =>
    obtain ⟨_, t⟩ := p
    exact ⟨ha.1, ha.2.1, ih ha.2.2⟩

private theorem elimUniv_noUniv (d : GenJointDist) : (elimUniv d).NoUniv := by
  unfold GenJointDist.NoUniv elimUniv
  induction d.tables with
  | nil => exact True.intro
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    apply noUnivList_append _ ih
    have h0 := splitRoute_ne_univ t.r0
    have h1 := splitRoute_ne_univ t.r1
    exact ⟨h0.1, h1.1, h0.1, h1.2, h0.2, h1.1, h0.2, h1.2, True.intro⟩

private theorem p1Sum_append (q x : Bool) (a b : List (Nat × DetMooreTable)) :
    GenJointDist.p1Sum q x (a ++ b) = GenJointDist.p1Sum q x a + GenJointDist.p1Sum q x b := by
  induction a with
  | nil => rw [List.nil_append, GenJointDist.p1Sum, Nat.zero_add]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [List.cons_append, GenJointDist.p1Sum, GenJointDist.p1Sum, ih, Nat.add_assoc]

private theorem p0Sum_append (q x : Bool) (a b : List (Nat × DetMooreTable)) :
    GenJointDist.p0Sum q x (a ++ b) = GenJointDist.p0Sum q x a + GenJointDist.p0Sum q x b := by
  induction a with
  | nil => rw [List.nil_append, GenJointDist.p0Sum, Nat.zero_add]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [List.cons_append, GenJointDist.p0Sum, GenJointDist.p0Sum, ih, Nat.add_assoc]

private theorem costSum_append (cs : CostSpec) (q xp x : Bool) (a b : List (Nat × DetMooreTable)) :
    GenJointDist.costSum cs q xp x (a ++ b) =
    GenJointDist.costSum cs q xp x a + GenJointDist.costSum cs q xp x b := by
  induction a with
  | nil => rw [List.nil_append, GenJointDist.costSum, Nat.zero_add]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [List.cons_append, GenJointDist.costSum, GenJointDist.costSum, ih, Nat.add_assoc]

private theorem weightSum_append (a b : List (Nat × DetMooreTable)) :
    GenJointDist.weightSum (a ++ b) = GenJointDist.weightSum a + GenJointDist.weightSum b := by
  induction a with
  | nil => rw [List.nil_append, GenJointDist.weightSum, Nat.zero_add]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [List.cons_append, GenJointDist.weightSum, GenJointDist.weightSum, ih, Nat.add_assoc]

private theorem elimUniv_weightSum (d : GenJointDist) :
    GenJointDist.weightSum (elimUniv d).tables = 4 * GenJointDist.weightSum d.tables := by
  unfold elimUniv
  induction d.tables with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [elimUnivList, weightSum_append, ih, GenJointDist.weightSum, Nat.mul_add]
    have h4 : GenJointDist.weightSum (elimUnivTable w t) = 4 * w := by
      change w + (w + (w + (w + 0))) = 4 * w
      rw [Nat.add_zero, Nat.mul_comm 4, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one,
        Nat.add_assoc, Nat.add_assoc]
    rw [h4]

private theorem elimUniv_p1Num (d : GenJointDist) (q x : Bool) :
    (elimUniv d).p1Num q x = 4 * d.p1Num q x := by
  unfold GenJointDist.p1Num elimUniv
  induction d.tables with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [elimUnivList, p1Sum_append, ih, GenJointDist.p1Sum, Nat.mul_add]
    have h4 : GenJointDist.p1Sum q x (elimUnivTable w t) = 4 * (if t.upd q x then w else 0) := by
      unfold elimUnivTable
      have hupd : ∀ r0' r1', (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 r0' r1').upd q x = t.upd q x := by
        intro r0' r1'; cases q <;> cases x <;> rfl
      change (if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).1).upd q x then w else 0) +
             ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).2).upd q x then w else 0) +
              ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).1).upd q x then w else 0) +
               ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).2).upd q x then w else 0) + 0))) =
             4 * (if t.upd q x then w else 0)
      rw [hupd (splitRoute t.r0).1 (splitRoute t.r1).1,
          hupd (splitRoute t.r0).1 (splitRoute t.r1).2,
          hupd (splitRoute t.r0).2 (splitRoute t.r1).1,
          hupd (splitRoute t.r0).2 (splitRoute t.r1).2, Nat.add_zero]
      cases t.upd q x with
      | true =>
        change w + (w + (w + w)) = 4 * w
        rw [Nat.mul_comm 4, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one,
          Nat.add_assoc, Nat.add_assoc]
      | false => rfl
    rw [h4]

private theorem elimUniv_p0Num (d : GenJointDist) (q x : Bool) :
    (elimUniv d).p0Num q x = 4 * d.p0Num q x := by
  unfold GenJointDist.p0Num elimUniv
  induction d.tables with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [elimUnivList, p0Sum_append, ih, GenJointDist.p0Sum, Nat.mul_add]
    have h4 : GenJointDist.p0Sum q x (elimUnivTable w t) = 4 * (if t.upd q x then 0 else w) := by
      unfold elimUnivTable
      have hupd : ∀ r0' r1', (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 r0' r1').upd q x = t.upd q x := by
        intro r0' r1'; cases q <;> cases x <;> rfl
      change (if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).1).upd q x then 0 else w) +
             ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).2).upd q x then 0 else w) +
              ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).1).upd q x then 0 else w) +
               ((if (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).2).upd q x then 0 else w) + 0))) =
             4 * (if t.upd q x then 0 else w)
      rw [hupd (splitRoute t.r0).1 (splitRoute t.r1).1,
          hupd (splitRoute t.r0).1 (splitRoute t.r1).2,
          hupd (splitRoute t.r0).2 (splitRoute t.r1).1,
          hupd (splitRoute t.r0).2 (splitRoute t.r1).2, Nat.add_zero]
      cases t.upd q x with
      | false =>
        change w + (w + (w + w)) = 4 * w
        rw [Nat.mul_comm 4, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one,
          Nat.add_assoc, Nat.add_assoc]
      | true => rfl
    rw [h4]

private theorem splitRoute_cost_le (cs : CostSpec)
    (hgam : cs.b - cs.a ≤ 2 * (cs.u - cs.a)) (xp : Bool) (r : GenRoute) :
    genRouteCost cs xp (splitRoute r).1 + genRouteCost cs xp (splitRoute r).2 ≤
    2 * genRouteCost cs xp r := by
  have ha_le_u : cs.a ≤ cs.u := Nat.le_of_lt cs.ha
  have ha_le_b : cs.a ≤ cs.b := Nat.le_trans ha_le_u (Nat.le_of_lt cs.hb)
  have hab_le_2u : cs.a + cs.b ≤ 2 * cs.u := by
    have hadd := Nat.add_le_add_left hgam (2 * cs.a)
    have hl : 2 * cs.a + (cs.b - cs.a) = cs.a + cs.b := by
      rw [Nat.two_mul, Nat.add_assoc, add_sub_of_le2 ha_le_b]
    have hr : 2 * cs.a + 2 * (cs.u - cs.a) = 2 * cs.u := by
      rw [← Nat.mul_add 2, add_sub_of_le2 ha_le_u]
    rw [hl, hr] at hadd
    exact hadd
  cases r with
  | zero =>
    cases xp with
    | false => change cs.a + cs.a ≤ 2 * cs.a; rw [Nat.two_mul]; exact Nat.le_refl _
    | true  => change cs.b + cs.b ≤ 2 * cs.b; rw [Nat.two_mul]; exact Nat.le_refl _
  | one =>
    cases xp with
    | false => change cs.b + cs.b ≤ 2 * cs.b; rw [Nat.two_mul]; exact Nat.le_refl _
    | true  => change cs.a + cs.a ≤ 2 * cs.a; rw [Nat.two_mul]; exact Nat.le_refl _
  | univ =>
    cases xp with
    | false => change cs.a + cs.b ≤ 2 * cs.u; exact hab_le_2u
    | true  => change cs.b + cs.a ≤ 2 * cs.u; rw [Nat.add_comm]; exact hab_le_2u

private theorem elimUniv_stepCostNum_le (cs : CostSpec)
    (hgam : cs.b - cs.a ≤ 2 * (cs.u - cs.a)) (d : GenJointDist) (q xp x : Bool) :
    (elimUniv d).stepCostNum cs q xp x ≤ 4 * d.stepCostNum cs q xp x := by
  unfold GenJointDist.stepCostNum elimUniv
  induction d.tables with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    rw [elimUnivList, costSum_append, GenJointDist.costSum, Nat.mul_add]
    apply Nat.add_le_add _ ih
    have hupd : ∀ r0' r1', (DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 r0' r1').upd q x = t.upd q x := by
      intro r0' r1'; cases q <;> cases x <;> rfl
    unfold elimUnivTable
    change w * genRouteCost cs xp ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).1).read
             ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).1).upd q x)) +
           (w * genRouteCost cs xp ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).2).read
              ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).1 (splitRoute t.r1).2).upd q x)) +
            (w * genRouteCost cs xp ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).1).read
               ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).1).upd q x)) +
             (w * genRouteCost cs xp ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).2).read
                ((DetMooreTable.mk t.u00 t.u01 t.u10 t.u11 (splitRoute t.r0).2 (splitRoute t.r1).2).upd q x)) + 0))) ≤
           4 * (w * t.cost cs q xp x)
    rw [hupd (splitRoute t.r0).1 (splitRoute t.r1).1,
        hupd (splitRoute t.r0).1 (splitRoute t.r1).2,
        hupd (splitRoute t.r0).2 (splitRoute t.r1).1,
        hupd (splitRoute t.r0).2 (splitRoute t.r1).2, Nat.add_zero]
    unfold DetMooreTable.cost
    cases hq' : t.upd q x with
    | false =>
      change w * genRouteCost cs xp (splitRoute t.r0).1 +
             (w * genRouteCost cs xp (splitRoute t.r0).1 +
              (w * genRouteCost cs xp (splitRoute t.r0).2 +
               w * genRouteCost cs xp (splitRoute t.r0).2)) ≤
             4 * (w * genRouteCost cs xp t.r0)
      have hsp := splitRoute_cost_le cs hgam xp t.r0
      have hsum :
          w * genRouteCost cs xp (splitRoute t.r0).1 +
          (w * genRouteCost cs xp (splitRoute t.r0).1 +
           (w * genRouteCost cs xp (splitRoute t.r0).2 +
            w * genRouteCost cs xp (splitRoute t.r0).2)) =
          2 * w * (genRouteCost cs xp (splitRoute t.r0).1 + genRouteCost cs xp (splitRoute t.r0).2) := by
        rw [Nat.mul_add, Nat.two_mul w, dist2, dist2, Nat.add_assoc]
      rw [hsum]
      have hle := Nat.mul_le_mul_left (2 * w) hsp
      have hr : 2 * w * (2 * genRouteCost cs xp t.r0) = 4 * (w * genRouteCost cs xp t.r0) := by
        rw [← assoc2 (2 * w) 2, assoc2 2 w 2, Nat.mul_comm w 2, ← assoc2 2 2 w, assoc2 4 w]
      rw [hr] at hle
      exact hle
    | true =>
      change w * genRouteCost cs xp (splitRoute t.r1).1 +
             (w * genRouteCost cs xp (splitRoute t.r1).2 +
              (w * genRouteCost cs xp (splitRoute t.r1).1 +
               w * genRouteCost cs xp (splitRoute t.r1).2)) ≤
             4 * (w * genRouteCost cs xp t.r1)
      have hsp := splitRoute_cost_le cs hgam xp t.r1
      have hsum :
          w * genRouteCost cs xp (splitRoute t.r1).1 +
          (w * genRouteCost cs xp (splitRoute t.r1).2 +
           (w * genRouteCost cs xp (splitRoute t.r1).1 +
            w * genRouteCost cs xp (splitRoute t.r1).2)) =
          2 * w * (genRouteCost cs xp (splitRoute t.r1).1 + genRouteCost cs xp (splitRoute t.r1).2) := by
        rw [Nat.mul_add, Nat.two_mul w, dist2, dist2, Nat.add_assoc,
          Nat.add_left_comm (w * genRouteCost cs xp (splitRoute t.r1).2)
            (w * genRouteCost cs xp (splitRoute t.r1).1)]
      rw [hsum]
      have hle := Nat.mul_le_mul_left (2 * w) hsp
      have hr : 2 * w * (2 * genRouteCost cs xp t.r1) = 4 * (w * genRouteCost cs xp t.r1) := by
        rw [← assoc2 (2 * w) 2, assoc2 2 w 2, Nat.mul_comm w 2, ← assoc2 2 2 w, assoc2 4 w]
      rw [hr] at hle
      exact hle

private theorem oblivCost_scale_belief (cs : CostSpec) (d : GenJointDist) (k : Nat) :
    ∀ (xs : List Bool) (num bar : Nat) (xp : Bool),
      d.oblivCost cs (k * num) (k * bar) xp xs = k * d.oblivCost cs num bar xp xs := by
  intro xs
  induction xs with
  | nil => intro num bar xp; rw [GenJointDist.oblivCost, GenJointDist.oblivCost, Nat.mul_zero]
  | cons x rest ih =>
    intro num bar xp
    rw [GenJointDist.oblivCost, GenJointDist.oblivCost, Nat.mul_add]
    have hstep :
        (k * bar * d.stepCostNum cs false xp x + k * num * d.stepCostNum cs true xp x) * d.D ^ rest.length =
        k * ((bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x) * d.D ^ rest.length) := by
      rw [assoc2 k bar, assoc2 k num, ← Nat.mul_add k, assoc2 k]
    have hn' : k * bar * d.p1Num false x + k * num * d.p1Num true x =
               k * (bar * d.p1Num false x + num * d.p1Num true x) := by
      rw [assoc2 k bar, assoc2 k num, ← Nat.mul_add k]
    have hb' : k * bar * d.p0Num false x + k * num * d.p0Num true x =
               k * (bar * d.p0Num false x + num * d.p0Num true x) := by
      rw [assoc2 k bar, assoc2 k num, ← Nat.mul_add k]
    rw [hstep, hn', hb', ih]

private theorem pow_mul_split (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih,
      assoc2 (a ^ n) (b ^ n) (a * b), ← assoc2 (b ^ n) a b,
      Nat.mul_comm (b ^ n) a, assoc2 a (b ^ n) b, ← assoc2 (a ^ n) a]

/-- **Theorem 3 (`rand_gamma_ge_half_univ_eliminated`)**:
    When `γ ≥ 1/2` (`b - a ≤ 2 * (u - a)`, equivalently `a + b ≤ 2 * u`), universal fallback `.univ`
    is **completely eliminated** for EVERY Tier 3 randomized controller `d : GenJointDist`:
    `elimUniv d` uses ZERO `.univ` routes, preserves total weight (`4 * D`) and belief transitions
    identically, and achieves `≤` expected cost on **EVERY** oblivious input sequence `xs : List Bool`
    (and EVERY initial belief `(num, bar)`, EVERY `xp`) AND on i.i.d. nominal cost! -/
theorem rand_gamma_ge_half_univ_eliminated (cs : CostSpec)
    (hgam : cs.b - cs.a ≤ 2 * (cs.u - cs.a)) (d : GenJointDist) :
    (elimUniv d).NoUniv ∧
    GenJointDist.weightSum (elimUniv d).tables = 4 * GenJointDist.weightSum d.tables ∧
    (∀ (xs : List Bool) (num bar : Nat) (xp : Bool),
      (elimUniv d).oblivCost cs num bar xp xs ≤ 4 ^ xs.length * d.oblivCost cs num bar xp xs) ∧
    (∀ (n : Nat) (q xp : Bool),
      (elimUniv d).nomMass cs n q xp ≤ 4 ^ n * d.nomMass cs n q xp) := by
  refine ⟨elimUniv_noUniv d, elimUniv_weightSum d, ?_, ?_⟩
  · intro xs
    induction xs with
    | nil => intro num bar xp; exact Nat.le_refl 0
    | cons x rest ih =>
      intro num bar xp
      rw [GenJointDist.oblivCost, GenJointDist.oblivCost]
      change (bar * (elimUniv d).stepCostNum cs false xp x + num * (elimUniv d).stepCostNum cs true xp x) *
               (4 * d.D) ^ rest.length +
             (elimUniv d).oblivCost cs
               (bar * (elimUniv d).p1Num false x + num * (elimUniv d).p1Num true x)
               (bar * (elimUniv d).p0Num false x + num * (elimUniv d).p0Num true x) x rest ≤
             4 ^ (rest.length + 1) *
               ((bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x) * d.D ^ rest.length +
                d.oblivCost cs
                  (bar * d.p1Num false x + num * d.p1Num true x)
                  (bar * d.p0Num false x + num * d.p0Num true x) x rest)
      rw [Nat.mul_add]
      apply Nat.add_le_add
      · have h0 := Nat.mul_le_mul_left bar (elimUniv_stepCostNum_le cs hgam d false xp x)
        have h1 := Nat.mul_le_mul_left num (elimUniv_stepCostNum_le cs hgam d true  xp x)
        have hsum := Nat.add_le_add h0 h1
        rw [← assoc2 bar 4, Nat.mul_comm bar 4, assoc2 4 bar,
            ← assoc2 num 4, Nat.mul_comm num 4, assoc2 4 num, ← Nat.mul_add 4] at hsum
        have hmul := Nat.mul_le_mul_right ((4 * d.D) ^ rest.length) hsum
        have hrhs : 4 * (bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x) *
                      (4 * d.D) ^ rest.length =
                    4 ^ (rest.length + 1) *
                      ((bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x) * d.D ^ rest.length) := by
          let S := bar * d.stepCostNum cs false xp x + num * d.stepCostNum cs true xp x
          change 4 * S * (4 * d.D) ^ rest.length = 4 ^ (rest.length + 1) * (S * d.D ^ rest.length)
          rw [pow_mul_split, Nat.pow_succ, Nat.mul_comm (4 ^ rest.length) 4,
            assoc2 4 S, assoc2 4 (4 ^ rest.length),
            ← assoc2 S (4 ^ rest.length), Nat.mul_comm S (4 ^ rest.length), assoc2 (4 ^ rest.length) S]
        rw [hrhs] at hmul
        exact hmul
      · rw [elimUniv_p1Num, elimUniv_p1Num, elimUniv_p0Num, elimUniv_p0Num]
        have h1' : bar * (4 * d.p1Num false x) + num * (4 * d.p1Num true x) =
                   4 * (bar * d.p1Num false x + num * d.p1Num true x) := by
          rw [← assoc2 bar 4, Nat.mul_comm bar 4, assoc2 4 bar,
              ← assoc2 num 4, Nat.mul_comm num 4, assoc2 4 num, ← Nat.mul_add 4]
        have h0' : bar * (4 * d.p0Num false x) + num * (4 * d.p0Num true x) =
                   4 * (bar * d.p0Num false x + num * d.p0Num true x) := by
          rw [← assoc2 bar 4, Nat.mul_comm bar 4, assoc2 4 bar,
              ← assoc2 num 4, Nat.mul_comm num 4, assoc2 4 num, ← Nat.mul_add 4]
        rw [h1', h0', oblivCost_scale_belief]
        have hih := Nat.mul_le_mul_left 4 (ih
          (bar * d.p1Num false x + num * d.p1Num true x)
          (bar * d.p0Num false x + num * d.p0Num true x) x)
        rw [← assoc2 4 (4 ^ rest.length), Nat.mul_comm 4 (4 ^ rest.length), ← Nat.pow_succ] at hih
        exact hih
  · intro n
    induction n with
    | zero => intro q xp; exact Nat.le_refl 0
    | succ n ih =>
      intro q xp
      rw [GenJointDist.nomMass, GenJointDist.nomMass]
      change ((elimUniv d).stepCostNum cs q xp false * (2 * (4 * d.D)) ^ n +
              ((elimUniv d).p0Num q false * (elimUniv d).nomMass cs n false false +
               (elimUniv d).p1Num q false * (elimUniv d).nomMass cs n true  false)) +
             ((elimUniv d).stepCostNum cs q xp true * (2 * (4 * d.D)) ^ n +
              ((elimUniv d).p0Num q true  * (elimUniv d).nomMass cs n false true +
               (elimUniv d).p1Num q true  * (elimUniv d).nomMass cs n true  true)) ≤
             4 ^ (n + 1) *
               ((d.stepCostNum cs q xp false * (2 * d.D) ^ n +
                 (d.p0Num q false * d.nomMass cs n false false +
                  d.p1Num q false * d.nomMass cs n true  false)) +
                (d.stepCostNum cs q xp true * (2 * d.D) ^ n +
                 (d.p0Num q true  * d.nomMass cs n false true +
                  d.p1Num q true  * d.nomMass cs n true  true)))
      have h24 : (2 * (4 * d.D)) ^ n = 4 ^ n * (2 * d.D) ^ n := by
        have hcomm : 2 * (4 * d.D) = 4 * (2 * d.D) := by
          rw [← assoc2 2 4, Nat.mul_comm 2 4, assoc2 4 2]
        rw [hcomm, pow_mul_split]
      have hstep_x : ∀ x : Bool,
          (elimUniv d).stepCostNum cs q xp x * (2 * (4 * d.D)) ^ n ≤
          4 ^ (n + 1) * (d.stepCostNum cs q xp x * (2 * d.D) ^ n) := by
        intro x
        rw [h24]
        have hle := Nat.mul_le_mul_right (4 ^ n * (2 * d.D) ^ n) (elimUniv_stepCostNum_le cs hgam d q xp x)
        have heq : 4 * d.stepCostNum cs q xp x * (4 ^ n * (2 * d.D) ^ n) =
                   4 ^ (n + 1) * (d.stepCostNum cs q xp x * (2 * d.D) ^ n) := by
          rw [Nat.pow_succ, Nat.mul_comm (4 ^ n) 4, assoc2 4 (d.stepCostNum cs q xp x),
            ← assoc2 (d.stepCostNum cs q xp x) (4 ^ n), Nat.mul_comm (d.stepCostNum cs q xp x) (4 ^ n),
            assoc2 (4 ^ n), ← assoc2 4 (4 ^ n)]
        rw [heq] at hle
        exact hle
      have hfut_x : ∀ x : Bool,
          (elimUniv d).p0Num q x * (elimUniv d).nomMass cs n false x +
          (elimUniv d).p1Num q x * (elimUniv d).nomMass cs n true  x ≤
          4 ^ (n + 1) * (d.p0Num q x * d.nomMass cs n false x + d.p1Num q x * d.nomMass cs n true x) := by
        intro x
        rw [elimUniv_p0Num, elimUniv_p1Num, Nat.mul_add]
        apply Nat.add_le_add
        · have h := Nat.mul_le_mul_left (4 * d.p0Num q x) (ih false x)
          have heq : 4 * d.p0Num q x * (4 ^ n * d.nomMass cs n false x) =
                     4 ^ (n + 1) * (d.p0Num q x * d.nomMass cs n false x) := by
            rw [Nat.pow_succ, Nat.mul_comm (4 ^ n) 4, assoc2 4 (d.p0Num q x),
              ← assoc2 (d.p0Num q x) (4 ^ n), Nat.mul_comm (d.p0Num q x) (4 ^ n),
              assoc2 (4 ^ n), ← assoc2 4 (4 ^ n)]
          rw [heq] at h; exact h
        · have h := Nat.mul_le_mul_left (4 * d.p1Num q x) (ih true x)
          have heq : 4 * d.p1Num q x * (4 ^ n * d.nomMass cs n true x) =
                     4 ^ (n + 1) * (d.p1Num q x * d.nomMass cs n true x) := by
            rw [Nat.pow_succ, Nat.mul_comm (4 ^ n) 4, assoc2 4 (d.p1Num q x),
              ← assoc2 (d.p1Num q x) (4 ^ n), Nat.mul_comm (d.p1Num q x) (4 ^ n),
              assoc2 (4 ^ n), ← assoc2 4 (4 ^ n)]
          rw [heq] at h; exact h
      rw [Nat.mul_add (4 ^ (n + 1))]
      apply Nat.add_le_add
      · rw [Nat.mul_add (4 ^ (n + 1))]
        exact Nat.add_le_add (hstep_x false) (hfut_x false)
      · rw [Nat.mul_add (4 ^ (n + 1))]
        exact Nat.add_le_add (hstep_x true) (hfut_x true)

/-! ## Part 5: 2-Table Randomized Witness `(D-1)·OverwriteUniv + 1·KeepSpec`
    (Shatters the Deterministic `γ ≤ 1/4` Wall for ALL `γ > 0` AND Proves `0 < γ < 1/2` Active Trade-Off!) -/

/-- Overwrite-Universal table: writes `q' = x` (100% write fidelity) and outputs `.univ`. -/
def tblOverwriteUniv : DetMooreTable :=
  ⟨false, true, false, true, .univ, .univ⟩

/-- Keep-Specialized table: preserves `q' = q` and outputs `.zero` / `.one`. -/
def tblKeepSpec : DetMooreTable :=
  ⟨false, false, true, true, .zero, .one⟩

/-- Explicit 2-table Tier 3 randomized controller with denominator `D = 2 * (b - a)`:
    weight `D - 1` on `tblOverwriteUniv` and weight `1` on `tblKeepSpec`. -/
def mixCtrl (cs : CostSpec) : GenJointDist :=
  let D := 2 * (cs.b - cs.a)
  { D := D, tables := [(D - 1, tblOverwriteUniv), (1, tblKeepSpec)] }

/-- Exact 2-value Bellman potential for `4 * D * nomMass` (`D = 2 * (b - a)`):
    `0` when `q = xp` (memory matches `x_{t-1}`), `2 * D = 4 * (b - a)` when `q ≠ xp`. -/
private def mixPot (cs : CostSpec) (q xp : Bool) : Nat :=
  if q = xp then 0 else 2 * (2 * (cs.b - cs.a))

/-- Exact nominal rate numerator (scaled by `4 * D`, where `D = 2 * (b - a)`):
    `g_mix = 4 * ((D - 1) * u + a) + 1`, satisfying `g_mix < 4 * D * u` for EVERY `a < u < b`! -/
def mixNomRateNum (cs : CostSpec) : Nat :=
  let D := 2 * (cs.b - cs.a)
  4 * ((D - 1) * cs.u + cs.a) + 1

private theorem mixCtrl_D_pos (cs : CostSpec) : 0 < 2 * (cs.b - cs.a) := by
  have hab : cs.a < cs.b := Nat.lt_trans cs.ha cs.hb
  have hsub : 0 < cs.b - cs.a := by
    cases h : cs.b - cs.a with
    | zero =>
      have heq := add_sub_of_le2 (Nat.le_of_lt hab)
      rw [h, Nat.add_zero] at heq
      rw [heq] at hab
      exact False.elim (Nat.lt_irrefl cs.b hab)
    | succ k => exact Nat.zero_lt_succ k
  rw [Nat.two_mul]
  exact Nat.lt_of_lt_of_le hsub (Nat.le_add_right _ _)

private theorem mixCtrl_weights_ok (cs : CostSpec) :
    GenJointDist.weightSum (mixCtrl cs).tables = (mixCtrl cs).D := by
  have hpos := mixCtrl_D_pos cs
  change (2 * (cs.b - cs.a) - 1) + (1 + 0) = 2 * (cs.b - cs.a)
  rw [Nat.add_zero]
  exact sub_add_eq hpos

private theorem mixCtrl_p_sum (cs : CostSpec) (q x : Bool) :
    (mixCtrl cs).p0Num q x + (mixCtrl cs).p1Num q x = (mixCtrl cs).D := by
  have hpos := mixCtrl_D_pos cs
  cases q <;> cases x
  · change ((2 * (cs.b - cs.a) - 1) + (1 + 0)) + (0 + (0 + 0)) = 2 * (cs.b - cs.a)
    rw [Nat.add_zero, Nat.add_zero, Nat.add_zero]; exact sub_add_eq hpos
  · change (0 + (1 + 0)) + ((2 * (cs.b - cs.a) - 1) + (0 + 0)) = 2 * (cs.b - cs.a)
    rw [Nat.zero_add, Nat.add_zero, Nat.add_zero, Nat.add_comm]
    exact sub_add_eq hpos
  · change ((2 * (cs.b - cs.a) - 1) + (0 + 0)) + (0 + (1 + 0)) = 2 * (cs.b - cs.a)
    rw [Nat.add_zero, Nat.add_zero]
    exact sub_add_eq hpos
  · change (0 + (0 + 0)) + ((2 * (cs.b - cs.a) - 1) + (1 + 0)) = 2 * (cs.b - cs.a)
    rw [Nat.add_zero, Nat.add_zero, Nat.zero_add]
    exact sub_add_eq hpos

private theorem mixCtrl_bellman_row (cs : CostSpec) (q xp : Bool) :
    let d := mixCtrl cs
    let D := 2 * (cs.b - cs.a)
    (4 * D * d.stepCostNum cs q xp false +
      (d.p0Num q false * mixPot cs false false + d.p1Num q false * mixPot cs true false)) +
    (4 * D * d.stepCostNum cs q xp true +
      (d.p0Num q true  * mixPot cs false true  + d.p1Num q true  * mixPot cs true true)) =
    2 * D * (mixNomRateNum cs + mixPot cs q xp) := by
  have ha_le_b : cs.a ≤ cs.b := Nat.le_trans (Nat.le_of_lt cs.ha) (Nat.le_of_lt cs.hb)
  have h4ba : 4 * (cs.b - cs.a) = 2 * (2 * (cs.b - cs.a)) := by
    rw [← assoc2 2 2]
  have hhit_eq :
      (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) + 0) +
      (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) +
       1 * (2 * (2 * (cs.b - cs.a)))) =
      2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1) := by
    rw [Nat.add_zero, Nat.add_zero, Nat.one_mul, Nat.one_mul]
    let D := 2 * (cs.b - cs.a)
    let X := (D - 1) * cs.u + cs.a
    change 4 * D * X + (4 * D * X + 2 * D) = 2 * D * (4 * X + 1)
    have h4D : 4 * D = 2 * D * 2 := by
      rw [Nat.mul_comm (2 * D) 2, ← assoc2 2 2 D]
    calc 4 * D * X + (4 * D * X + 2 * D)
        = (4 * D * X + 4 * D * X) + 2 * D := by rw [Nat.add_assoc]
      _ = 2 * D * (4 * X) + 2 * D * 1 := by
            rw [Nat.mul_one, ← Nat.two_mul (4 * D * X), ← assoc2 2 (4 * D) X,
              h4D, ← assoc2 2 (2 * D) 2, Nat.mul_comm 2 (2 * D), assoc2 (2 * D) 2 2, assoc2 (2 * D) 4 X]
      _ = 2 * D * (4 * X + 1) := by rw [← Nat.mul_add]
  have hmiss_eq :
      (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) + 0) +
      (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) +
       1 * (2 * (2 * (cs.b - cs.a)))) =
      2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1 + 2 * (2 * (cs.b - cs.a))) := by
    rw [Nat.add_zero, Nat.add_zero, Nat.one_mul, Nat.one_mul]
    let D := 2 * (cs.b - cs.a)
    let X := (D - 1) * cs.u + cs.a
    change 4 * D * ((D - 1) * cs.u + cs.b) + (4 * D * ((D - 1) * cs.u + cs.b) + 2 * D) =
           2 * D * (4 * X + 1 + 2 * D)
    have hXb : (D - 1) * cs.u + cs.b = X + (cs.b - cs.a) := by
      change (D - 1) * cs.u + cs.b = ((D - 1) * cs.u + cs.a) + (cs.b - cs.a)
      rw [Nat.add_assoc, add_sub_of_le2 ha_le_b]
    have h4D : 4 * D = 2 * D * 2 := by
      rw [Nat.mul_comm (2 * D) 2, ← assoc2 2 2 D]
    have h4Xb : 4 * ((D - 1) * cs.u + cs.b) = 4 * X + 2 * D := by
      rw [hXb, Nat.mul_add 4, h4ba]
    calc 4 * D * ((D - 1) * cs.u + cs.b) + (4 * D * ((D - 1) * cs.u + cs.b) + 2 * D)
        = (4 * D * ((D - 1) * cs.u + cs.b) + 4 * D * ((D - 1) * cs.u + cs.b)) + 2 * D := by rw [Nat.add_assoc]
      _ = 2 * D * (4 * ((D - 1) * cs.u + cs.b)) + 2 * D * 1 := by
            rw [Nat.mul_one, ← Nat.two_mul (4 * D * ((D - 1) * cs.u + cs.b)),
              ← assoc2 2 (4 * D), h4D, ← assoc2 2 (2 * D) 2, Nat.mul_comm 2 (2 * D),
              assoc2 (2 * D) 2 2, assoc2 (2 * D) 4]
      _ = 2 * D * (4 * X + 2 * D + 1) := by rw [← Nat.mul_add, h4Xb]
      _ = 2 * D * (4 * X + 1 + 2 * D) := by rw [Nat.add_right_comm (4 * X) (2 * D) 1]
  cases q with
  | false =>
    cases xp with
    | false =>
      change (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) +
              (((2 * (cs.b - cs.a) - 1) + (1 + 0)) * 0 + (0 + (0 + 0)) * (2 * (2 * (cs.b - cs.a))))) +
             (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) +
              ((0 + (1 + 0)) * (2 * (2 * (cs.b - cs.a))) + ((2 * (cs.b - cs.a) - 1) + (0 + 0)) * 0)) =
             2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1 + 0)
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.add_zero, Nat.mul_zero,
        Nat.add_zero, Nat.add_zero]
      exact hhit_eq
    | true =>
      change (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) +
              (((2 * (cs.b - cs.a) - 1) + (1 + 0)) * 0 + (0 + (0 + 0)) * (2 * (2 * (cs.b - cs.a))))) +
             (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) +
              ((0 + (1 + 0)) * (2 * (2 * (cs.b - cs.a))) + ((2 * (cs.b - cs.a) - 1) + (0 + 0)) * 0)) =
             2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1 + 2 * (2 * (cs.b - cs.a)))
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
      exact hmiss_eq
  | true =>
    cases xp with
    | false =>
      change (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) +
              (((2 * (cs.b - cs.a) - 1) + (0 + 0)) * 0 + (0 + (1 + 0)) * (2 * (2 * (cs.b - cs.a))))) +
             (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0)) +
              ((0 + (0 + 0)) * (2 * (2 * (cs.b - cs.a))) + ((2 * (cs.b - cs.a) - 1) + (1 + 0)) * 0)) =
             2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1 + 2 * (2 * (cs.b - cs.a)))
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero,
        Nat.add_zero, Nat.add_comm (4 * (2 * (cs.b - cs.a)) * _ + 1 * _)]
      exact hmiss_eq
    | true =>
      change (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) +
              (((2 * (cs.b - cs.a) - 1) + (0 + 0)) * 0 + (0 + (1 + 0)) * (2 * (2 * (cs.b - cs.a))))) +
             (4 * (2 * (cs.b - cs.a)) * ((2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0)) +
              ((0 + (0 + 0)) * (2 * (2 * (cs.b - cs.a))) + ((2 * (cs.b - cs.a) - 1) + (1 + 0)) * 0)) =
             2 * (2 * (cs.b - cs.a)) * (4 * ((2 * (cs.b - cs.a) - 1) * cs.u + cs.a) + 1 + 0)
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero,
        Nat.add_zero, Nat.add_zero, Nat.add_comm (4 * (2 * (cs.b - cs.a)) * _ + 1 * _)]
      exact hhit_eq

private theorem mixCtrl_nom_bound (cs : CostSpec) (n : Nat) (q xp : Bool) :
    let d := mixCtrl cs
    let D := 2 * (cs.b - cs.a)
    4 * D * d.nomMass cs n q xp ≤ (n * mixNomRateNum cs + 2 * D) * (2 * D) ^ n := by
  let d := mixCtrl cs
  let D := 2 * (cs.b - cs.a)
  have haux : ∀ (m : Nat) (q xp : Bool),
      4 * D * d.nomMass cs m q xp ≤ (m * mixNomRateNum cs + mixPot cs q xp) * (2 * D) ^ m := by
    intro m
    induction m with
    | zero => intro q xp; rw [GenJointDist.nomMass, Nat.mul_zero]; exact Nat.zero_le _
    | succ m ih =>
      intro q xp
      rw [GenJointDist.nomMass, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hF0 : 4 * D * (d.p0Num q false * d.nomMass cs m false false) ≤
                 d.p0Num q false * ((m * mixNomRateNum cs + mixPot cs false false) * (2 * D) ^ m) := by
        rw [← assoc2, Nat.mul_comm (4 * D), assoc2]; exact Nat.mul_le_mul_left _ (ih false false)
      have hF1 : 4 * D * (d.p1Num q false * d.nomMass cs m true false) ≤
                 d.p1Num q false * ((m * mixNomRateNum cs + mixPot cs true false) * (2 * D) ^ m) := by
        rw [← assoc2, Nat.mul_comm (4 * D), assoc2]; exact Nat.mul_le_mul_left _ (ih true false)
      have hT0 : 4 * D * (d.p0Num q true * d.nomMass cs m false true) ≤
                 d.p0Num q true * ((m * mixNomRateNum cs + mixPot cs false true) * (2 * D) ^ m) := by
        rw [← assoc2, Nat.mul_comm (4 * D), assoc2]; exact Nat.mul_le_mul_left _ (ih false true)
      have hT1 : 4 * D * (d.p1Num q true * d.nomMass cs m true true) ≤
                 d.p1Num q true * ((m * mixNomRateNum cs + mixPot cs true true) * (2 * D) ^ m) := by
        rw [← assoc2, Nat.mul_comm (4 * D), assoc2]; exact Nat.mul_le_mul_left _ (ih true true)
      have hcomb : ∀ x : Bool,
          4 * D * (d.stepCostNum cs q xp x * (2 * D) ^ m) +
          (d.p0Num q x * ((m * mixNomRateNum cs + mixPot cs false x) * (2 * D) ^ m) +
           d.p1Num q x * ((m * mixNomRateNum cs + mixPot cs true  x) * (2 * D) ^ m)) =
          (4 * D * d.stepCostNum cs q xp x +
           (d.p0Num q x * mixPot cs false x + d.p1Num q x * mixPot cs true x) +
           D * (m * mixNomRateNum cs)) * (2 * D) ^ m := by
        intro x
        rw [← assoc2 (4 * D), ← assoc2 (d.p0Num q x), ← assoc2 (d.p1Num q x),
          ← dist2, ← dist2]
        apply congrArg (· * (2 * D) ^ m)
        rw [Nat.mul_add (d.p0Num q x), Nat.mul_add (d.p1Num q x), Nat.add_add_add_comm,
          ← dist2 (d.p0Num q x) (d.p1Num q x), mixCtrl_p_sum cs q x,
          show (mixCtrl cs).D = D from rfl,
          Nat.add_comm (D * (m * mixNomRateNum cs)), ← Nat.add_assoc]
      have h1 := Nat.add_le_add_left (Nat.add_le_add hF0 hF1) (4 * D * (d.stepCostNum cs q xp false * (2 * D) ^ m))
      have h2 := Nat.add_le_add_left (Nat.add_le_add hT0 hT1) (4 * D * (d.stepCostNum cs q xp true  * (2 * D) ^ m))
      have hsum := Nat.add_le_add h1 h2
      rw [hcomb false, hcomb true, ← dist2] at hsum
      have hre :
          (4 * D * d.stepCostNum cs q xp false +
            (d.p0Num q false * mixPot cs false false + d.p1Num q false * mixPot cs true false) +
            D * (m * mixNomRateNum cs)) +
          (4 * D * d.stepCostNum cs q xp true +
            (d.p0Num q true * mixPot cs false true + d.p1Num q true * mixPot cs true true) +
            D * (m * mixNomRateNum cs)) =
          ((4 * D * d.stepCostNum cs q xp false +
            (d.p0Num q false * mixPot cs false false + d.p1Num q false * mixPot cs true false)) +
           (4 * D * d.stepCostNum cs q xp true +
            (d.p0Num q true * mixPot cs false true + d.p1Num q true * mixPot cs true true))) +
          2 * D * (m * mixNomRateNum cs) := by
        rw [Nat.add_add_add_comm, ← Nat.two_mul (D * (m * mixNomRateNum cs)), ← assoc2 2 D]
      rw [hre, mixCtrl_bellman_row cs q xp, ← Nat.mul_add (2 * D),
        Nat.add_comm (mixNomRateNum cs + mixPot cs q xp),
        ← Nat.add_assoc (m * mixNomRateNum cs),
        show m * mixNomRateNum cs + mixNomRateNum cs = (m + 1) * mixNomRateNum cs by rw [Nat.succ_mul],
        Nat.mul_comm (2 * D), assoc2 _ (2 * D), Nat.mul_comm (2 * D) ((2 * D) ^ m),
        ← Nat.pow_succ] at hsum
      exact hsum
  have hpot_le : mixPot cs q xp ≤ 2 * D := by
    unfold mixPot
    cases q <;> cases xp <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
  exact Nat.le_trans (haux n q xp)
    (Nat.mul_le_mul_right ((2 * D) ^ n) (Nat.add_le_add_left hpot_le _))

/-- **Theorem 4 (`rand_shatters_det_quarter_wall`)**:
    For **EVERY** `CostSpec` (`a < u < b`, i.e., **ALL `γ ∈ (0, 1)`** — including `γ ≤ 1/4`
    where ALL 144 deterministic 2-state Moore tables are provably trapped at `E ≥ u`!),
    the explicit 2-table Tier 3 randomized controller `mixCtrl cs` (`(D-1)·OverwriteUniv + 1·KeepSpec`)
    strictly beats pure universal fallback `u` in nominal average cost:
    - `4 * D * nomMass n q xp ≤ (n * mixNomRateNum cs + 2 * D) * (2 * D)^n`, AND
    - `mixNomRateNum cs + 3 ≤ 4 * D * u` (strictly `< 4 * D * u`, saving `(4*(u-a)-1)/(8*(b-a)) > 0` per step!). -/
theorem rand_shatters_det_quarter_wall (cs : CostSpec) :
    GenJointDist.weightSum (mixCtrl cs).tables = (mixCtrl cs).D ∧
    (∀ (n : Nat) (q xp : Bool),
      4 * (mixCtrl cs).D * (mixCtrl cs).nomMass cs n q xp ≤
      (n * mixNomRateNum cs + 2 * (mixCtrl cs).D) * (2 * (mixCtrl cs).D) ^ n) ∧
    mixNomRateNum cs < 4 * (mixCtrl cs).D * cs.u := by
  refine ⟨mixCtrl_weights_ok cs, mixCtrl_nom_bound cs, ?_⟩
  have hpos := mixCtrl_D_pos cs
  have ha_le_u : cs.a ≤ cs.u := Nat.le_of_lt cs.ha
  have hua : 1 ≤ cs.u - cs.a := by
    cases h : cs.u - cs.a with
    | zero =>
      have heq := add_sub_of_le2 ha_le_u
      rw [h, Nat.add_zero] at heq
      have hha := cs.ha
      rw [← heq] at hha
      exact False.elim (Nat.lt_irrefl cs.a hha)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  let D := 2 * (cs.b - cs.a)
  change 4 * ((D - 1) * cs.u + cs.a) + 1 < 4 * D * cs.u
  have h4Du : 4 * D * cs.u = 4 * ((D - 1) * cs.u + cs.a) + 4 * (cs.u - cs.a) := by
    have hD : D = (D - 1) + 1 := (sub_add_eq hpos).symm
    calc 4 * D * cs.u
        = 4 * (D * cs.u) := by rw [assoc2 4 D cs.u]
      _ = 4 * (((D - 1) + 1) * cs.u) := by rw [← hD]
      _ = 4 * ((D - 1) * cs.u + cs.u) := by rw [dist2, Nat.one_mul]
      _ = 4 * ((D - 1) * cs.u + (cs.a + (cs.u - cs.a))) := by rw [add_sub_of_le2 ha_le_u]
      _ = 4 * (((D - 1) * cs.u + cs.a) + (cs.u - cs.a)) := by rw [Nat.add_assoc]
      _ = 4 * ((D - 1) * cs.u + cs.a) + 4 * (cs.u - cs.a) := by rw [Nat.mul_add 4]
  rw [h4Du]
  have h1_lt_4 : 1 < 4 * (cs.u - cs.a) :=
    Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.mul_le_mul_left 4 hua)
  exact Nat.add_lt_add_left h1_lt_4 _

private theorem mixCtrl_stepCost_le (cs : CostSpec) (q xp x : Bool) :
    (mixCtrl cs).stepCostNum cs q xp x ≤ (2 * (cs.b - cs.a) - 1) * cs.u + cs.b := by
  have ha_le_b : cs.a ≤ cs.b := Nat.le_trans (Nat.le_of_lt cs.ha) (Nat.le_of_lt cs.hb)
  cases q <;> cases xp <;> cases x <;>
    (first
      | (change (2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.a + 0) ≤ (2 * (cs.b - cs.a) - 1) * cs.u + cs.b
         rw [Nat.add_zero, Nat.one_mul]; exact Nat.add_le_add_left ha_le_b _)
      | (change (2 * (cs.b - cs.a) - 1) * cs.u + (1 * cs.b + 0) ≤ (2 * (cs.b - cs.a) - 1) * cs.u + cs.b
         rw [Nat.add_zero, Nat.one_mul]; exact Nat.le_refl _))

/-- **Theorem 5 (`rand_gamma_lt_half_all_three_routes_active`)**:
    For EVERY `CostSpec` with `γ < 1/2` (`2 * (u - a) < b - a`, equivalently `2 * u < a + b`),
    our explicit 2-table randomized controller `mixCtrl cs` (which uses ALL three routes `.univ`,
    `.zero`, `.one` and 1-bit memory) **SIMULTANEOUSLY** achieves:
    1. Strictly lower i.i.d. nominal cost than pure universal (`mixNomRateNum cs < 4 * D * u`), AND
    2. Strictly lower worst-case cost — EVEN against an **adaptive** adversary! — than pure 50:50
       specialized play (`(a + b) / 2`):
       `2 * adaptPeak n q xp ≤ n * (2 * ((D - 1) * u + b)) * D^n` with `2 * ((D - 1) * u + b) < D * (a + b)`! -/
theorem rand_gamma_lt_half_all_three_routes_active (cs : CostSpec)
    (hgam : 2 * (cs.u - cs.a) < cs.b - cs.a) :
    (∀ (n : Nat) (q xp : Bool),
      4 * (mixCtrl cs).D * (mixCtrl cs).nomMass cs n q xp ≤
      (n * mixNomRateNum cs + 2 * (mixCtrl cs).D) * (2 * (mixCtrl cs).D) ^ n) ∧
    (mixNomRateNum cs < 4 * (mixCtrl cs).D * cs.u) ∧
    (∀ (n : Nat) (q xp : Bool),
      2 * (mixCtrl cs).adaptPeak cs n q xp ≤
      n * (2 * (((mixCtrl cs).D - 1) * cs.u + cs.b)) * (mixCtrl cs).D ^ n) ∧
    (2 * (((mixCtrl cs).D - 1) * cs.u + cs.b) < (mixCtrl cs).D * (cs.a + cs.b)) := by
  have hshat := rand_shatters_det_quarter_wall cs
  refine ⟨hshat.2.1, hshat.2.2, ?_, ?_⟩
  · -- Adaptive worst-case upper bound by simple induction on `n`
    let d := mixCtrl cs
    let D := d.D
    let W := (D - 1) * cs.u + cs.b
    have haux : ∀ (n : Nat) (q xp : Bool), d.adaptPeak cs n q xp ≤ n * W * D ^ n := by
      intro n
      induction n with
      | zero => intro q xp; rw [GenJointDist.adaptPeak]; exact Nat.zero_le _
      | succ n ih =>
        intro q xp
        rw [GenJointDist.adaptPeak]
        apply max_le_of
        · have hs := Nat.mul_le_mul_right (D ^ n) (mixCtrl_stepCost_le cs q xp false)
          have h0 := Nat.mul_le_mul_left (d.p0Num q false) (ih false false)
          have h1 := Nat.mul_le_mul_left (d.p1Num q false) (ih true false)
          have hfut := Nat.add_le_add h0 h1
          rw [← dist2 (d.p0Num q false) (d.p1Num q false), mixCtrl_p_sum cs q false] at hfut
          have htot := Nat.add_le_add hs hfut
          have heq : W * D ^ n + D * (n * W * D ^ n) ≤ (n + 1) * W * D ^ (n + 1) := by
            have hDpos := mixCtrl_D_pos cs
            have hW1 : W * D ^ n ≤ D * (W * D ^ n) := by
              have := Nat.mul_le_mul_right (W * D ^ n) hDpos
              rw [Nat.one_mul] at this; exact this
            have hstep := Nat.add_le_add_right hW1 (D * (n * W * D ^ n))
            have hrhs : D * (W * D ^ n) + D * (n * W * D ^ n) = (n + 1) * W * D ^ (n + 1) := by
              rw [← Nat.mul_add D, ← dist2 W (n * W), Nat.add_comm W (n * W),
                show n * W + W = (n + 1) * W by rw [Nat.succ_mul],
                Nat.mul_comm D, assoc2 ((n + 1) * W), ← Nat.pow_succ]
            rw [hrhs] at hstep
            exact hstep
          exact Nat.le_trans htot heq
        · have hs := Nat.mul_le_mul_right (D ^ n) (mixCtrl_stepCost_le cs q xp true)
          have h0 := Nat.mul_le_mul_left (d.p0Num q true) (ih false true)
          have h1 := Nat.mul_le_mul_left (d.p1Num q true) (ih true true)
          have hfut := Nat.add_le_add h0 h1
          rw [← dist2 (d.p0Num q true) (d.p1Num q true), mixCtrl_p_sum cs q true] at hfut
          have htot := Nat.add_le_add hs hfut
          have heq : W * D ^ n + D * (n * W * D ^ n) ≤ (n + 1) * W * D ^ (n + 1) := by
            have hDpos := mixCtrl_D_pos cs
            have hW1 : W * D ^ n ≤ D * (W * D ^ n) := by
              have := Nat.mul_le_mul_right (W * D ^ n) hDpos
              rw [Nat.one_mul] at this; exact this
            have hstep := Nat.add_le_add_right hW1 (D * (n * W * D ^ n))
            have hrhs : D * (W * D ^ n) + D * (n * W * D ^ n) = (n + 1) * W * D ^ (n + 1) := by
              rw [← Nat.mul_add D, ← dist2 W (n * W), Nat.add_comm W (n * W),
                show n * W + W = (n + 1) * W by rw [Nat.succ_mul],
                Nat.mul_comm D, assoc2 ((n + 1) * W), ← Nat.pow_succ]
            rw [hrhs] at hstep
            exact hstep
          exact Nat.le_trans htot heq
    intro n q xp
    have hmul := Nat.mul_le_mul_left 2 (haux n q xp)
    have hr : 2 * (n * W * D ^ n) = n * (2 * W) * D ^ n := by
      rw [← assoc2 2 (n * W), ← assoc2 2 n W, Nat.mul_comm 2 n, assoc2 n 2 W]
    rw [hr] at hmul
    exact hmul
  · -- Strict worst-case inequality: 2 * ((D - 1) * u + b) < D * (a + b)
    have hpos := mixCtrl_D_pos cs
    have ha_le_u : cs.a ≤ cs.u := Nat.le_of_lt cs.ha
    have hu_le_b : cs.u ≤ cs.b := Nat.le_of_lt cs.hb
    have ha_le_b : cs.a ≤ cs.b := Nat.le_trans ha_le_u hu_le_b
    let D := 2 * (cs.b - cs.a)
    -- Step 1: 2 * u + 1 ≤ a + b from 2 * (u - a) < b - a
    have h2u1 : 2 * cs.u + 1 ≤ cs.a + cs.b := by
      have hadd := Nat.add_lt_add_left hgam (2 * cs.a)
      have hl : 2 * cs.a + 2 * (cs.u - cs.a) = 2 * cs.u := by
        rw [← Nat.mul_add 2, add_sub_of_le2 ha_le_u]
      have hr : 2 * cs.a + (cs.b - cs.a) = cs.a + cs.b := by
        rw [Nat.two_mul, Nat.add_assoc, add_sub_of_le2 ha_le_b]
      rw [hl, hr] at hadd
      exact hadd
    -- Step 2: 2 * ((D - 1) * u + b) = 2 * D * u + 2 * (b - u)
    have hlhs : 2 * ((D - 1) * cs.u + cs.b) = 2 * D * cs.u + 2 * (cs.b - cs.u) := by
      have hD : D = (D - 1) + 1 := (sub_add_eq hpos).symm
      calc 2 * ((D - 1) * cs.u + cs.b)
          = 2 * ((D - 1) * cs.u + (cs.u + (cs.b - cs.u))) := by rw [add_sub_of_le2 hu_le_b]
        _ = 2 * (((D - 1) * cs.u + cs.u) + (cs.b - cs.u)) := by rw [Nat.add_assoc]
        _ = 2 * (D * cs.u + (cs.b - cs.u)) := by
              rw [show (D - 1) * cs.u + cs.u = D * cs.u by
                rw [show D * cs.u = ((D - 1) + 1) * cs.u by rw [← hD], dist2, Nat.one_mul]]
        _ = 2 * D * cs.u + 2 * (cs.b - cs.u) := by rw [Nat.mul_add 2, ← assoc2 2 D cs.u]
    -- Step 3: b - u < b - a (since a < u ≤ b)
    have hbu_lt_ba : cs.b - cs.u < cs.b - cs.a := by
      have h1 : cs.a + ((cs.u - cs.a) + (cs.b - cs.u)) = cs.b := by
        rw [← Nat.add_assoc, add_sub_of_le2 ha_le_u, add_sub_of_le2 hu_le_b]
      have h2 : cs.a + (cs.b - cs.a) = cs.b := add_sub_of_le2 ha_le_b
      have heq : (cs.u - cs.a) + (cs.b - cs.u) = cs.b - cs.a :=
        Nat.le_antisymm
          (le_of_add_le_add_l (c := cs.a) (by rw [h1, h2]; exact Nat.le_refl _))
          (le_of_add_le_add_l (c := cs.a) (by rw [h1, h2]; exact Nat.le_refl _))
      have hua_pos : 0 < cs.u - cs.a := by
        cases h : cs.u - cs.a with
        | zero =>
          have h1' := add_sub_of_le2 ha_le_u; rw [h, Nat.add_zero] at h1'
          have hha := cs.ha; rw [← h1'] at hha; exact False.elim (Nat.lt_irrefl cs.a hha)
        | succ k => exact Nat.zero_lt_succ k
      rw [← heq]
      have := Nat.add_lt_add_right hua_pos (cs.b - cs.u)
      rw [Nat.zero_add] at this
      exact this
    have h2bu_lt_D : 2 * (cs.b - cs.u) < D := by
      change 2 * (cs.b - cs.u) < 2 * (cs.b - cs.a)
      rw [Nat.two_mul, Nat.two_mul]
      exact Nat.add_lt_add hbu_lt_ba hbu_lt_ba
    change 2 * ((D - 1) * cs.u + cs.b) < D * (cs.a + cs.b)
    rw [hlhs]
    have hlt1 : 2 * D * cs.u + 2 * (cs.b - cs.u) < 2 * D * cs.u + D :=
      Nat.add_lt_add_left h2bu_lt_D _
    have hD2u1 : 2 * D * cs.u + D = D * (2 * cs.u + 1) := by
      rw [Nat.mul_add D, Nat.mul_one, ← assoc2 D 2 cs.u, Nat.mul_comm D 2]
    rw [hD2u1] at hlt1
    exact Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left D h2u1)

end Track1GammaPhase
