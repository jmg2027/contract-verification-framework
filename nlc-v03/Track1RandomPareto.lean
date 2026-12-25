/-!
# Track 1 · 2-Bit Randomized Moore Pareto Resource Separation (0 Axioms)

Closes the open `W = 3` boundary question from `RollingMemory_v2/T1Random.md` by proving a sharp
**Resource Separation Theorem Pair** between two randomized controller classes:

- **Tier 2 (Independent Randomized Updater ⊥ Independent Randomized Output)**:
  Every exact rational Tier 2 controller satisfies `W_obliv ≥ 3` across the 3 periodic sequences
  `0*`, `1*`, `(01)*`, AND `W_obliv ≤ 3` forces either everywhere-zero bias (`z0 = z1 = D`) or an
  exact stationary belief `p* ∈ [0, 1]` invariant under BOTH `x = 0` and `x = 1` with zero bias —
  forcing nominal expected cost `E ≥ 3` from at least one pure initial state at every horizon `n`!
  (Driven by the pure-`Nat` opposite-sign identity `q1Num + u00 * d1 = q0Num + u01 * d0`.)

- **Tier 3 (Joint Table Distribution over Pure Moore Tables — Exact `T1Controller.lean` Space)**:
  Sharing the per-step random draw between the update table and the readout table (still purely
  Moore: readout takes ONLY `q' = upd(q, x)`) **shatters the `W = 3` barrier**:
  1. **Single 6-sided die** (`D = 6`, 4 pure Moore tables with weights `2, 2, 1, 1`):
     achieves **`E ≤ 67/27 ≈ 2.4815`** AND **`W_obliv ≤ W_adapt ≤ 59/21 ≈ 2.8095 < 3`**
     — breaking `W < 3` even against an **adaptive** adversary that reads internal memory `q`!
  2. **5-table near-`2√3 - 1` equalizer** (`D = 30`, weights `11, 7, 5, 4, 3`):
     achieves **`E ≤ 1477/600 ≈ 2.4617`** AND, via an exact 2-piece convex linear belief
     potential over all `p ∈ [0, 1]`, **`W_obliv ≤ 557/225 ≈ 2.4756 << 3`** for EVERY oblivious
     input sequence `xs : List Bool` of EVERY length `n`!

All 6 public theorems depend on **0 axioms** on both Lean 4.16.0 and Lean 4.33.1.
-/

set_option autoImplicit false

namespace Track1RandomPareto

/-! ## Constructive Zero-Axiom `Nat` Algebra Helpers -/

private theorem dist2 (a b t : Nat) : (a + b) * t = a * t + b * t := by
  rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t a, Nat.mul_comm t b]

private theorem assoc2 (a b t : Nat) : a * b * t = a * (b * t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem le_of_add_le_add_r {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | succ c ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem le_of_add_le_add_l {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact le_of_add_le_add_r h

private theorem eq_of_add_eq_add_r {a b c : Nat} (h : a + c = b + c) : a = b :=
  Nat.le_antisymm
    (le_of_add_le_add_r (by rw [h]; exact Nat.le_refl _))
    (le_of_add_le_add_r (by rw [h]; exact Nat.le_refl _))

private theorem le_of_mul_le_mul_l {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt =>
      have hm : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hlt
      rw [Nat.mul_succ] at hm
      have h1 : k * b + k ≤ k * b + 0 := by rw [Nat.add_zero]; exact Nat.le_trans hm h
      have h2 : k ≤ 0 := le_of_add_le_add_l h1
      exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hk h2))

private theorem le_of_mul_le_mul_r {k a b : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k] at h
  exact le_of_mul_le_mul_l hk h

private theorem mul_pos2 {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' =>
    rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le hb (Nat.le_add_left b (a' * b))

private theorem sub_add_eq {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero b h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem add_sub_of_le2 {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [Nat.add_comm]; exact sub_add_eq h

private theorem sub_pos_of_lt2 {a b : Nat} (h : a < b) : 0 < b - a := by
  cases hsub : b - a with
  | zero =>
    have heq := sub_add_eq (Nat.le_of_lt h)
    rw [hsub, Nat.zero_add] at heq
    rw [heq] at h
    exact False.elim (Nat.lt_irrefl b h)
  | succ k => exact Nat.zero_lt_succ k

private theorem eq_zero_of_add_eq_zero_l {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a' => rw [Nat.succ_add] at h; cases h

private theorem eq_zero_of_add_eq_zero_r {a b : Nat} (h : a + b = 0) : b = 0 := by
  rw [Nat.add_comm] at h
  exact eq_zero_of_add_eq_zero_l h

private theorem eq_zero_of_mul_eq_zero_r {a b : Nat} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  cases b with
  | zero => rfl
  | succ b' =>
    have hp : 0 < a * (b' + 1) := mul_pos2 ha (Nat.zero_lt_succ b')
    rw [h] at hp
    exact False.elim (Nat.not_lt_zero 0 hp)

private theorem eq_zero_of_mul_eq_zero_l {a b : Nat} (hb : 0 < b) (h : a * b = 0) : a = 0 := by
  rw [Nat.mul_comm] at h
  exact eq_zero_of_mul_eq_zero_r hb h

private theorem sub_eq_zero_eq {a b : Nat} (hle : b ≤ a) (hz : a - b = 0) : b = a := by
  have h := sub_add_eq hle
  rw [hz, Nat.zero_add] at h
  exact h

private theorem max_eq_l {a b : Nat} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  split
  · rename_i hab; exact Nat.le_antisymm h hab
  · rfl

private theorem max_le_of {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h]; exact hb
  | inr h => rw [max_eq_l h]; exact ha

private theorem le_max_l (a b : Nat) : a ≤ max a b := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h]; exact h
  | inr h => rw [max_eq_l h]; exact Nat.le_refl _

private theorem le_max_r (a b : Nat) : b ≤ max a b := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h]; exact Nat.le_refl _
  | inr h => rw [max_eq_l h]; exact h

private theorem mul_max_l (k a b : Nat) : k * max a b = max (k * a) (k * b) := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left k h)]
  | inr h => rw [max_eq_l h, max_eq_l (Nat.mul_le_mul_left k h)]

private theorem add_max_l (c a b : Nat) : c + max a b = max (c + a) (c + b) := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.add_le_add_left h c)]
  | inr h => rw [max_eq_l h, max_eq_l (Nat.add_le_add_left h c)]

private theorem add_le_of_lt_lt {a b c d : Nat} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have hle : (a + 1) + c ≤ b + d := Nat.add_le_add h1 (Nat.le_of_lt h2)
  rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc] at hle
  exact hle

/-- If `bar * A + num * B ≥ (num + bar) * T` with `0 < num + bar`, then `T ≤ A ∨ T ≤ B`. -/
private theorem exists_pure_ge_of_convex {num bar A B T : Nat}
    (hpos : 0 < num + bar) (h : (num + bar) * T ≤ bar * A + num * B) :
    T ≤ A ∨ T ≤ B := by
  cases Nat.le_total T A with
  | inl hA => exact Or.inl hA
  | inr hA =>
    cases Nat.le_total T B with
    | inl hB => exact Or.inr hB
    | inr hB =>
      -- Both A ≤ T and B ≤ T; check strictness
      cases Nat.eq_or_lt_of_le hA with
      | inl heq => rw [heq]; exact Or.inl (Nat.le_refl _)
      | inr hAlt =>
        cases Nat.eq_or_lt_of_le hB with
        | inl heq => rw [heq]; exact Or.inr (Nat.le_refl _)
        | inr hBlt =>
          -- Both A < T and B < T -> bar * A + num * B < (num + bar) * T!
          have h1 : bar * A + bar ≤ bar * T := by
            have := Nat.mul_le_mul_left bar hAlt
            rw [Nat.mul_succ] at this; exact this
          have h2 : num * B + num ≤ num * T := by
            have := Nat.mul_le_mul_left num hBlt
            rw [Nat.mul_succ] at this; exact this
          have hsum : (bar * A + num * B) + (num + bar) ≤ (num + bar) * T := by
            rw [Nat.add_comm num bar, dist2 bar num T]
            calc (bar * A + num * B) + (bar + num)
                = (bar * A + bar) + (num * B + num) := by rw [Nat.add_add_add_comm]
              _ ≤ bar * T + num * T := Nat.add_le_add h1 h2
          have hbad : (num + bar) * T + (num + bar) ≤ (num + bar) * T + 0 := by
            rw [Nat.add_zero]
            exact Nat.le_trans (Nat.add_le_add_right h (num + bar)) hsum
          have hle0 : num + bar ≤ 0 := le_of_add_le_add_l hbad
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hle0))

/-! ## Part 1: Tier 2 (Independent Randomized Updater ⊥ Independent Output) `W = 3` Barrier -/

/-- Exact rational Tier 2 independent randomized 2-bit Moore controller with denominator `D > 0`:
    - `u q x / D` = `P(q' = 1 | q, x)` with `u q x ≤ D`
    - `z j / D` = `1 + bias(j) ∈ [0, 2]` with `z j ≤ 2 * D`, where:
      - `z j = D` means zero bias (expected cost `3` on both `xp = false` and `xp = true`),
      - `z j = 2 * D` means pure `Zero` (cost `1` on `xp = false`, `5` on `xp = true`),
      - `z j = 0` means pure `One` (cost `5` on `xp = false`, `1` on `xp = true`). -/
structure Tier2Ctrl where
  D    : Nat
  hD   : 0 < D
  u00  : Nat
  u01  : Nat
  u10  : Nat
  u11  : Nat
  z0   : Nat
  z1   : Nat
  hu00 : u00 ≤ D
  hu01 : u01 ≤ D
  hu10 : u10 ≤ D
  hu11 : u11 ≤ D
  hz0  : z0 ≤ 2 * D
  hz1  : z1 ≤ 2 * D

namespace Tier2Ctrl

def u (c : Tier2Ctrl) (q x : Bool) : Nat :=
  match q, x with
  | false, false => c.u00
  | false, true  => c.u01
  | true,  false => c.u10
  | true,  true  => c.u11

def uBar (c : Tier2Ctrl) (q x : Bool) : Nat :=
  c.D - c.u q x

/-- Post-update belief numerator (`P(q' = 1) * D * (num + bar)`). -/
def nextNum (c : Tier2Ctrl) (x : Bool) (num bar : Nat) : Nat :=
  c.u false x * bar + c.u true x * num

/-- Post-update belief complement numerator (`P(q' = 0) * D * (num + bar)`). -/
def nextBar (c : Tier2Ctrl) (x : Bool) (num bar : Nat) : Nat :=
  c.uBar false x * bar + c.uBar true x * num

theorem u_add_uBar (c : Tier2Ctrl) (q x : Bool) : c.u q x + c.uBar q x = c.D := by
  cases q <;> cases x
  · exact add_sub_of_le2 c.hu00
  · exact add_sub_of_le2 c.hu01
  · exact add_sub_of_le2 c.hu10
  · exact add_sub_of_le2 c.hu11

theorem next_sum (c : Tier2Ctrl) (x : Bool) (num bar : Nat) :
    c.nextNum x num bar + c.nextBar x num bar = c.D * (num + bar) := by
  rw [nextNum, nextBar, Nat.add_add_add_comm, ← dist2, ← dist2,
    u_add_uBar, u_add_uBar, Nat.add_comm (c.D * bar), ← Nat.mul_add]

/-- Shifted expected bias `zAvg = (1 + bias) * D * (pNum + pBar)`. -/
def zAvg (c : Tier2Ctrl) (pNum pBar : Nat) : Nat :=
  c.z0 * pBar + c.z1 * pNum

theorem zAvg_le_two_D (c : Tier2Ctrl) (pNum pBar : Nat) :
    c.zAvg pNum pBar ≤ 2 * c.D * (pNum + pBar) := by
  rw [zAvg, Nat.mul_add, Nat.add_comm (2 * c.D * pNum)]
  exact Nat.add_le_add (Nat.mul_le_mul_right pBar c.hz0) (Nat.mul_le_mul_right pNum c.hz1)

/-- Exact single-step expected cost scaled by `D * (pNum + pBar)` (pure `Nat`, no underflow). -/
def stepCostAtPost (c : Tier2Ctrl) (xp : Bool) (pNum pBar : Nat) : Nat :=
  match xp with
  | false => 5 * c.D * (pNum + pBar) - 2 * c.zAvg pNum pBar
  | true  => c.D * (pNum + pBar) + 2 * c.zAvg pNum pBar

/-- Exact `n`-step Tier 2 nominal cumulative expected cost from pure initial state `(q, xp)`
    under i.i.d. fair `x_t ∈ {false, true}`, scaled by `(2 * D)^n * D`. -/
def nomCost (c : Tier2Ctrl) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let stepF := c.stepCostAtPost xp (c.u q false) (c.uBar q false)
    let stepT := c.stepCostAtPost xp (c.u q true)  (c.uBar q true)
    let futF  := c.uBar q false * c.nomCost n false false + c.u q false * c.nomCost n true false
    let futT  := c.uBar q true  * c.nomCost n false true  + c.u q true  * c.nomCost n true true
    (stepF + stepT) * (2 * c.D) ^ n + (futF + futT)

/-- Fixed-point predicates for `0*`, `1*`, and 2-cycle `(01)*` in cleared-denominator `Nat`. -/
def FixedBy0 (c : Tier2Ctrl) (num bar : Nat) : Prop :=
  0 < num + bar ∧ c.nextNum false num bar = c.D * num

def FixedBy1 (c : Tier2Ctrl) (num bar : Nat) : Prop :=
  0 < num + bar ∧ c.nextNum true num bar = c.D * num

def TwoCycle01 (c : Tier2Ctrl) (q0n q0b q1n q1b : Nat) : Prop :=
  0 < q0n + q0b ∧ q0n + q0b = q1n + q1b ∧
  c.nextNum false q1n q1b = c.D * q0n ∧
  c.nextNum true  q0n q0b = c.D * q1n

/-- Stationary cycle cost `≤ 3` on the 3 periodic sequences `0*`, `1*`, `(01)*`. -/
structure CyclesLe3 (c : Tier2Ctrl) : Prop where
  cyc0  : ∀ num bar, c.FixedBy0 num bar → c.D * (num + bar) ≤ c.zAvg num bar
  cyc1  : ∀ num bar, c.FixedBy1 num bar → c.zAvg num bar ≤ c.D * (num + bar)
  cyc01 : ∀ q0n q0b q1n q1b, c.TwoCycle01 q0n q0b q1n q1b → c.zAvg q0n q0b ≤ c.zAvg q1n q1b

/-- Strict stationary cycle cost `< 3` on `0*`, `1*`, `(01)*` (necessary for `W_obliv < 3`). -/
structure CyclesLt3 (c : Tier2Ctrl) : Prop where
  cyc0  : ∀ num bar, c.FixedBy0 num bar → c.D * (num + bar) < c.zAvg num bar
  cyc1  : ∀ num bar, c.FixedBy1 num bar → c.zAvg num bar < c.D * (num + bar)
  cyc01 : ∀ q0n q0b q1n q1b, c.TwoCycle01 q0n q0b q1n q1b → c.zAvg q0n q0b < c.zAvg q1n q1b

def d0 (c : Tier2Ctrl) : Nat := (c.D - c.u10) + c.u00
def d1 (c : Tier2Ctrl) : Nat := (c.D - c.u11) + c.u01

def q0Num (c : Tier2Ctrl) : Nat := c.u00 * (c.D - c.u01) + c.u10 * c.u01
def q0Bar (c : Tier2Ctrl) : Nat := (c.D - c.u00) * (c.D - c.u11) + (c.D - c.u10) * c.u11
def q1Num (c : Tier2Ctrl) : Nat := c.u01 * (c.D - c.u00) + c.u11 * c.u00
def q1Bar (c : Tier2Ctrl) : Nat := (c.D - c.u01) * (c.D - c.u10) + (c.D - c.u11) * c.u10

private theorem fixed0_canon (c : Tier2Ctrl) (hd : 0 < c.d0) :
    c.FixedBy0 c.u00 (c.D - c.u10) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm]; exact hd
  · rw [nextNum, u, u, Nat.mul_comm c.u10 c.u00, ← Nat.mul_add,
      sub_add_eq c.hu10, Nat.mul_comm]

private theorem fixed1_canon (c : Tier2Ctrl) (hd : 0 < c.d1) :
    c.FixedBy1 c.u01 (c.D - c.u11) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm]; exact hd
  · rw [nextNum, u, u, Nat.mul_comm c.u11 c.u01, ← Nat.mul_add,
      sub_add_eq c.hu11, Nat.mul_comm]

private theorem prod_comp_id {D x y : Nat} (hx : x ≤ D) (hy : y ≤ D) :
    (D - x) * (D - y) + x * D + D * y = D * D + x * y := by
  have h1 : (D - x) * (D - y) + (D - x) * y = (D - x) * D := by
    rw [← Nat.mul_add, sub_add_eq hy]
  have h2 : (D - x) * y + x * y = D * y := by
    rw [← dist2, sub_add_eq hx]
  have h3 : (D - x) * D + x * D = D * D := by
    rw [← dist2, sub_add_eq hx]
  apply eq_of_add_eq_add_r (c := (D - x) * y)
  calc ((D - x) * (D - y) + x * D + D * y) + (D - x) * y
      = ((D - x) * (D - y) + (D - x) * y) + (x * D + D * y) := by
          rw [Nat.add_assoc ((D - x) * (D - y)), Nat.add_assoc ((D - x) * (D - y)),
            Nat.add_comm (x * D + D * y), ← Nat.add_assoc]
    _ = ((D - x) * D + x * D) + D * y := by rw [h1, ← Nat.add_assoc]
    _ = D * D + ((D - x) * y + x * y) := by rw [h3, ← h2]
    _ = (D * D + x * y) + (D - x) * y := by
          rw [Nat.add_comm ((D - x) * y), ← Nat.add_assoc]

private theorem q0_sum_aux (c : Tier2Ctrl) :
    c.q0Num + c.q0Bar + (c.u00 * c.u01 + c.u10 * c.u11) =
    c.D * c.D + c.u10 * c.u01 + c.u00 * c.u11 := by
  rw [q0Num, q0Bar]
  have ha : c.u00 * (c.D - c.u01) + c.u00 * c.u01 = c.u00 * c.D := by
    rw [← Nat.mul_add, sub_add_eq c.hu01]
  have hb : (c.D - c.u10) * c.u11 + c.u10 * c.u11 = c.D * c.u11 := by
    rw [← dist2, sub_add_eq c.hu10]
  have hc := prod_comp_id c.hu00 c.hu11
  calc (c.u00 * (c.D - c.u01) + c.u10 * c.u01) +
       ((c.D - c.u00) * (c.D - c.u11) + (c.D - c.u10) * c.u11) +
       (c.u00 * c.u01 + c.u10 * c.u11)
      = ((c.u00 * (c.D - c.u01) + c.u10 * c.u01) + c.u00 * c.u01) +
        (((c.D - c.u00) * (c.D - c.u11) + (c.D - c.u10) * c.u11) + c.u10 * c.u11) := by
          rw [Nat.add_add_add_comm]
    _ = ((c.u00 * (c.D - c.u01) + c.u00 * c.u01) + c.u10 * c.u01) +
        ((c.D - c.u00) * (c.D - c.u11) + ((c.D - c.u10) * c.u11 + c.u10 * c.u11)) := by
          rw [Nat.add_assoc (c.u00 * (c.D - c.u01)), Nat.add_comm (c.u10 * c.u01) (c.u00 * c.u01),
            ← Nat.add_assoc (c.u00 * (c.D - c.u01)), Nat.add_assoc ((c.D - c.u00) * (c.D - c.u11))]
    _ = (c.u00 * c.D + c.u10 * c.u01) + ((c.D - c.u00) * (c.D - c.u11) + c.D * c.u11) := by
          rw [ha, hb]
    _ = ((c.D - c.u00) * (c.D - c.u11) + c.u00 * c.D + c.D * c.u11) + c.u10 * c.u01 := by
          rw [Nat.add_comm (c.u00 * c.D) (c.u10 * c.u01), Nat.add_assoc (c.u10 * c.u01),
            Nat.add_comm (c.u10 * c.u01),
            Nat.add_comm (c.u00 * c.D) ((c.D - c.u00) * (c.D - c.u11) + c.D * c.u11),
            Nat.add_assoc ((c.D - c.u00) * (c.D - c.u11)), Nat.add_comm (c.D * c.u11),
            ← Nat.add_assoc ((c.D - c.u00) * (c.D - c.u11))]
    _ = (c.D * c.D + c.u00 * c.u11) + c.u10 * c.u01 := by rw [hc]
    _ = c.D * c.D + c.u10 * c.u01 + c.u00 * c.u11 := by
          rw [Nat.add_assoc (c.D * c.D), Nat.add_comm (c.u00 * c.u11), ← Nat.add_assoc]

private theorem q1_sum_aux (c : Tier2Ctrl) :
    c.q1Num + c.q1Bar + (c.u00 * c.u01 + c.u10 * c.u11) =
    c.D * c.D + c.u10 * c.u01 + c.u00 * c.u11 := by
  rw [q1Num, q1Bar]
  have ha : c.u01 * (c.D - c.u00) + c.u00 * c.u01 = c.u01 * c.D := by
    rw [Nat.mul_comm c.u00 c.u01, ← Nat.mul_add, sub_add_eq c.hu00]
  have hb : (c.D - c.u11) * c.u10 + c.u10 * c.u11 = c.D * c.u10 := by
    rw [Nat.mul_comm c.u10 c.u11, ← dist2, sub_add_eq c.hu11]
  have hc := prod_comp_id c.hu01 c.hu10
  calc (c.u01 * (c.D - c.u00) + c.u11 * c.u00) +
       ((c.D - c.u01) * (c.D - c.u10) + (c.D - c.u11) * c.u10) +
       (c.u00 * c.u01 + c.u10 * c.u11)
      = ((c.u01 * (c.D - c.u00) + c.u11 * c.u00) + c.u00 * c.u01) +
        (((c.D - c.u01) * (c.D - c.u10) + (c.D - c.u11) * c.u10) + c.u10 * c.u11) := by
          rw [Nat.add_add_add_comm]
    _ = ((c.u01 * (c.D - c.u00) + c.u00 * c.u01) + c.u11 * c.u00) +
        ((c.D - c.u01) * (c.D - c.u10) + ((c.D - c.u11) * c.u10 + c.u10 * c.u11)) := by
          rw [Nat.add_assoc (c.u01 * (c.D - c.u00)), Nat.add_comm (c.u11 * c.u00) (c.u00 * c.u01),
            ← Nat.add_assoc (c.u01 * (c.D - c.u00)), Nat.add_assoc ((c.D - c.u01) * (c.D - c.u10))]
    _ = (c.u01 * c.D + c.u11 * c.u00) + ((c.D - c.u01) * (c.D - c.u10) + c.D * c.u10) := by
          rw [ha, hb]
    _ = ((c.D - c.u01) * (c.D - c.u10) + c.u01 * c.D + c.D * c.u10) + c.u00 * c.u11 := by
          rw [Nat.mul_comm c.u11 c.u00, Nat.add_comm (c.u01 * c.D) (c.u00 * c.u11),
            Nat.add_assoc (c.u00 * c.u11), Nat.add_comm (c.u00 * c.u11),
            Nat.add_comm (c.u01 * c.D) ((c.D - c.u01) * (c.D - c.u10) + c.D * c.u10),
            Nat.add_assoc ((c.D - c.u01) * (c.D - c.u10)), Nat.add_comm (c.D * c.u10),
            ← Nat.add_assoc ((c.D - c.u01) * (c.D - c.u10))]
    _ = (c.D * c.D + c.u01 * c.u10) + c.u00 * c.u11 := by rw [hc]
    _ = c.D * c.D + c.u10 * c.u01 + c.u00 * c.u11 := by rw [Nat.mul_comm c.u01 c.u10]

theorem q0_q1_same_den (c : Tier2Ctrl) :
    c.q0Num + c.q0Bar = c.q1Num + c.q1Bar := by
  apply eq_of_add_eq_add_r (c := c.u00 * c.u01 + c.u10 * c.u11)
  rw [q0_sum_aux, q1_sum_aux]

theorem two_cycle_step0 (c : Tier2Ctrl) :
    c.nextNum false c.q1Num c.q1Bar = c.D * c.q0Num := by
  rw [nextNum, u, u, q1Bar, q1Num, q0Num]
  have h1 : c.u00 * ((c.D - c.u11) * c.u10) + c.u10 * (c.u11 * c.u00) = c.u00 * (c.D * c.u10) := by
    have hr : c.u10 * (c.u11 * c.u00) = c.u00 * (c.u11 * c.u10) := by
      rw [Nat.mul_comm c.u11 c.u00, ← assoc2 c.u10 c.u00 c.u11, Nat.mul_comm c.u10 c.u00,
        assoc2 c.u00 c.u10 c.u11, Nat.mul_comm c.u10 c.u11]
    rw [hr, ← Nat.mul_add, ← dist2, sub_add_eq c.hu11]
  have h2 : c.u00 * (c.D * c.u10) + c.u10 * (c.u01 * (c.D - c.u00)) =
            c.u00 * ((c.D - c.u01) * c.u10) + c.D * (c.u10 * c.u01) := by
    have hl : c.u00 * (c.D * c.u10) = c.u00 * ((c.D - c.u01) * c.u10) + c.u00 * (c.u01 * c.u10) := by
      rw [← Nat.mul_add, ← dist2, sub_add_eq c.hu01]
    have hm : c.u00 * (c.u01 * c.u10) + c.u10 * (c.u01 * (c.D - c.u00)) = c.D * (c.u10 * c.u01) := by
      have ha : c.u00 * (c.u01 * c.u10) = c.u00 * (c.u10 * c.u01) := by rw [Nat.mul_comm c.u01 c.u10]
      have hb : c.u10 * (c.u01 * (c.D - c.u00)) = (c.D - c.u00) * (c.u10 * c.u01) := by
        rw [← assoc2, Nat.mul_comm (c.u10 * c.u01)]
      rw [ha, hb, ← dist2, Nat.add_comm c.u00, sub_add_eq c.hu00]
    rw [hl, Nat.add_assoc, hm]
  have h3 : c.u00 * ((c.D - c.u01) * (c.D - c.u10)) + c.u00 * ((c.D - c.u01) * c.u10) =
            c.D * (c.u00 * (c.D - c.u01)) := by
    rw [← Nat.mul_add, ← Nat.mul_add, sub_add_eq c.hu10, ← assoc2, Nat.mul_comm (c.u00 * (c.D - c.u01))]
  calc c.u00 * ((c.D - c.u01) * (c.D - c.u10) + (c.D - c.u11) * c.u10) +
       c.u10 * (c.u01 * (c.D - c.u00) + c.u11 * c.u00)
      = (c.u00 * ((c.D - c.u01) * (c.D - c.u10)) + c.u00 * ((c.D - c.u11) * c.u10)) +
        (c.u10 * (c.u01 * (c.D - c.u00)) + c.u10 * (c.u11 * c.u00)) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ = c.u00 * ((c.D - c.u01) * (c.D - c.u10)) +
        ((c.u00 * ((c.D - c.u11) * c.u10) + c.u10 * (c.u11 * c.u00)) + c.u10 * (c.u01 * (c.D - c.u00))) := by
          rw [Nat.add_assoc (c.u00 * ((c.D - c.u01) * (c.D - c.u10))),
            Nat.add_comm (c.u10 * (c.u01 * (c.D - c.u00))),
            ← Nat.add_assoc (c.u00 * ((c.D - c.u11) * c.u10))]
    _ = c.u00 * ((c.D - c.u01) * (c.D - c.u10)) +
        (c.u00 * (c.D * c.u10) + c.u10 * (c.u01 * (c.D - c.u00))) := by rw [h1]
    _ = (c.u00 * ((c.D - c.u01) * (c.D - c.u10)) + c.u00 * ((c.D - c.u01) * c.u10)) +
        c.D * (c.u10 * c.u01) := by rw [h2, ← Nat.add_assoc]
    _ = c.D * (c.u00 * (c.D - c.u01) + c.u10 * c.u01) := by rw [h3, ← Nat.mul_add]

theorem two_cycle_step1 (c : Tier2Ctrl) :
    c.nextNum true c.q0Num c.q0Bar = c.D * c.q1Num := by
  rw [nextNum, u, u, q0Bar, q0Num, q1Num]
  have h1 : c.u01 * ((c.D - c.u10) * c.u11) + c.u11 * (c.u10 * c.u01) = c.u01 * (c.D * c.u11) := by
    have hr : c.u11 * (c.u10 * c.u01) = c.u01 * (c.u10 * c.u11) := by
      rw [Nat.mul_comm c.u10 c.u01, ← assoc2 c.u11 c.u01 c.u10, Nat.mul_comm c.u11 c.u01,
        assoc2 c.u01 c.u11 c.u10, Nat.mul_comm c.u11 c.u10]
    rw [hr, ← Nat.mul_add, ← dist2, sub_add_eq c.hu10]
  have h2 : c.u01 * (c.D * c.u11) + c.u11 * (c.u00 * (c.D - c.u01)) =
            c.u01 * ((c.D - c.u00) * c.u11) + c.D * (c.u11 * c.u00) := by
    have hl : c.u01 * (c.D * c.u11) = c.u01 * ((c.D - c.u00) * c.u11) + c.u01 * (c.u00 * c.u11) := by
      rw [← Nat.mul_add, ← dist2, sub_add_eq c.hu00]
    have hm : c.u01 * (c.u00 * c.u11) + c.u11 * (c.u00 * (c.D - c.u01)) = c.D * (c.u11 * c.u00) := by
      have ha : c.u01 * (c.u00 * c.u11) = c.u01 * (c.u11 * c.u00) := by rw [Nat.mul_comm c.u00 c.u11]
      have hb : c.u11 * (c.u00 * (c.D - c.u01)) = (c.D - c.u01) * (c.u11 * c.u00) := by
        rw [← assoc2, Nat.mul_comm (c.u11 * c.u00)]
      rw [ha, hb, ← dist2, Nat.add_comm c.u01, sub_add_eq c.hu01]
    rw [hl, Nat.add_assoc, hm]
  have h3 : c.u01 * ((c.D - c.u00) * (c.D - c.u11)) + c.u01 * ((c.D - c.u00) * c.u11) =
            c.D * (c.u01 * (c.D - c.u00)) := by
    rw [← Nat.mul_add, ← Nat.mul_add, sub_add_eq c.hu11, ← assoc2, Nat.mul_comm (c.u01 * (c.D - c.u00))]
  calc c.u01 * ((c.D - c.u00) * (c.D - c.u11) + (c.D - c.u10) * c.u11) +
       c.u11 * (c.u00 * (c.D - c.u01) + c.u10 * c.u01)
      = (c.u01 * ((c.D - c.u00) * (c.D - c.u11)) + c.u01 * ((c.D - c.u10) * c.u11)) +
        (c.u11 * (c.u00 * (c.D - c.u01)) + c.u11 * (c.u10 * c.u01)) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ = c.u01 * ((c.D - c.u00) * (c.D - c.u11)) +
        ((c.u01 * ((c.D - c.u10) * c.u11) + c.u11 * (c.u10 * c.u01)) + c.u11 * (c.u00 * (c.D - c.u01))) := by
          rw [Nat.add_assoc (c.u01 * ((c.D - c.u00) * (c.D - c.u11))),
            Nat.add_comm (c.u11 * (c.u00 * (c.D - c.u01))),
            ← Nat.add_assoc (c.u01 * ((c.D - c.u10) * c.u11))]
    _ = c.u01 * ((c.D - c.u00) * (c.D - c.u11)) +
        (c.u01 * (c.D * c.u11) + c.u11 * (c.u00 * (c.D - c.u01))) := by rw [h1]
    _ = (c.u01 * ((c.D - c.u00) * (c.D - c.u11)) + c.u01 * ((c.D - c.u00) * c.u11)) +
        c.D * (c.u11 * c.u00) := by rw [h2, ← Nat.add_assoc]
    _ = c.D * (c.u01 * (c.D - c.u00) + c.u11 * c.u00) := by rw [h3, ← Nat.mul_add]

/-- **Core Opposite-Sign Identity** (pure `Nat`):
    `q1Num + u00 * d1 = q0Num + u01 * d0 = (u00 + u01) * D`. -/
theorem opposite_sign_identity (c : Tier2Ctrl) :
    c.q1Num + c.u00 * c.d1 = c.q0Num + c.u01 * c.d0 := by
  have hL : c.q1Num + c.u00 * c.d1 = c.u01 * c.D + c.u00 * c.D := by
    rw [q1Num, d1, Nat.mul_add, Nat.mul_comm c.u11 c.u00]
    have ha : c.u01 * (c.D - c.u00) + c.u00 * c.u01 = c.u01 * c.D := by
      rw [Nat.mul_comm c.u00 c.u01, ← Nat.mul_add, sub_add_eq c.hu00]
    have hb : c.u00 * c.u11 + c.u00 * (c.D - c.u11) = c.u00 * c.D := by
      rw [← Nat.mul_add, Nat.add_comm c.u11, sub_add_eq c.hu11]
    calc (c.u01 * (c.D - c.u00) + c.u00 * c.u11) + (c.u00 * (c.D - c.u11) + c.u00 * c.u01)
        = (c.u01 * (c.D - c.u00) + c.u00 * c.u01) + (c.u00 * c.u11 + c.u00 * (c.D - c.u11)) := by
            rw [Nat.add_comm (c.u00 * (c.D - c.u11)) (c.u00 * c.u01), Nat.add_add_add_comm]
      _ = c.u01 * c.D + c.u00 * c.D := by rw [ha, hb]
  have hR : c.q0Num + c.u01 * c.d0 = c.u00 * c.D + c.u01 * c.D := by
    rw [q0Num, d0, Nat.mul_add, Nat.mul_comm c.u10 c.u01]
    have ha : c.u00 * (c.D - c.u01) + c.u01 * c.u00 = c.u00 * c.D := by
      rw [Nat.mul_comm c.u01 c.u00, ← Nat.mul_add, sub_add_eq c.hu01]
    have hb : c.u01 * c.u10 + c.u01 * (c.D - c.u10) = c.u01 * c.D := by
      rw [← Nat.mul_add, Nat.add_comm c.u10, sub_add_eq c.hu10]
    calc (c.u00 * (c.D - c.u01) + c.u01 * c.u10) + (c.u01 * (c.D - c.u10) + c.u01 * c.u00)
        = (c.u00 * (c.D - c.u01) + c.u01 * c.u00) + (c.u01 * c.u10 + c.u01 * (c.D - c.u10)) := by
            rw [Nat.add_comm (c.u01 * (c.D - c.u10)) (c.u01 * c.u00), Nat.add_add_add_comm]
      _ = c.u00 * c.D + c.u01 * c.D := by rw [ha, hb]
  rw [hL, hR, Nat.add_comm]

private theorem pure_flip_of_d01_zero (c : Tier2Ctrl) (hd0 : 0 < c.d0)
    (hz : c.q0Num + c.q0Bar = 0) :
    c.u00 = c.D ∧ c.u10 = 0 ∧ c.u01 = c.D ∧ c.u11 = 0 := by
  have hqn : c.q0Num = 0 := eq_zero_of_add_eq_zero_l hz
  have hqb : c.q0Bar = 0 := eq_zero_of_add_eq_zero_r hz
  rw [q0Num] at hqn
  rw [q0Bar] at hqb
  have h1 : c.u00 * (c.D - c.u01) = 0 := eq_zero_of_add_eq_zero_l hqn
  have h2 : c.u10 * c.u01 = 0 := eq_zero_of_add_eq_zero_r hqn
  have h3 : (c.D - c.u00) * (c.D - c.u11) = 0 := eq_zero_of_add_eq_zero_l hqb
  have h4 : (c.D - c.u10) * c.u11 = 0 := eq_zero_of_add_eq_zero_r hqb
  have hu00_pos : 0 < c.u00 := by
    cases h0 : c.u00 with
    | zero =>
      rw [h0, Nat.sub_zero] at h3
      have hu11 : c.u11 = c.D := sub_eq_zero_eq c.hu11 (eq_zero_of_mul_eq_zero_r c.hD h3)
      rw [hu11] at h4
      have hu10 : c.u10 = c.D := sub_eq_zero_eq c.hu10 (eq_zero_of_mul_eq_zero_l c.hD h4)
      have hd0z : c.d0 = 0 := by rw [d0, h0, hu10, Nat.sub_self, Nat.add_zero]
      rw [hd0z] at hd0
      exact False.elim (Nat.not_lt_zero 0 hd0)
    | succ _ => exact Nat.zero_lt_succ _
  have hu01 : c.u01 = c.D := sub_eq_zero_eq c.hu01 (eq_zero_of_mul_eq_zero_r hu00_pos h1)
  rw [hu01] at h2
  have hu10 : c.u10 = 0 := eq_zero_of_mul_eq_zero_l c.hD h2
  rw [hu10, Nat.sub_zero] at h4
  have hu11 : c.u11 = 0 := eq_zero_of_mul_eq_zero_r c.hD h4
  rw [hu11, Nat.sub_zero] at h3
  have hu00 : c.u00 = c.D := sub_eq_zero_eq c.hu00 (eq_zero_of_mul_eq_zero_l c.hD h3)
  exact ⟨hu00, hu10, hu01, hu11⟩

private theorem zAvg_cmp_pos {c : Tier2Ctrl} {p0n p0b p1n p1b : Nat}
    (hden : p0n + p0b = p1n + p1b) (hz : c.z0 < c.z1) (h : c.zAvg p0n p0b ≤ c.zAvg p1n p1b) :
    p0n ≤ p1n := by
  have hd : 0 < c.z1 - c.z0 := sub_pos_of_lt2 hz
  have h0 : c.zAvg p0n p0b = c.z0 * (p0n + p0b) + (c.z1 - c.z0) * p0n := by
    rw [zAvg, Nat.mul_add, Nat.add_comm (c.z0 * p0n), Nat.add_assoc, ← dist2,
      Nat.add_comm c.z0, sub_add_eq (Nat.le_of_lt hz)]
  have h1 : c.zAvg p1n p1b = c.z0 * (p1n + p1b) + (c.z1 - c.z0) * p1n := by
    rw [zAvg, Nat.mul_add, Nat.add_comm (c.z0 * p1n), Nat.add_assoc, ← dist2,
      Nat.add_comm c.z0, sub_add_eq (Nat.le_of_lt hz)]
  rw [h0, h1, hden] at h
  exact le_of_mul_le_mul_l hd (le_of_add_le_add_l h)

private theorem zAvg_cmp_neg {c : Tier2Ctrl} {p0n p0b p1n p1b : Nat}
    (hden : p0n + p0b = p1n + p1b) (hz : c.z1 < c.z0) (h : c.zAvg p0n p0b ≤ c.zAvg p1n p1b) :
    p1n ≤ p0n := by
  have hd : 0 < c.z0 - c.z1 := sub_pos_of_lt2 hz
  have h0 : c.zAvg p0n p0b + (c.z0 - c.z1) * p0n = c.z0 * (p0n + p0b) := by
    rw [zAvg, Nat.add_assoc, ← dist2, Nat.add_comm c.z1, sub_add_eq (Nat.le_of_lt hz),
      Nat.add_comm (c.z0 * p0b), ← Nat.mul_add]
  have h1 : c.zAvg p1n p1b + (c.z0 - c.z1) * p1n = c.z0 * (p1n + p1b) := by
    rw [zAvg, Nat.add_assoc, ← dist2, Nat.add_comm c.z1, sub_add_eq (Nat.le_of_lt hz),
      Nat.add_comm (c.z0 * p1b), ← Nat.mul_add]
  have hcomb : c.zAvg p0n p0b + (c.z0 - c.z1) * p1n ≤ c.zAvg p1n p1b + (c.z0 - c.z1) * p1n :=
    Nat.add_le_add_right h _
  rw [h1, ← hden, ← h0] at hcomb
  exact le_of_mul_le_mul_l hd (le_of_add_le_add_l hcomb)

private theorem p0_vs_p1_pos (c : Tier2Ctrl) (hz : c.z0 < c.z1)
    (h0 : c.D * c.d0 ≤ c.zAvg c.u00 (c.D - c.u10))
    (h1 : c.zAvg c.u01 (c.D - c.u11) ≤ c.D * c.d1) :
    c.u01 * c.d0 ≤ c.u00 * c.d1 := by
  have hle : c.zAvg c.u01 (c.D - c.u11) * c.d0 ≤ c.zAvg c.u00 (c.D - c.u10) * c.d1 := by
    have ha : c.zAvg c.u01 (c.D - c.u11) * c.d0 ≤ c.D * c.d1 * c.d0 := Nat.mul_le_mul_right c.d0 h1
    have hb : c.D * c.d0 * c.d1 ≤ c.zAvg c.u00 (c.D - c.u10) * c.d1 := Nat.mul_le_mul_right c.d1 h0
    rw [assoc2, Nat.mul_comm c.d1 c.d0, ← assoc2] at ha
    exact Nat.le_trans ha hb
  have hd : 0 < c.z1 - c.z0 := sub_pos_of_lt2 hz
  have hLHS : c.zAvg c.u01 (c.D - c.u11) * c.d0 =
      c.z0 * (c.d1 * c.d0) + (c.z1 - c.z0) * (c.u01 * c.d0) := by
    rw [zAvg, d1, dist2, dist2 (c.D - c.u11) c.u01 c.d0, Nat.mul_add c.z0,
      Nat.add_assoc, assoc2 c.z0 (c.D - c.u11) c.d0, assoc2 c.z1 c.u01 c.d0,
      ← dist2 c.z0 (c.z1 - c.z0) (c.u01 * c.d0), Nat.add_comm c.z0 (c.z1 - c.z0),
      sub_add_eq (Nat.le_of_lt hz)]
  have hRHS : c.zAvg c.u00 (c.D - c.u10) * c.d1 =
      c.z0 * (c.d0 * c.d1) + (c.z1 - c.z0) * (c.u00 * c.d1) := by
    rw [zAvg, d0, dist2, dist2 (c.D - c.u10) c.u00 c.d1, Nat.mul_add c.z0,
      Nat.add_assoc, assoc2 c.z0 (c.D - c.u10) c.d1, assoc2 c.z1 c.u00 c.d1,
      ← dist2 c.z0 (c.z1 - c.z0) (c.u00 * c.d1), Nat.add_comm c.z0 (c.z1 - c.z0),
      sub_add_eq (Nat.le_of_lt hz)]
  rw [hLHS, hRHS, Nat.mul_comm c.d1 c.d0] at hle
  exact le_of_mul_le_mul_l hd (le_of_add_le_add_l hle)

private theorem p0_vs_p1_neg (c : Tier2Ctrl) (hz : c.z1 < c.z0)
    (h0 : c.D * c.d0 ≤ c.zAvg c.u00 (c.D - c.u10))
    (h1 : c.zAvg c.u01 (c.D - c.u11) ≤ c.D * c.d1) :
    c.u00 * c.d1 ≤ c.u01 * c.d0 := by
  have hle : c.zAvg c.u01 (c.D - c.u11) * c.d0 ≤ c.zAvg c.u00 (c.D - c.u10) * c.d1 := by
    have ha : c.zAvg c.u01 (c.D - c.u11) * c.d0 ≤ c.D * c.d1 * c.d0 := Nat.mul_le_mul_right c.d0 h1
    have hb : c.D * c.d0 * c.d1 ≤ c.zAvg c.u00 (c.D - c.u10) * c.d1 := Nat.mul_le_mul_right c.d1 h0
    rw [assoc2, Nat.mul_comm c.d1 c.d0, ← assoc2] at ha
    exact Nat.le_trans ha hb
  have hd : 0 < c.z0 - c.z1 := sub_pos_of_lt2 hz
  have hLHS : c.zAvg c.u01 (c.D - c.u11) * c.d0 + (c.z0 - c.z1) * (c.u01 * c.d0) =
      c.z0 * (c.d1 * c.d0) := by
    rw [zAvg, d1, dist2, Nat.add_assoc, assoc2 c.z1, ← dist2,
      Nat.add_comm c.z1, sub_add_eq (Nat.le_of_lt hz),
      assoc2 c.z0 (c.D - c.u11), ← Nat.mul_add, ← dist2]
  have hRHS : c.zAvg c.u00 (c.D - c.u10) * c.d1 + (c.z0 - c.z1) * (c.u00 * c.d1) =
      c.z0 * (c.d0 * c.d1) := by
    rw [zAvg, d0, dist2, Nat.add_assoc, assoc2 c.z1, ← dist2,
      Nat.add_comm c.z1, sub_add_eq (Nat.le_of_lt hz),
      assoc2 c.z0 (c.D - c.u10), ← Nat.mul_add, ← dist2]
  have hcomb := Nat.add_le_add_right hle ((c.z0 - c.z1) * (c.u00 * c.d1))
  rw [hRHS, Nat.mul_comm c.d0 c.d1, ← hLHS] at hcomb
  exact le_of_mul_le_mul_l hd (le_of_add_le_add_l hcomb)

private theorem p0_fixed_by_1_of_cross_eq (c : Tier2Ctrl) (hpeq : c.u00 * c.d1 = c.u01 * c.d0) :
    c.nextNum true c.u00 (c.D - c.u10) = c.D * c.u00 := by
  rw [nextNum, u, u]
  apply eq_of_add_eq_add_r (c := (c.D - c.u11) * c.u00)
  have hL : c.u01 * (c.D - c.u10) + c.u11 * c.u00 + (c.D - c.u11) * c.u00 =
            c.u01 * (c.D - c.u10) + c.D * c.u00 := by
    rw [Nat.add_assoc, ← dist2, Nat.add_comm c.u11, sub_add_eq c.hu11]
  have hR : c.u01 * (c.D - c.u10) = (c.D - c.u11) * c.u00 := by
    have hpeq2 := hpeq
    rw [d0, d1, Nat.mul_add, Nat.mul_add, Nat.mul_comm c.u00 c.u01] at hpeq2
    rw [Nat.mul_comm (c.D - c.u11)]
    exact (eq_of_add_eq_add_r hpeq2).symm
  rw [hL, hR, Nat.add_comm]

/-- **Theorem 1 (`tier2_w_le_3_has_cost3_invariant`)**:
    For EVERY exact rational Tier 2 independent randomized controller satisfying `W_obliv ≤ 3`
    on `0*`, `1*`, `(01)*`:
    EITHER both states have zero bias (`z0 = D ∧ z1 = D`, i.e., cost `= 3` everywhere),
    OR there exists a stationary belief `p* = num / (num + bar)` fixed by BOTH `f_0` and `f_1`
    with exact zero bias (`zAvg num bar = D * (num + bar)`). -/
theorem tier2_w_le_3_has_cost3_invariant (c : Tier2Ctrl) (h : c.CyclesLe3) :
    (c.z0 = c.D ∧ c.z1 = c.D) ∨
    (∃ num bar : Nat,
      0 < num + bar ∧
      c.nextNum false num bar = c.D * num ∧
      c.nextNum true  num bar = c.D * num ∧
      c.zAvg num bar = c.D * (num + bar)) := by
  cases hd0 : c.d0 with
  | zero =>
    rw [d0] at hd0
    have hu00 : c.u00 = 0 := eq_zero_of_add_eq_zero_r hd0
    have hu10 : c.u10 = c.D := sub_eq_zero_eq c.hu10 (eq_zero_of_add_eq_zero_l hd0)
    have hf0_0 : c.FixedBy0 0 1 := ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu00]; rfl⟩
    have hf0_1 : c.FixedBy0 1 0 := ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu10, Nat.mul_zero, Nat.zero_add, Nat.mul_one]⟩
    have hz0_ge : c.D ≤ c.z0 := by
      have h0 := h.cyc0 0 1 hf0_0
      rw [zAvg, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_one] at h0
      exact h0
    have hz1_ge : c.D ≤ c.z1 := by
      have h1 := h.cyc0 1 0 hf0_1
      rw [zAvg, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_one] at h1
      exact h1
    cases hd1 : c.d1 with
    | zero =>
      rw [d1] at hd1
      have hu01 : c.u01 = 0 := eq_zero_of_add_eq_zero_r hd1
      have hf1_0 : c.FixedBy1 0 1 := ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu01]; rfl⟩
      have hz0_le : c.z0 ≤ c.D := by
        have h1 := h.cyc1 0 1 hf1_0
        rw [zAvg, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one] at h1
        exact h1
      refine Or.inr ⟨0, 1, Nat.zero_lt_one, hf0_0.2, hf1_0.2, ?_⟩
      rw [zAvg, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
      exact Nat.le_antisymm hz0_le hz0_ge
    | succ d1' =>
      have hd1_pos : 0 < c.d1 := by rw [hd1]; exact Nat.zero_lt_succ d1'
      have hf1 := c.fixed1_canon hd1_pos
      have h1 := h.cyc1 c.u01 (c.D - c.u11) hf1
      have hge : c.D * (c.u01 + (c.D - c.u11)) ≤ c.zAvg c.u01 (c.D - c.u11) := by
        rw [zAvg, Nat.mul_add, Nat.add_comm (c.D * c.u01)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hz0_ge) (Nat.mul_le_mul_right _ hz1_ge)
      refine Or.inr ⟨c.u01, c.D - c.u11, hf1.1, ?_, hf1.2, Nat.le_antisymm h1 hge⟩
      rw [nextNum, u, u, hu00, hu10, Nat.zero_mul, Nat.zero_add]
  | succ d0' =>
    have hd0_pos : 0 < c.d0 := by rw [hd0]; exact Nat.zero_lt_succ d0'
    cases hd1 : c.d1 with
    | zero =>
      rw [d1] at hd1
      have hu01 : c.u01 = 0 := eq_zero_of_add_eq_zero_r hd1
      have hu11 : c.u11 = c.D := sub_eq_zero_eq c.hu11 (eq_zero_of_add_eq_zero_l hd1)
      have hf1_0 : c.FixedBy1 0 1 := ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu01]; rfl⟩
      have hf1_1 : c.FixedBy1 1 0 := ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu11, Nat.mul_zero, Nat.zero_add, Nat.mul_one]⟩
      have hz0_le : c.z0 ≤ c.D := by
        have h1 := h.cyc1 0 1 hf1_0
        rw [zAvg, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one] at h1
        exact h1
      have hz1_le : c.z1 ≤ c.D := by
        have h1 := h.cyc1 1 0 hf1_1
        rw [zAvg, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, Nat.mul_one] at h1
        exact h1
      have hf0 := c.fixed0_canon hd0_pos
      have h0 := h.cyc0 c.u00 (c.D - c.u10) hf0
      have hle : c.zAvg c.u00 (c.D - c.u10) ≤ c.D * (c.u00 + (c.D - c.u10)) := by
        rw [zAvg, Nat.mul_add, Nat.add_comm (c.D * c.u00)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hz0_le) (Nat.mul_le_mul_right _ hz1_le)
      refine Or.inr ⟨c.u00, c.D - c.u10, hf0.1, hf0.2, ?_, Nat.le_antisymm hle h0⟩
      rw [nextNum, u, u, hu01, hu11, Nat.zero_mul, Nat.zero_add]
    | succ d1' =>
      have hd1_pos : 0 < c.d1 := by rw [hd1]; exact Nat.zero_lt_succ d1'
      have hf0 := c.fixed0_canon hd0_pos
      have hf1 := c.fixed1_canon hd1_pos
      have h0 := h.cyc0 c.u00 (c.D - c.u10) hf0
      have h1 := h.cyc1 c.u01 (c.D - c.u11) hf1
      cases hd01 : c.q0Num + c.q0Bar with
      | zero =>
        obtain ⟨hu00, hu10, hu01, hu11⟩ := c.pure_flip_of_d01_zero hd0_pos hd01
        have hf0_half : c.FixedBy0 1 1 :=
          ⟨Nat.zero_lt_succ 1, by rw [nextNum, u, u, hu00, hu10, Nat.mul_one, Nat.zero_mul, Nat.add_zero]⟩
        have hf1_half : c.FixedBy1 1 1 :=
          ⟨Nat.zero_lt_succ 1, by rw [nextNum, u, u, hu01, hu11, Nat.mul_one, Nat.zero_mul, Nat.add_zero]⟩
        exact Or.inr ⟨1, 1, Nat.zero_lt_succ 1, hf0_half.2, hf1_half.2,
          Nat.le_antisymm (h.cyc1 1 1 hf1_half) (h.cyc0 1 1 hf0_half)⟩
      | succ d01' =>
        have hd01_pos : 0 < c.q0Num + c.q0Bar := by rw [hd01]; exact Nat.zero_lt_succ d01'
        have h2c : c.TwoCycle01 c.q0Num c.q0Bar c.q1Num c.q1Bar :=
          ⟨hd01_pos, c.q0_q1_same_den, c.two_cycle_step0, c.two_cycle_step1⟩
        have h01 := h.cyc01 c.q0Num c.q0Bar c.q1Num c.q1Bar h2c
        cases Nat.le_total c.z0 c.z1 with
        | inl hzle =>
          cases Nat.eq_or_lt_of_le hzle with
          | inl hzeq =>
            have hz0_ge : c.D ≤ c.z0 := by
              rw [zAvg, ← hzeq, ← Nat.mul_add, Nat.add_comm (c.D - c.u10)] at h0
              exact le_of_mul_le_mul_r hf0.1 h0
            have hz0_le : c.z0 ≤ c.D := by
              rw [zAvg, ← hzeq, ← Nat.mul_add, Nat.add_comm (c.D - c.u11)] at h1
              exact le_of_mul_le_mul_r hf1.1 h1
            have hzD : c.z0 = c.D := Nat.le_antisymm hz0_le hz0_ge
            exact Or.inl ⟨hzD, by rw [← hzeq, hzD]⟩
          | inr hzlt =>
            have hp01 : c.u01 * c.d0 ≤ c.u00 * c.d1 := by
              have h0' := h0; rw [Nat.add_comm c.u00] at h0'
              have h1' := h1; rw [Nat.add_comm c.u01] at h1'
              exact c.p0_vs_p1_pos hzlt h0' h1'
            have hq01 : c.q0Num ≤ c.q1Num := zAvg_cmp_pos c.q0_q1_same_den hzlt h01
            have hp10 : c.u00 * c.d1 ≤ c.u01 * c.d0 := by
              have hadd : c.q0Num + c.u00 * c.d1 ≤ c.q1Num + c.u00 * c.d1 := Nat.add_le_add_right hq01 _
              rw [c.opposite_sign_identity] at hadd
              exact le_of_add_le_add_l hadd
            have hfix1 := c.p0_fixed_by_1_of_cross_eq (Nat.le_antisymm hp10 hp01)
            have hzle_p0 := h.cyc1 c.u00 (c.D - c.u10) ⟨hf0.1, hfix1⟩
            exact Or.inr ⟨c.u00, c.D - c.u10, hf0.1, hf0.2, hfix1, Nat.le_antisymm hzle_p0 h0⟩
        | inr hzge =>
          cases Nat.eq_or_lt_of_le hzge with
          | inl hzeq =>
            have hz0_ge : c.D ≤ c.z0 := by
              rw [zAvg, hzeq, ← Nat.mul_add, Nat.add_comm (c.D - c.u10)] at h0
              exact le_of_mul_le_mul_r hf0.1 h0
            have hz0_le : c.z0 ≤ c.D := by
              rw [zAvg, hzeq, ← Nat.mul_add, Nat.add_comm (c.D - c.u11)] at h1
              exact le_of_mul_le_mul_r hf1.1 h1
            have hzD : c.z0 = c.D := Nat.le_antisymm hz0_le hz0_ge
            exact Or.inl ⟨hzD, by rw [hzeq, hzD]⟩
          | inr hzgt =>
            have hp10 : c.u00 * c.d1 ≤ c.u01 * c.d0 := by
              have h0' := h0; rw [Nat.add_comm c.u00] at h0'
              have h1' := h1; rw [Nat.add_comm c.u01] at h1'
              exact c.p0_vs_p1_neg hzgt h0' h1'
            have hq10 : c.q1Num ≤ c.q0Num := zAvg_cmp_neg c.q0_q1_same_den hzgt h01
            have hp01 : c.u01 * c.d0 ≤ c.u00 * c.d1 := by
              have hadd : c.q1Num + c.u01 * c.d0 ≤ c.q0Num + c.u01 * c.d0 := Nat.add_le_add_right hq10 _
              rw [← c.opposite_sign_identity] at hadd
              exact le_of_add_le_add_l hadd
            have hfix1 := c.p0_fixed_by_1_of_cross_eq (Nat.le_antisymm hp10 hp01)
            have hzle_p0 := h.cyc1 c.u00 (c.D - c.u10) ⟨hf0.1, hfix1⟩
            exact Or.inr ⟨c.u00, c.D - c.u10, hf0.1, hf0.2, hfix1, Nat.le_antisymm hzle_p0 h0⟩

/-- **Theorem 2 (`tier2_cannot_beat_w3`)**:
    NO Tier 2 independent randomized controller can beat `W_obliv = 3` across the 3 cycles
    `0*`, `1*`, `(01)*` (`W_obliv ≥ 3` ALWAYS!). -/
theorem tier2_cannot_beat_w3 (c : Tier2Ctrl) : ¬ c.CyclesLt3 := by
  intro hlt
  have hle : c.CyclesLe3 :=
    ⟨fun n b hf => Nat.le_of_lt (hlt.cyc0 n b hf),
     fun n b hf => Nat.le_of_lt (hlt.cyc1 n b hf),
     fun a b d e h2 => Nat.le_of_lt (hlt.cyc01 a b d e h2)⟩
  cases tier2_w_le_3_has_cost3_invariant c hle with
  | inl hzD =>
    -- Always exists a fixed point of f0
    cases hd0 : c.d0 with
    | zero =>
      rw [d0] at hd0
      have hu00 : c.u00 = 0 := eq_zero_of_add_eq_zero_r hd0
      have h0 := hlt.cyc0 0 1 ⟨Nat.zero_lt_one, by rw [nextNum, u, u, hu00]; rfl⟩
      rw [zAvg, hzD.1, hzD.2, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at h0
      exact Nat.lt_irrefl _ h0
    | succ d0' =>
      have hf0 := c.fixed0_canon (by rw [hd0]; exact Nat.zero_lt_succ d0')
      have h0 := hlt.cyc0 c.u00 (c.D - c.u10) hf0
      rw [zAvg, hzD.1, hzD.2, ← Nat.mul_add, Nat.add_comm (c.D - c.u10)] at h0
      exact Nat.lt_irrefl _ h0
  | inr hex =>
    obtain ⟨num, bar, hpos, hfix0, _, hzEq⟩ := hex
    have h0 := hlt.cyc0 num bar ⟨hpos, hfix0⟩
    rw [hzEq] at h0
    exact Nat.lt_irrefl _ h0

private theorem stepCost_linear_convex (c : Tier2Ctrl) (xp x : Bool) (num bar : Nat) :
    bar * c.stepCostAtPost xp (c.u false x) (c.uBar false x) +
    num * c.stepCostAtPost xp (c.u true  x) (c.uBar true  x) =
    c.stepCostAtPost xp (c.nextNum x num bar) (c.nextBar x num bar) := by
  have hsumF := c.u_add_uBar false x
  have hsumT := c.u_add_uBar true x
  have hns   := c.next_sum x num bar
  have hzlin : bar * c.zAvg (c.u false x) (c.uBar false x) +
               num * c.zAvg (c.u true  x) (c.uBar true  x) =
               c.zAvg (c.nextNum x num bar) (c.nextBar x num bar) := by
    rw [zAvg, zAvg, zAvg, nextNum, nextBar, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.add_add_add_comm]
    have h1 : bar * (c.z0 * c.uBar false x) = c.z0 * (c.uBar false x * bar) := by
      rw [Nat.mul_comm bar, assoc2, Nat.mul_comm (c.uBar false x)]
    have h2 : num * (c.z0 * c.uBar true x) = c.z0 * (c.uBar true x * num) := by
      rw [Nat.mul_comm num, assoc2, Nat.mul_comm (c.uBar true x)]
    have h3 : bar * (c.z1 * c.u false x) = c.z1 * (c.u false x * bar) := by
      rw [Nat.mul_comm bar, assoc2, Nat.mul_comm (c.u false x)]
    have h4 : num * (c.z1 * c.u true x) = c.z1 * (c.u true x * num) := by
      rw [Nat.mul_comm num, assoc2, Nat.mul_comm (c.u true x)]
    rw [h1, h2, h3, h4]
  cases xp with
  | true =>
    rw [stepCostAtPost, stepCostAtPost, stepCostAtPost, hsumF, hsumT, hns]
    rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]
    have hl : bar * (c.D * c.D) + num * (c.D * c.D) = c.D * (c.D * (num + bar)) := by
      rw [← dist2, Nat.add_comm bar num, Nat.mul_comm (num + bar), assoc2]
    have hr : bar * (2 * c.zAvg (c.u false x) (c.uBar false x)) +
              num * (2 * c.zAvg (c.u true  x) (c.uBar true  x)) =
              2 * c.zAvg (c.nextNum x num bar) (c.nextBar x num bar) := by
      rw [← hzlin, Nat.mul_add, ← assoc2 bar 2, Nat.mul_comm bar 2, assoc2 2 bar,
        ← assoc2 num 2, Nat.mul_comm num 2, assoc2 2 num]
    rw [hl, hr]
  | false =>
    rw [stepCostAtPost, stepCostAtPost, stepCostAtPost, hsumF, hsumT, hns]
    have hleF : 2 * c.zAvg (c.u false x) (c.uBar false x) ≤ 5 * c.D * c.D := by
      have h1 := c.zAvg_le_two_D (c.u false x) (c.uBar false x)
      rw [hsumF] at h1
      have h2 := Nat.mul_le_mul_left 2 h1
      have h4 : 2 * (2 * c.D * c.D) = 4 * c.D * c.D := by
        rw [← assoc2 2 (2 * c.D) c.D, ← assoc2 2 2 c.D]
      rw [h4] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_right c.D (Nat.mul_le_mul_right c.D (by decide)))
    have hleT : 2 * c.zAvg (c.u true x) (c.uBar true x) ≤ 5 * c.D * c.D := by
      have h1 := c.zAvg_le_two_D (c.u true x) (c.uBar true x)
      rw [hsumT] at h1
      have h2 := Nat.mul_le_mul_left 2 h1
      have h4 : 2 * (2 * c.D * c.D) = 4 * c.D * c.D := by
        rw [← assoc2 2 (2 * c.D) c.D, ← assoc2 2 2 c.D]
      rw [h4] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_right c.D (Nat.mul_le_mul_right c.D (by decide)))
    have hleN : 2 * c.zAvg (c.nextNum x num bar) (c.nextBar x num bar) ≤
                5 * c.D * (c.D * (num + bar)) := by
      have h1 := c.zAvg_le_two_D (c.nextNum x num bar) (c.nextBar x num bar)
      rw [hns] at h1
      have h2 := Nat.mul_le_mul_left 2 h1
      have h4 : 2 * (2 * c.D * (c.D * (num + bar))) = 4 * c.D * (c.D * (num + bar)) := by
        rw [← assoc2 2 (2 * c.D) (c.D * (num + bar)), ← assoc2 2 2 c.D]
      rw [h4] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    apply eq_of_add_eq_add_r (c := 2 * c.zAvg (c.nextNum x num bar) (c.nextBar x num bar))
    rw [sub_add_eq hleN, ← hzlin, Nat.mul_add, Nat.add_add_add_comm]
    have hF : bar * (5 * c.D * c.D - 2 * c.zAvg (c.u false x) (c.uBar false x)) +
              2 * (bar * c.zAvg (c.u false x) (c.uBar false x)) = bar * (5 * c.D * c.D) := by
      rw [← assoc2 2 bar, Nat.mul_comm 2 bar, assoc2 bar 2, ← Nat.mul_add bar, sub_add_eq hleF]
    have hT : num * (5 * c.D * c.D - 2 * c.zAvg (c.u true x) (c.uBar true x)) +
              2 * (num * c.zAvg (c.u true x) (c.uBar true x)) = num * (5 * c.D * c.D) := by
      rw [← assoc2 2 num, Nat.mul_comm 2 num, assoc2 num 2, ← Nat.mul_add num, sub_add_eq hleT]
    rw [hF, hT, ← dist2, Nat.add_comm bar num, Nat.mul_comm (num + bar), assoc2 (5 * c.D)]

private theorem stepCost_eq_3_of_zero_bias (c : Tier2Ctrl) (xp : Bool) (pNum pBar : Nat)
    (hz : c.zAvg pNum pBar = c.D * (pNum + pBar)) :
    c.stepCostAtPost xp pNum pBar = 3 * c.D * (pNum + pBar) := by
  cases xp with
  | true =>
    rw [stepCostAtPost, hz, ← assoc2 2 c.D, ← dist2 c.D (2 * c.D)]
    have h3 : c.D + 2 * c.D = 3 * c.D := by
      rw [Nat.two_mul, Nat.mul_comm 3, Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]
    rw [h3]
  | false =>
    rw [stepCostAtPost, hz, ← assoc2 2 c.D]
    apply eq_of_add_eq_add_r (c := 2 * c.D * (pNum + pBar))
    have hle : 2 * c.D * (pNum + pBar) ≤ 5 * c.D * (pNum + pBar) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    rw [sub_add_eq hle, ← dist2, ← dist2]

private theorem nomCost_exact_3_at_invariant (c : Tier2Ctrl) (num bar : Nat)
    (hf0 : c.nextNum false num bar = c.D * num)
    (hf1 : c.nextNum true  num bar = c.D * num)
    (hz  : c.zAvg num bar = c.D * (num + bar)) (n : Nat) (xp : Bool) :
    bar * c.nomCost n false xp + num * c.nomCost n true xp =
    (num + bar) * (3 * n * (2 * c.D) ^ n * c.D) := by
  have hb0 : c.nextBar false num bar = c.D * bar := by
    apply eq_of_add_eq_add_r (c := c.D * num)
    rw [Nat.add_comm (c.nextBar false num bar), ← hf0, c.next_sum, Nat.mul_add, Nat.add_comm (c.D * num), hf0]
  have hb1 : c.nextBar true num bar = c.D * bar := by
    apply eq_of_add_eq_add_r (c := c.D * num)
    rw [Nat.add_comm (c.nextBar true num bar), ← hf1, c.next_sum, Nat.mul_add, Nat.add_comm (c.D * num), hf1]
  induction n generalizing xp with
  | zero =>
    rw [nomCost, nomCost, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_zero,
      Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]
  | succ n ih =>
    rw [nomCost, nomCost, Nat.mul_add bar, Nat.mul_add num, Nat.add_add_add_comm]
    -- Step part
    have hstep :
        bar * ((c.stepCostAtPost xp (c.u false false) (c.uBar false false) +
                c.stepCostAtPost xp (c.u false true)  (c.uBar false true)) * (2 * c.D) ^ n) +
        num * ((c.stepCostAtPost xp (c.u true  false) (c.uBar true  false) +
                c.stepCostAtPost xp (c.u true  true)  (c.uBar true  true))  * (2 * c.D) ^ n) =
        (num + bar) * (3 * (2 * c.D) ^ (n + 1) * c.D) := by
      rw [← assoc2 bar, ← assoc2 num, ← dist2, Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
        stepCost_linear_convex, stepCost_linear_convex, hf0, hb0, hf1, hb1]
      have hzD : c.zAvg (c.D * num) (c.D * bar) = c.D * (c.D * num + c.D * bar) := by
        rw [zAvg, ← assoc2 c.z0 c.D bar, Nat.mul_comm c.z0 c.D, assoc2 c.D c.z0 bar,
          ← assoc2 c.z1 c.D num, Nat.mul_comm c.z1 c.D, assoc2 c.D c.z1 num,
          ← Nat.mul_add c.D, ← Nat.mul_add c.D]
        have hz' : c.z0 * bar + c.z1 * num = c.D * (num + bar) := hz
        rw [hz']
      rw [stepCost_eq_3_of_zero_bias c xp (c.D * num) (c.D * bar) hzD]
      rw [← Nat.two_mul, ← Nat.mul_add c.D num bar, Nat.pow_succ]
      have hfactor : 2 * (3 * c.D * (c.D * (num + bar))) * (2 * c.D) ^ n =
                     (num + bar) * (2 * (3 * c.D * c.D) * (2 * c.D) ^ n) := by
        rw [Nat.mul_comm c.D (num + bar), ← assoc2 (3 * c.D) (num + bar) c.D,
          Nat.mul_comm (3 * c.D) (num + bar), assoc2 (num + bar) (3 * c.D) c.D,
          ← assoc2 2 (num + bar), Nat.mul_comm 2 (num + bar), assoc2 (num + bar) 2,
          assoc2 (num + bar) (2 * (3 * c.D * c.D))]
      have hinner : 2 * (3 * c.D * c.D) * (2 * c.D) ^ n =
                    3 * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
        calc 2 * (3 * c.D * c.D) * (2 * c.D) ^ n
            = (2 * 3) * (c.D * c.D) * (2 * c.D) ^ n := by
                rw [assoc2 3 c.D c.D, ← assoc2 2 3]
          _ = 3 * ((2 * c.D) * c.D) * (2 * c.D) ^ n := by
                rw [Nat.mul_comm 2 3, assoc2 3 2, ← assoc2 2 c.D, ← assoc2 3]
          _ = 3 * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
                rw [assoc2 3 (2 * c.D * c.D), Nat.mul_comm (2 * c.D * c.D) ((2 * c.D) ^ n),
                  ← assoc2 ((2 * c.D) ^ n) (2 * c.D) c.D, ← assoc2 3]
      rw [hfactor, hinner]
    -- Future part
    have hfut :
        bar * ((c.uBar false false * c.nomCost n false false + c.u false false * c.nomCost n true false) +
               (c.uBar false true  * c.nomCost n false true  + c.u false true  * c.nomCost n true true)) +
        num * ((c.uBar true  false * c.nomCost n false false + c.u true  false * c.nomCost n true false) +
               (c.uBar true  true  * c.nomCost n false true  + c.u true  true  * c.nomCost n true true)) =
        (num + bar) * (3 * n * (2 * c.D) ^ (n + 1) * c.D) := by
      rw [Nat.mul_add bar, Nat.mul_add num, Nat.add_add_add_comm]
      have hfF :
          bar * (c.uBar false false * c.nomCost n false false + c.u false false * c.nomCost n true false) +
          num * (c.uBar true  false * c.nomCost n false false + c.u true  false * c.nomCost n true false) =
          c.D * ((num + bar) * (3 * n * (2 * c.D) ^ n * c.D)) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          ← assoc2 bar, ← assoc2 num, ← assoc2 bar, ← assoc2 num,
          ← dist2, ← dist2, Nat.mul_comm bar, Nat.mul_comm num,
          Nat.mul_comm bar, Nat.mul_comm num]
        change c.nextBar false num bar * c.nomCost n false false +
               c.nextNum false num bar * c.nomCost n true  false = _
        rw [hb0, hf0, assoc2, assoc2, ← Nat.mul_add, ih false]
      have hfT :
          bar * (c.uBar false true * c.nomCost n false true + c.u false true * c.nomCost n true true) +
          num * (c.uBar true  true * c.nomCost n false true + c.u true  true * c.nomCost n true true) =
          c.D * ((num + bar) * (3 * n * (2 * c.D) ^ n * c.D)) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          ← assoc2 bar, ← assoc2 num, ← assoc2 bar, ← assoc2 num,
          ← dist2, ← dist2, Nat.mul_comm bar, Nat.mul_comm num,
          Nat.mul_comm bar, Nat.mul_comm num]
        change c.nextBar true num bar * c.nomCost n false true +
               c.nextNum true num bar * c.nomCost n true  true = _
        rw [hb1, hf1, assoc2, assoc2, ← Nat.mul_add, ih true]
      rw [hfF, hfT, ← Nat.two_mul, Nat.pow_succ]
      calc 2 * (c.D * ((num + bar) * (3 * n * (2 * c.D) ^ n * c.D)))
          = (num + bar) * ((2 * c.D) * (3 * n * (2 * c.D) ^ n * c.D)) := by
              rw [← assoc2 2 c.D, ← assoc2 (2 * c.D), Nat.mul_comm (2 * c.D) (num + bar), assoc2 (num + bar)]
        _ = (num + bar) * (3 * n * ((2 * c.D) ^ n * (2 * c.D)) * c.D) := by
              have hinner : (2 * c.D) * (3 * n * (2 * c.D) ^ n * c.D) =
                            3 * n * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
                rw [← assoc2 (2 * c.D) (3 * n * (2 * c.D) ^ n) c.D,
                  Nat.mul_comm (2 * c.D) (3 * n * (2 * c.D) ^ n),
                  assoc2 (3 * n) ((2 * c.D) ^ n) (2 * c.D)]
              rw [hinner]
    rw [hstep, hfut, ← Nat.mul_add, ← dist2, ← dist2, Nat.mul_succ, Nat.add_comm (3 * n)]

private theorem nomCost_exact_3_of_zero_bias_all (c : Tier2Ctrl) (hz0 : c.z0 = c.D) (hz1 : c.z1 = c.D)
    (n : Nat) (q xp : Bool) :
    c.nomCost n q xp = 3 * n * (2 * c.D) ^ n * c.D := by
  have hzAll : ∀ a b, c.zAvg a b = c.D * (a + b) := by
    intro a b; rw [zAvg, hz0, hz1, ← Nat.mul_add, Nat.add_comm b a]
  induction n generalizing q xp with
  | zero => rw [nomCost, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
  | succ n ih =>
    rw [nomCost,
      stepCost_eq_3_of_zero_bias c xp _ _ (hzAll _ _),
      stepCost_eq_3_of_zero_bias c xp _ _ (hzAll _ _),
      c.u_add_uBar q false, c.u_add_uBar q true,
      ih false false, ih true false, ih false true, ih true true,
      ← dist2 (c.uBar q false) (c.u q false), ← dist2 (c.uBar q true) (c.u q true),
      Nat.add_comm (c.uBar q false), Nat.add_comm (c.uBar q true),
      c.u_add_uBar q false, c.u_add_uBar q true,
      ← Nat.two_mul, ← Nat.two_mul, Nat.pow_succ, Nat.mul_succ 3 n, dist2, dist2]
    have h1 : 2 * (3 * c.D * c.D) * (2 * c.D) ^ n = 3 * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
      calc 2 * (3 * c.D * c.D) * (2 * c.D) ^ n
          = (2 * 3) * (c.D * c.D) * (2 * c.D) ^ n := by rw [assoc2 3 c.D c.D, ← assoc2 2 3]
        _ = 3 * ((2 * c.D) * c.D) * (2 * c.D) ^ n := by
            rw [Nat.mul_comm 2 3, assoc2 3 2, ← assoc2 2 c.D, ← assoc2 3]
        _ = 3 * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
            rw [assoc2 3 (2 * c.D * c.D), Nat.mul_comm (2 * c.D * c.D) ((2 * c.D) ^ n),
              ← assoc2 ((2 * c.D) ^ n) (2 * c.D) c.D, ← assoc2 3]
    have h2 : 2 * (c.D * (3 * n * (2 * c.D) ^ n * c.D)) =
              3 * n * ((2 * c.D) ^ n * (2 * c.D)) * c.D := by
      rw [← assoc2 2 c.D, ← assoc2 (2 * c.D) (3 * n * (2 * c.D) ^ n) c.D,
        Nat.mul_comm (2 * c.D) (3 * n * (2 * c.D) ^ n),
        assoc2 (3 * n) ((2 * c.D) ^ n) (2 * c.D)]
    rw [h1, h2, Nat.add_comm]

/-- **Theorem 3 (`tier2_w_le_3_forces_nominal_ge_3`)**:
    For EVERY Tier 2 independent randomized controller satisfying `W_obliv ≤ 3` on `0*`, `1*`, `(01)*`,
    at EVERY horizon `n` and EVERY previous bit `xp`, there exists a pure initial state `q ∈ {false, true}`
    whose exact `n`-step nominal expected cost is **`≥ 3 * n`** (`E ≥ 3`!). -/
theorem tier2_w_le_3_forces_nominal_ge_3 (c : Tier2Ctrl) (h : c.CyclesLe3) (n : Nat) (xp : Bool) :
    ∃ q : Bool, 3 * n * (2 * c.D) ^ n * c.D ≤ c.nomCost n q xp := by
  cases tier2_w_le_3_has_cost3_invariant c h with
  | inl hzD =>
    exact ⟨false, by rw [c.nomCost_exact_3_of_zero_bias_all hzD.1 hzD.2 n false xp]; exact Nat.le_refl _⟩
  | inr hex =>
    obtain ⟨num, bar, hpos, hf0, hf1, hz⟩ := hex
    have heq := c.nomCost_exact_3_at_invariant num bar hf0 hf1 hz n xp
    cases exists_pure_ge_of_convex hpos (by rw [heq]; exact Nat.le_refl _) with
    | inl hF => exact ⟨false, hF⟩
    | inr hT => exact ⟨true,  hT⟩

end Tier2Ctrl

/-! ## Part 2: Tier 3 (Joint Table Distribution over Pure Moore Tables) Shatters `W = 3`! -/

/-- Pure Moore action routes: `zero` (1 if `xp=false`, 5 if `xp=true`), `one` (5 / 1). -/
inductive PureRoute where
  | zero
  | one
deriving DecidableEq

def routeCost (xp : Bool) (r : PureRoute) : Nat :=
  match xp, r with
  | false, .zero => 1
  | false, .one  => 5
  | true,  .zero => 5
  | true,  .one  => 1

/-- Pure 1-bit deterministic Moore table:
    - `u q x : Bool` updates memory `q' = u(q, x)`
    - `r q' : PureRoute` reads ONLY `q'` (NEVER `x` directly!). -/
structure PureMooreTable where
  u00 : Bool
  u01 : Bool
  u10 : Bool
  u11 : Bool
  r0  : PureRoute
  r1  : PureRoute

def PureMooreTable.upd (t : PureMooreTable) (q x : Bool) : Bool :=
  match q, x with
  | false, false => t.u00
  | false, true  => t.u01
  | true,  false => t.u10
  | true,  true  => t.u11

def PureMooreTable.read (t : PureMooreTable) (q' : Bool) : PureRoute :=
  match q' with
  | false => t.r0
  | true  => t.r1

def PureMooreTable.cost (t : PureMooreTable) (q xp x : Bool) : Nat :=
  routeCost xp (t.read (t.upd q x))

/-- Exact Tier 3 Joint Table Distribution: finite weighted list of pure Moore tables summing to `D`. -/
structure JointDist where
  D      : Nat
  tables : List (Nat × PureMooreTable)

def JointDist.weightSum : List (Nat × PureMooreTable) → Nat
  | [] => 0
  | (w, _) :: ts => w + JointDist.weightSum ts

def JointDist.p1Sum (q x : Bool) : List (Nat × PureMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => (if t.upd q x then w else 0) + JointDist.p1Sum q x ts

def JointDist.p0Sum (q x : Bool) : List (Nat × PureMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => (if t.upd q x then 0 else w) + JointDist.p0Sum q x ts

def JointDist.costSum (q xp x : Bool) : List (Nat × PureMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => w * t.cost q xp x + JointDist.costSum q xp x ts

def JointDist.p1Num (d : JointDist) (q x : Bool) : Nat := JointDist.p1Sum q x d.tables
def JointDist.p0Num (d : JointDist) (q x : Bool) : Nat := JointDist.p0Sum q x d.tables
def JointDist.stepCostNum (d : JointDist) (q xp x : Bool) : Nat := JointDist.costSum q xp x d.tables

/-- Exact `n`-step nominal cumulative expected cost from `(q, xp)` under i.i.d. fair `x_t`,
    scaled by `(2 * d.D)^n`. -/
def JointDist.nomMass (d : JointDist) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let stepF := d.stepCostNum q xp false * (2 * d.D) ^ n
    let stepT := d.stepCostNum q xp true  * (2 * d.D) ^ n
    let futF  := d.p0Num q false * d.nomMass n false false + d.p1Num q false * d.nomMass n true false
    let futT  := d.p0Num q true  * d.nomMass n false true  + d.p1Num q true  * d.nomMass n true true
    (stepF + futF) + (stepT + futT)

/-- Exact `n`-step adaptive-adversary worst-case cumulative expected cost from `(q, xp)`
    (adversary observes internal memory `q` and chooses `x ∈ {false, true}`), scaled by `d.D^n`. -/
def JointDist.adaptPeak (d : JointDist) : Nat → Bool → Bool → Nat
  | 0, _, _ => 0
  | n + 1, q, xp =>
    let valF := d.stepCostNum q xp false * d.D ^ n +
                (d.p0Num q false * d.adaptPeak n false false + d.p1Num q false * d.adaptPeak n true false)
    let valT := d.stepCostNum q xp true * d.D ^ n +
                (d.p0Num q true  * d.adaptPeak n false true  + d.p1Num q true  * d.adaptPeak n true true)
    max valF valT

/-- Exact `|xs|`-step oblivious-adversary expected cumulative cost for ANY input sequence `xs : List Bool`,
    starting from belief `p = num / (num + bar)` and previous bit `xp`, scaled by `(num + bar) * d.D^|xs|`. -/
def JointDist.oblivCost (d : JointDist) : Nat → Nat → Bool → List Bool → Nat
  | _, _, _, [] => 0
  | num, bar, xp, x :: xs =>
    let step := (bar * d.stepCostNum false xp x + num * d.stepCostNum true xp x) * d.D ^ xs.length
    let num' := bar * d.p1Num false x + num * d.p1Num true x
    let bar' := bar * d.p0Num false x + num * d.p0Num true x
    step + d.oblivCost num' bar' x xs

/-! ### Explicit Pure Moore Table Definitions (No Magic Matrices — Derived by Lean Kernel!) -/

/-- `u = 1000` (`¬q ∧ ¬x`, parity family), `r = (Zero, One)`. -/
def tblParity1 : PureMooreTable := ⟨true, false, false, false, .zero, .one⟩
/-- `u = 0011` (`keep`: `q' = q`), `r = (One, Zero)`. -/
def tblKeepFlip : PureMooreTable := ⟨false, false, true, true, .one, .zero⟩
/-- `u = 1011` (`¬x ∨ q`), `r = (One, Zero)`. -/
def tblOrFlip : PureMooreTable := ⟨true, false, true, true, .one, .zero⟩
/-- `u = 0010` (`q ∧ ¬x`, parity family), `r = (One, Zero)`. -/
def tblParity2 : PureMooreTable := ⟨false, false, true, false, .one, .zero⟩
/-- `u = 1010` (`¬x`), `r = (One, One)`. -/
def tblNotXOne : PureMooreTable := ⟨true, false, true, false, .one, .one⟩

/-- **Controller A**: Single 6-sided die (`D = 6`, 4 pure Moore tables: `2/6, 2/6, 1/6, 1/6`). -/
def die6Dist : JointDist :=
  { D := 6
    tables := [(2, tblParity1), (2, tblKeepFlip), (1, tblOrFlip), (1, tblNotXOne)] }

/-- **Controller B**: 5-table near-`2√3 - 1` equalizer (`D = 30`, weights `11, 7, 5, 4, 3`). -/
def nearSqrt3Dist : JointDist :=
  { D := 30
    tables :=
      [(11, tblParity1), (7, tblKeepFlip), (5, tblOrFlip), (4, tblParity2), (3, tblNotXOne)] }

/-- Kernel verification that both weight lists sum exactly to `D`. -/
private theorem die6_weights_ok : JointDist.weightSum die6Dist.tables = die6Dist.D := by decide
private theorem nearSqrt3_weights_ok : JointDist.weightSum nearSqrt3Dist.tables = nearSqrt3Dist.D := by decide

/-! ### Generic Zero-Axiom Bellman Certification Engines for `JointDist` -/

private theorem nom_bellman_induction (d : JointDist) (S g Hmax : Nat) (h : Bool → Bool → Nat)
    (hD : ∀ q x, d.p0Num q x + d.p1Num q x = d.D)
    (hbd : ∀ q xp, h q xp ≤ Hmax)
    (hrow : ∀ q xp,
      (S * d.stepCostNum q xp false + (d.p0Num q false * h false false + d.p1Num q false * h true false)) +
      (S * d.stepCostNum q xp true  + (d.p0Num q true  * h false true  + d.p1Num q true  * h true true))
      ≤ 2 * d.D * (g + h q xp))
    (n : Nat) (q xp : Bool) :
    S * d.nomMass n q xp ≤ (n * g + Hmax) * (2 * d.D) ^ n := by
  have haux : ∀ (m : Nat) (q xp : Bool), S * d.nomMass m q xp ≤ (m * g + h q xp) * (2 * d.D) ^ m := by
    intro m
    induction m with
    | zero => intro q xp; rw [JointDist.nomMass, Nat.mul_zero]; exact Nat.zero_le _
    | succ m ih =>
      intro q xp
      rw [JointDist.nomMass, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add]
      have hF0 : S * (d.p0Num q false * d.nomMass m false false) ≤
                 d.p0Num q false * ((m * g + h false false) * (2 * d.D) ^ m) := by
        rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih false false)
      have hF1 : S * (d.p1Num q false * d.nomMass m true false) ≤
                 d.p1Num q false * ((m * g + h true false) * (2 * d.D) ^ m) := by
        rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih true false)
      have hT0 : S * (d.p0Num q true * d.nomMass m false true) ≤
                 d.p0Num q true * ((m * g + h false true) * (2 * d.D) ^ m) := by
        rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih false true)
      have hT1 : S * (d.p1Num q true * d.nomMass m true true) ≤
                 d.p1Num q true * ((m * g + h true true) * (2 * d.D) ^ m) := by
        rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih true true)
      have hcombF :
          S * (d.stepCostNum q xp false * (2 * d.D) ^ m) +
          (d.p0Num q false * ((m * g + h false false) * (2 * d.D) ^ m) +
           d.p1Num q false * ((m * g + h true  false) * (2 * d.D) ^ m)) =
          (S * d.stepCostNum q xp false +
            (d.p0Num q false * h false false + d.p1Num q false * h true false) +
            d.D * (m * g)) * (2 * d.D) ^ m := by
        rw [← assoc2 S, ← assoc2 (d.p0Num q false), ← assoc2 (d.p1Num q false),
          ← dist2, ← dist2, Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          ← dist2 (d.p0Num q false) (d.p1Num q false), hD q false,
          Nat.add_comm (d.D * (m * g)), ← Nat.add_assoc]
      have hcombT :
          S * (d.stepCostNum q xp true * (2 * d.D) ^ m) +
          (d.p0Num q true * ((m * g + h false true) * (2 * d.D) ^ m) +
           d.p1Num q true * ((m * g + h true  true) * (2 * d.D) ^ m)) =
          (S * d.stepCostNum q xp true +
            (d.p0Num q true * h false true + d.p1Num q true * h true true) +
            d.D * (m * g)) * (2 * d.D) ^ m := by
        rw [← assoc2 S, ← assoc2 (d.p0Num q true), ← assoc2 (d.p1Num q true),
          ← dist2, ← dist2, Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          ← dist2 (d.p0Num q true) (d.p1Num q true), hD q true,
          Nat.add_comm (d.D * (m * g)), ← Nat.add_assoc]
      have hstep :
          (S * (d.stepCostNum q xp false * (2 * d.D) ^ m) +
            (S * (d.p0Num q false * d.nomMass m false false) + S * (d.p1Num q false * d.nomMass m true false))) +
          (S * (d.stepCostNum q xp true * (2 * d.D) ^ m) +
            (S * (d.p0Num q true * d.nomMass m false true) + S * (d.p1Num q true * d.nomMass m true true))) ≤
          ((S * d.stepCostNum q xp false + (d.p0Num q false * h false false + d.p1Num q false * h true false)) +
           (S * d.stepCostNum q xp true  + (d.p0Num q true  * h false true  + d.p1Num q true  * h true true)) +
           2 * d.D * (m * g)) * (2 * d.D) ^ m := by
        have h1F := Nat.add_le_add_left (Nat.add_le_add hF0 hF1) (S * (d.stepCostNum q xp false * (2 * d.D) ^ m))
        have h1T := Nat.add_le_add_left (Nat.add_le_add hT0 hT1) (S * (d.stepCostNum q xp true  * (2 * d.D) ^ m))
        have h1 := Nat.add_le_add h1F h1T
        rw [hcombF, hcombT, ← dist2,
          Nat.add_add_add_comm (S * d.stepCostNum q xp false + (d.p0Num q false * h false false + d.p1Num q false * h true false)),
          ← Nat.two_mul, ← assoc2 2 d.D] at h1
        exact h1
      apply Nat.le_trans hstep
      have hbell := Nat.mul_le_mul_right ((2 * d.D) ^ m) (Nat.add_le_add_right (hrow q xp) (2 * d.D * (m * g)))
      apply Nat.le_trans hbell
      rw [← Nat.mul_add, Nat.pow_succ, Nat.succ_mul m g]
      have hsum : (g + h q xp) + m * g = (m * g + g) + h q xp := by
        rw [Nat.add_comm (g + h q xp), ← Nat.add_assoc]
      rw [hsum, Nat.mul_comm (2 * d.D), assoc2 _ (2 * d.D), Nat.mul_comm (2 * d.D) ((2 * d.D) ^ m)]
      exact Nat.le_refl _
  exact Nat.le_trans (haux n q xp)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hbd q xp) _))

private theorem adapt_bellman_induction (d : JointDist) (S g Hmax : Nat) (h : Bool → Bool → Nat)
    (hD : ∀ q x, d.p0Num q x + d.p1Num q x = d.D)
    (hbd : ∀ q xp, h q xp ≤ Hmax)
    (hrow : ∀ q xp x,
      S * d.stepCostNum q xp x + (d.p0Num q x * h false x + d.p1Num q x * h true x)
      ≤ d.D * (g + h q xp))
    (n : Nat) (q xp : Bool) :
    S * d.adaptPeak n q xp ≤ (n * g + Hmax) * d.D ^ n := by
  have haux : ∀ (m : Nat) (q xp : Bool), S * d.adaptPeak m q xp ≤ (m * g + h q xp) * d.D ^ m := by
    intro m
    induction m with
    | zero => intro q xp; rw [JointDist.adaptPeak, Nat.mul_zero]; exact Nat.zero_le _
    | succ m ih =>
      intro q xp
      rw [JointDist.adaptPeak, mul_max_l]
      have hbranch : ∀ x : Bool,
          S * (d.stepCostNum q xp x * d.D ^ m +
               (d.p0Num q x * d.adaptPeak m false x + d.p1Num q x * d.adaptPeak m true x))
          ≤ ((m + 1) * g + h q xp) * d.D ^ (m + 1) := by
        intro x
        rw [Nat.mul_add, Nat.mul_add]
        have h0 : S * (d.p0Num q x * d.adaptPeak m false x) ≤
                  d.p0Num q x * ((m * g + h false x) * d.D ^ m) := by
          rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih false x)
        have h1 : S * (d.p1Num q x * d.adaptPeak m true x) ≤
                  d.p1Num q x * ((m * g + h true x) * d.D ^ m) := by
          rw [← assoc2, Nat.mul_comm S, assoc2]; exact Nat.mul_le_mul_left _ (ih true x)
        apply Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h0 h1) _)
        rw [← assoc2 S, ← assoc2 (d.p0Num q x), ← assoc2 (d.p1Num q x),
          ← dist2, ← dist2, Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          ← dist2 (d.p0Num q x) (d.p1Num q x), hD q x,
          Nat.add_comm (d.D * (m * g)), ← Nat.add_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_right (d.D ^ m) (Nat.add_le_add_right (hrow q xp x) _))
        rw [← Nat.mul_add, Nat.pow_succ, Nat.succ_mul]
        have hsum : (g + h q xp) + m * g = (m * g + g) + h q xp := by
          rw [Nat.add_comm (g + h q xp), ← Nat.add_assoc]
        rw [hsum, Nat.mul_comm d.D, assoc2 _ d.D, Nat.mul_comm d.D (d.D ^ m)]
        exact Nat.le_refl _
      exact max_le_of (hbranch false) (hbranch true)
  exact Nat.le_trans (haux n q xp)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hbd q xp) _))

/-! ### Theorem 4: Single 6-Sided Die Tier 3 Breaks `W = 3` Even Against an Adaptive Adversary! -/

private def die6NomPot (q xp : Bool) : Nat :=
  match q, xp with
  | false, false => 54
  | false, true  => 0
  | true,  false => 12
  | true,  true  => 84

private def die6AdaptPot (q xp : Bool) : Nat :=
  match q, xp with
  | false, false => 56
  | false, true  => 0
  | true,  false => 8
  | true,  true  => 64

/-- **Theorem 4 (`tier3_die6_nominal_and_adaptive_break_3`)**:
    For the explicit 4-table single-die Tier 3 joint Moore controller (`die6Dist`, `D = 6`),
    for EVERY initial state `(q, xp)` and EVERY horizon `n`:
    - Nominal expected cost **`E ≤ 67/27 ≈ 2.4815`** (`27 * nomMass ≤ (67n + 84) * 12^n`), AND
    - Adaptive worst-case **`W_adapt ≤ 59/21 ≈ 2.8095 < 3`** (`21 * adaptPeak ≤ (59n + 64) * 6^n`)
      — shattering `W = 3` even against an adversary that sees internal memory `q`! -/
theorem tier3_die6_nominal_and_adaptive_break_3 (n : Nat) (q xp : Bool) :
    27 * die6Dist.nomMass n q xp ≤ (n * 67 + 84) * 12 ^ n ∧
    21 * die6Dist.adaptPeak n q xp ≤ (n * 59 + 64) * 6 ^ n := by
  have hD : ∀ q' x', die6Dist.p0Num q' x' + die6Dist.p1Num q' x' = die6Dist.D := by
    intro q' x'; cases q' <;> cases x' <;> decide
  refine ⟨?_, ?_⟩
  · exact nom_bellman_induction die6Dist 27 67 84 die6NomPot hD
      (by intro q' xp'; cases q' <;> cases xp' <;> decide)
      (by intro q' xp'; cases q' <;> cases xp' <;> decide)
      n q xp
  · exact adapt_bellman_induction die6Dist 21 59 64 die6AdaptPot hD
      (by intro q' xp'; cases q' <;> cases xp' <;> decide)
      (by intro q' xp' x'; cases q' <;> cases xp' <;> cases x' <;> decide)
      n q xp

/-! ### Theorem 5: 5-Table Near-`2√3 - 1` Tier 3 Nominal Bound (`E ≤ 1477/600 ≈ 2.4617`) -/

private def nearSqrt3NomPot (q xp : Bool) : Nat :=
  match q, xp with
  | false, false => 1120
  | false, true  => 0
  | true,  false => 100
  | true,  true  => 1700

/-- **Theorem 5 (`tier3_near_sqrt3_nominal_bound`)**:
    For the 5-table near-`2√3 - 1` Tier 3 controller (`nearSqrt3Dist`, `D = 30`),
    for EVERY initial state `(q, xp)` and EVERY horizon `n`:
    `E ≤ 1477/600 ≈ 2.4617` (`600 * nomMass ≤ (1477n + 1700) * 60^n`). -/
theorem tier3_near_sqrt3_nominal_bound (n : Nat) (q xp : Bool) :
    600 * nearSqrt3Dist.nomMass n q xp ≤ (n * 1477 + 1700) * 60 ^ n := by
  exact nom_bellman_induction nearSqrt3Dist 600 1477 1700 nearSqrt3NomPot
    (by intro q' x'; cases q' <;> cases x' <;> decide)
    (by intro q' xp'; cases q' <;> cases xp' <;> decide)
    (by intro q' xp'; cases q' <;> cases xp' <;> decide)
    n q xp

/-! ### Theorem 6: Exact 2-Piece Convex Belief Potential (`W_obliv ≤ 557/225 ≈ 2.4756 << 3`) -/

/-- Shifted non-negative 2-piece convex belief potential `H(xp, num, bar)` (scaled by `225`):
    - `xp = false`: `max (660 * bar) (298 * bar + 202 * num)`
    - `xp = true` : `60 * bar + 720 * num`
    Always satisfies `H(xp, num, bar) ≤ 720 * (num + bar)` in pure `Nat`! -/
private def beliefPot (xp : Bool) (num bar : Nat) : Nat :=
  match xp with
  | false => max (660 * bar) (298 * bar + 202 * num)
  | true  => 60 * bar + 720 * num

/-- Linear dominance helper: if `a * bar + b * num ≤ c * bar + d * num` holds at endpoints (`a ≤ c ∧ b ≤ d`),
    it holds for ALL `num, bar : Nat`! -/
private theorem affine_le {a b c d : Nat} (h0 : a ≤ c) (h1 : b ≤ d) (num bar : Nat) :
    a * bar + b * num ≤ c * bar + d * num :=
  Nat.add_le_add (Nat.mul_le_mul_right bar h0) (Nat.mul_le_mul_right num h1)

private theorem beliefPot_le_720 (xp : Bool) (num bar : Nat) :
    beliefPot xp num bar ≤ 720 * (num + bar) := by
  rw [Nat.add_comm num bar, Nat.mul_add]
  cases xp with
  | false =>
    rw [beliefPot]
    apply max_le_of
    · exact Nat.le_trans (Nat.mul_le_mul_right bar (by decide : 660 ≤ 720)) (Nat.le_add_right _ _)
    · exact affine_le (by decide) (by decide) num bar
  | true =>
    rw [beliefPot]
    exact affine_le (by decide) (by decide) num bar

/-- Exact single-step Bellman row inequality for `nearSqrt3Dist` at EVERY belief `(num, bar)`
    and EVERY `(xp, x)` with bound `g = 557 / 225 ≈ 2.4756` (zero slack errors!). -/
private theorem nearSqrt3_belief_bellman (xp x : Bool) (num bar : Nat) :
    225 * (bar * nearSqrt3Dist.stepCostNum false xp x + num * nearSqrt3Dist.stepCostNum true xp x) +
    beliefPot x
      (bar * nearSqrt3Dist.p1Num false x + num * nearSqrt3Dist.p1Num true x)
      (bar * nearSqrt3Dist.p0Num false x + num * nearSqrt3Dist.p0Num true x)
    ≤ 557 * (30 * (num + bar)) + 30 * beliefPot xp num bar := by
  -- Evaluate concrete `nearSqrt3Dist` constants for each of the 4 `(xp, x)` pairs!
  -- Notice `nearSqrt3Dist`:
  --   p1Num = [[19, 0], [19, 12]], p0Num = [[11, 30], [11, 18]]
  --   stepCostNum(xp=false) = [[130, 106], [42, 58]]
  --   stepCostNum(xp=true)  = [[50, 74], [138, 122]]
  cases xp <;> cases x
  · -- (xp = false, x = false): LHS_L and LHS_R both dominated by RHS_L (660 * bar)!
    change 225 * (bar * 130 + num * 42) +
           max (660 * (bar * 11 + num * 11))
               (298 * (bar * 11 + num * 11) + 202 * (bar * 19 + num * 19)) ≤
           557 * (30 * (num + bar)) + 30 * max (660 * bar) (298 * bar + 202 * num)
    rw [add_max_l]
    apply max_le_of
    · apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (le_max_l _ _)) _)
      have hL : 225 * (bar * 130 + num * 42) + 660 * (bar * 11 + num * 11) =
                36510 * bar + 16710 * num := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          Nat.mul_comm bar 130, Nat.mul_comm bar 11, Nat.mul_comm num 42, Nat.mul_comm num 11,
          ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← dist2, ← dist2]
      have hR : 557 * (30 * (num + bar)) + 30 * (660 * bar) = 36510 * bar + 16710 * num := by
        rw [Nat.add_comm num bar, Nat.mul_add, Nat.mul_add,
          ← assoc2, ← assoc2, ← assoc2, Nat.add_comm (557 * 30 * bar),
          Nat.add_assoc, ← dist2, Nat.add_comm]
      rw [hL, hR]; exact Nat.le_refl _
    · apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (le_max_l _ _)) _)
      have hL : 225 * (bar * 130 + num * 42) +
                (298 * (bar * 11 + num * 11) + 202 * (bar * 19 + num * 19)) =
                36366 * bar + 16566 * num := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm bar 130, Nat.mul_comm bar 11, Nat.mul_comm bar 19,
          Nat.mul_comm num 42, Nat.mul_comm num 11, Nat.mul_comm num 19,
          ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2,
          Nat.add_add_add_comm (298 * 11 * bar), Nat.add_add_add_comm (225 * 130 * bar),
          ← dist2, ← dist2, ← dist2, ← dist2]
      have hR : 557 * (30 * (num + bar)) + 30 * (660 * bar) = 36510 * bar + 16710 * num := by
        rw [Nat.add_comm num bar, Nat.mul_add, Nat.mul_add,
          ← assoc2, ← assoc2, ← assoc2, Nat.add_comm (557 * 30 * bar),
          Nat.add_assoc, ← dist2, Nat.add_comm]
      rw [hL, hR]; exact affine_le (by decide) (by decide) num bar
  · -- (xp = false, x = true): LHS (H1) dominated by RHS_R (298 * bar + 202 * num)!
    change 225 * (bar * 106 + num * 58) +
           (60 * (bar * 30 + num * 18) + 720 * (bar * 0 + num * 12)) ≤
           557 * (30 * (num + bar)) + 30 * max (660 * bar) (298 * bar + 202 * num)
    apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (le_max_r _ _)) _)
    have hL : 225 * (bar * 106 + num * 58) +
              (60 * (bar * 30 + num * 18) + 720 * (bar * 0 + num * 12)) =
              25650 * bar + 22770 * num := by
      rw [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm bar 106, Nat.mul_comm bar 30,
        Nat.mul_comm num 58, Nat.mul_comm num 18, Nat.mul_comm num 12,
        ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2,
        Nat.add_assoc (60 * 30 * bar), Nat.add_add_add_comm (225 * 106 * bar),
        ← dist2, ← dist2, ← dist2]
    have hR : 557 * (30 * (num + bar)) + 30 * (298 * bar + 202 * num) =
              25650 * bar + 22770 * num := by
      rw [Nat.add_comm num bar, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        ← assoc2, ← assoc2, ← assoc2, ← assoc2, Nat.add_add_add_comm, ← dist2, ← dist2]
    rw [hL, hR]; exact Nat.le_refl _
  · -- (xp = true, x = false): LHS_L and LHS_R both dominated by RHS (H1 = 60*bar + 720*num)!
    change 225 * (bar * 50 + num * 138) +
           max (660 * (bar * 11 + num * 11))
               (298 * (bar * 11 + num * 11) + 202 * (bar * 19 + num * 19)) ≤
           557 * (30 * (num + bar)) + 30 * (60 * bar + 720 * num)
    have hR : 557 * (30 * (num + bar)) + 30 * (60 * bar + 720 * num) =
              18510 * bar + 38310 * num := by
      rw [Nat.add_comm num bar, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        ← assoc2, ← assoc2, ← assoc2, ← assoc2, Nat.add_add_add_comm, ← dist2, ← dist2]
    rw [add_max_l, hR]
    apply max_le_of
    · have hL : 225 * (bar * 50 + num * 138) + 660 * (bar * 11 + num * 11) =
                18510 * bar + 38310 * num := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm,
          Nat.mul_comm bar 50, Nat.mul_comm bar 11, Nat.mul_comm num 138, Nat.mul_comm num 11,
          ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← dist2, ← dist2]
      rw [hL]; exact Nat.le_refl _
    · have hL : 225 * (bar * 50 + num * 138) +
                (298 * (bar * 11 + num * 11) + 202 * (bar * 19 + num * 19)) =
                18366 * bar + 38166 * num := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm bar 50, Nat.mul_comm bar 11, Nat.mul_comm bar 19,
          Nat.mul_comm num 138, Nat.mul_comm num 11, Nat.mul_comm num 19,
          ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2,
          Nat.add_add_add_comm (298 * 11 * bar), Nat.add_add_add_comm (225 * 50 * bar),
          ← dist2, ← dist2, ← dist2, ← dist2]
      rw [hL]; exact affine_le (by decide) (by decide) num bar
  · -- (xp = true, x = true): LHS (H1) dominated by RHS (H1)!
    change 225 * (bar * 74 + num * 122) +
           (60 * (bar * 30 + num * 18) + 720 * (bar * 0 + num * 12)) ≤
           557 * (30 * (num + bar)) + 30 * (60 * bar + 720 * num)
    have hL : 225 * (bar * 74 + num * 122) +
              (60 * (bar * 30 + num * 18) + 720 * (bar * 0 + num * 12)) =
              18450 * bar + 37170 * num := by
      rw [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm bar 74, Nat.mul_comm bar 30,
        Nat.mul_comm num 122, Nat.mul_comm num 18, Nat.mul_comm num 12,
        ← assoc2, ← assoc2, ← assoc2, ← assoc2, ← assoc2,
        Nat.add_assoc (60 * 30 * bar), Nat.add_add_add_comm (225 * 74 * bar),
        ← dist2, ← dist2, ← dist2]
    have hR : 557 * (30 * (num + bar)) + 30 * (60 * bar + 720 * num) =
              18510 * bar + 38310 * num := by
      rw [Nat.add_comm num bar, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        ← assoc2, ← assoc2, ← assoc2, ← assoc2, Nat.add_add_add_comm, ← dist2, ← dist2]
    rw [hL, hR]; exact affine_le (by decide) (by decide) num bar

private theorem nearSqrt3_obliv_ind (xs : List Bool) (num bar : Nat) (xp : Bool) :
    225 * nearSqrt3Dist.oblivCost num bar xp xs ≤
    (xs.length * 557 * (num + bar) + beliefPot xp num bar) * 30 ^ xs.length := by
  induction xs generalizing num bar xp with
  | nil =>
    rw [JointDist.oblivCost, Nat.mul_zero]
    exact Nat.zero_le _
  | cons x xs ih =>
    rw [JointDist.oblivCost, Nat.mul_add]
    let num' := bar * nearSqrt3Dist.p1Num false x + num * nearSqrt3Dist.p1Num true x
    let bar' := bar * nearSqrt3Dist.p0Num false x + num * nearSqrt3Dist.p0Num true x
    have hsum' : num' + bar' = 30 * (num + bar) := by
      have hD : ∀ q', nearSqrt3Dist.p1Num q' x + nearSqrt3Dist.p0Num q' x = 30 := by
        intro q'; cases q' <;> cases x <;> decide
      change (bar * nearSqrt3Dist.p1Num false x + num * nearSqrt3Dist.p1Num true x) +
             (bar * nearSqrt3Dist.p0Num false x + num * nearSqrt3Dist.p0Num true x) = _
      rw [Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, hD false, hD true,
        ← dist2, Nat.add_comm bar num, Nat.mul_comm]
    have hih := ih num' bar' x
    have h1 := Nat.add_le_add_left hih
      (225 * ((bar * nearSqrt3Dist.stepCostNum false xp x + num * nearSqrt3Dist.stepCostNum true xp x) * 30 ^ xs.length))
    apply Nat.le_trans h1
    rw [← assoc2 225, ← dist2, hsum', Nat.add_comm (xs.length * 557 * (30 * (num + bar))),
      ← Nat.add_assoc]
    have hbell := nearSqrt3_belief_bellman xp x num bar
    apply Nat.le_trans (Nat.mul_le_mul_right (30 ^ xs.length) (Nat.add_le_add_right hbell _))
    rw [List.length_cons, Nat.pow_succ, Nat.succ_mul xs.length 557]
    have hrearr :
        557 * (30 * (num + bar)) + 30 * beliefPot xp num bar +
          xs.length * 557 * (30 * (num + bar)) =
        ((xs.length * 557 + 557) * (num + bar) + beliefPot xp num bar) * 30 := by
      rw [dist2 ((xs.length * 557 + 557) * (num + bar)) (beliefPot xp num bar) 30,
        dist2 (xs.length * 557) 557 (num + bar),
        dist2 (xs.length * 557 * (num + bar)) (557 * (num + bar)) 30,
        Nat.add_comm (557 * (30 * (num + bar))) (30 * beliefPot xp num bar),
        Nat.add_assoc (30 * beliefPot xp num bar),
        Nat.add_comm (30 * beliefPot xp num bar),
        Nat.add_comm (557 * (30 * (num + bar))),
        Nat.mul_comm 30 (beliefPot xp num bar),
        Nat.mul_comm 30 (num + bar),
        ← assoc2 557 (num + bar) 30,
        ← assoc2 (xs.length * 557) (num + bar) 30]
    rw [hrearr, assoc2 _ 30, Nat.mul_comm 30 (30 ^ xs.length)]
    exact Nat.le_refl _

/-- **Theorem 6 (`tier3_near_sqrt3_oblivious_w_breaks_3`)**:
    For the explicit 5-table Tier 3 joint Moore controller (`nearSqrt3Dist`, `D = 30`),
    for **EVERY pure initial state `(q, xp)`** and **EVERY oblivious input sequence `xs : List Bool`**
    of **EVERY length `n`**:
    $$W_{\text{obliv}} \;\le\; \frac{557}{225} \;\approx\; 2.4756 \;\ll\; 3$$
    (`225 * oblivCost xs ≤ (557 * |xs| + 720) * 30 ^ |xs|`) — breaking the `W = 3` barrier
    and landing within `0.0115` of the `2√3 - 1 ≈ 2.4641` equalizer frontier! -/
theorem tier3_near_sqrt3_oblivious_w_breaks_3 (q xp : Bool) (xs : List Bool) :
    225 * nearSqrt3Dist.oblivCost (if q then 1 else 0) (if q then 0 else 1) xp xs ≤
    (xs.length * 557 + 720) * 30 ^ xs.length := by
  have h1 := nearSqrt3_obliv_ind xs (if q then 1 else 0) (if q then 0 else 1) xp
  have hsum : (if q then 1 else 0) + (if q then 0 else 1) = 1 := by cases q <;> rfl
  have hpot := beliefPot_le_720 xp (if q then 1 else 0) (if q then 0 else 1)
  rw [hsum, Nat.mul_one] at h1 hpot
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.add_le_add_left hpot _))

end Track1RandomPareto
