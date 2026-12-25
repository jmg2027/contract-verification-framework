import Track1RandomPareto

/-!
# Track 1 · Tier 3 Global Oblivious Lower Bound Engine (0 Axioms)

Provides the complete **zero-axiom** soundness engine for exact integer-scaled
**Affine Arithmetic (AA) + 64-Vertex Lagrangian Dual** 4D Branch-and-Bound certificates
over `Track1RandomPareto.JointDist` (all 64 pure 1-bit Moore tables, and equivalently
all 144 tables including the universal route).

## Mathematical Reduction (63D Simplex `Δ^63` → 4D Transition Cube `[0, 1]^4`)
1. Every `JointDist d` (`0 < d.D`, `weightSum d.tables = d.D`) induces 4 transition probabilities
   `p_{q,x} = d.p1Num q x / d.D ∈ [0, 1]` and 4 readout probabilities `z_{q,x} = d.zNum q x / d.D`.
2. Along each of the 6 canonical test cycles
   `Σ₆ = {0*, 1*, (01)*, (001)*, (011)*, (0011)*}` (the 5 Sturmian cycles of length ≤ 3
   plus Jenkinson's first non-Sturmian cycle `0011`), the steady-state belief `y*` depends ONLY
   on `p = (p00, p01, p10, p11)`, and the cycle cost is **linear in `z`** with exact paired
   sum `A_{0,x}(p) + A_{1,x}(p) = S_x` (constant independent of `p`).
3. Adding and subtracting `∑ μ_k p_k(d)` splits any convex combination `∑ λ_σ C_σ(d)` into
   `K + ∑_{(w, t) ∈ d.tables} (w / D) · M_t(p(d))`, where each pure Moore table `t` has a
   single Affine Form `M_t(p)` whose linear error terms `μ_k r_k` and `(z_{1,x}(t)-z_{0,x}(t))·a_{1,x}.e_k`
   cancel inside `|·|`, and all 64 tables collapse to 20 grouped checks.
4. Two exact `ℤ₂` symmetries (`flipState`, `flipInput`) preserve `Σ₆` and reduce `[0, 1]^4`
   by 4× to the fundamental domain `s0 ≤ s1 ∧ s0 + s1 ≤ 2·D`.

All public theorems depend on **0 axioms** on both Lean 4.16.0 and Lean 4.33.1.
-/

set_option autoImplicit false

namespace Track1RandomLowerBound

open Track1RandomPareto

/-! ## Section 1: Constructive Zero-Axiom `Nat` & Signed Integer (`Z := Nat × Nat`) Engine -/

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

private theorem lt_of_add_lt_add_r {a b c : Nat} (h : a + c < b + c) : a < b := by
  have h1 : (a + 1) + c ≤ b + c := by rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]; exact h
  exact le_of_add_le_add_r h1

private theorem mul_pos2 {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' => rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le hb (Nat.le_add_left b (a' * b))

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

private theorem sub_add_eq {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero b h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => rw [Nat.zero_sub]
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_of_succ_le_succ h)

private theorem len_append2 {α : Type} : ∀ (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => by dsimp; rw [Nat.zero_add]
  | _ :: xs, b => by dsimp; rw [len_append2 xs b, Nat.add_assoc, Nat.add_comm b.length 1, ← Nat.add_assoc]

private theorem len_map2 {α β : Type} (f : α → β) : ∀ (a : List α), (a.map f).length = a.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (len_map2 f xs)

private theorem pow_add2 (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, assoc2]

private theorem pow_pos2 {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [Nat.pow_succ]; exact mul_pos2 ih ha

/-- Signed integer as difference pair `(pos, neg)` representing `pos - neg` (0-axiom!). -/
abbrev Z := Nat × Nat

def zOfNat (n : Nat) : Z := (n, 0)
def zEq (x y : Z) : Prop := x.1 + y.2 = y.1 + x.2
def zLe (x y : Z) : Prop := x.1 + y.2 ≤ y.1 + x.2
def zLt (x y : Z) : Prop := x.1 + y.2 < y.1 + x.2
def zAdd (x y : Z) : Z := (x.1 + y.1, x.2 + y.2)
def zNeg (x : Z) : Z := (x.2, x.1)
def zSub (x y : Z) : Z := (x.1 + y.2, x.2 + y.1)
def zMul (x y : Z) : Z := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Sign-free absolute-value bound `|x| ≤ b`, defined purely as `-b ≤ x ∧ x ≤ b`. -/
def zAbsLe (x b : Z) : Prop := zLe (zNeg b) x ∧ zLe x b

private theorem zEq_refl (x : Z) : zEq x x := rfl
private theorem zEq_symm {x y : Z} (h : zEq x y) : zEq y x := h.symm
private theorem zEq_trans {x y z : Z} (h1 : zEq x y) (h2 : zEq y z) : zEq x z := by
  apply eq_of_add_eq_add_r (c := y.1 + y.2)
  have h1' : x.1 + y.2 + (y.1 + z.2) = y.1 + x.2 + (y.1 + z.2) := congrArg (· + (y.1 + z.2)) h1
  have h2' : (y.1 + z.2) + (x.2 + y.1) = (z.1 + y.2) + (x.2 + y.1) := congrArg (· + (x.2 + y.1)) h2
  calc x.1 + z.2 + (y.1 + y.2)
      = x.1 + y.2 + (y.1 + z.2) := by
          rw [Nat.add_assoc x.1 z.2, Nat.add_comm z.2 (y.1 + y.2), Nat.add_comm y.1 y.2,
              Nat.add_assoc y.2 y.1 z.2, ← Nat.add_assoc x.1 y.2]
    _ = y.1 + x.2 + (y.1 + z.2) := h1'
    _ = (y.1 + z.2) + (x.2 + y.1) := by rw [Nat.add_comm (y.1 + x.2), Nat.add_comm y.1 x.2]
    _ = (z.1 + y.2) + (x.2 + y.1) := h2'
    _ = z.1 + x.2 + (y.1 + y.2) := by
          rw [Nat.add_assoc z.1 y.2, Nat.add_comm y.2 (x.2 + y.1), Nat.add_assoc x.2 y.1 y.2,
              ← Nat.add_assoc z.1 x.2]

private theorem zLe_refl (x : Z) : zLe x x := Nat.le_refl _
private theorem zLe_of_zEq {x y : Z} (h : zEq x y) : zLe x y := by rw [zLe, h]; exact Nat.le_refl _
private theorem zLe_trans {x y z : Z} (h1 : zLe x y) (h2 : zLe y z) : zLe x z := by
  apply le_of_add_le_add_r (c := y.1 + y.2)
  have h12 : (x.1 + y.2) + (y.1 + z.2) ≤ (y.1 + x.2) + (z.1 + y.2) := Nat.add_le_add h1 h2
  have hl : x.1 + z.2 + (y.1 + y.2) = (x.1 + y.2) + (y.1 + z.2) := by
    rw [Nat.add_assoc x.1 z.2, Nat.add_comm z.2 (y.1 + y.2), Nat.add_comm y.1 y.2,
        Nat.add_assoc y.2 y.1 z.2, ← Nat.add_assoc x.1 y.2]
  have hr : (y.1 + x.2) + (z.1 + y.2) = z.1 + x.2 + (y.1 + y.2) := by
    rw [Nat.add_comm (y.1 + x.2) (z.1 + y.2), Nat.add_assoc z.1 y.2,
        Nat.add_comm y.2 (y.1 + x.2), Nat.add_comm y.1 x.2, Nat.add_assoc x.2 y.1 y.2,
        ← Nat.add_assoc z.1 x.2]
  rw [hl, ← hr]; exact h12

private theorem zLe_of_zLt {x y : Z} (h : zLt x y) : zLe x y := Nat.le_of_lt h

private theorem zLe_congr {x x' y y' : Z} (hx : zEq x x') (hy : zEq y y') (h : zLe x y) : zLe x' y' :=
  zLe_trans (zLe_of_zEq (zEq_symm hx)) (zLe_trans h (zLe_of_zEq hy))

private theorem zLt_congr {x x' y y' : Z} (hx : zEq x x') (hy : zEq y y') (h : zLt x y) : zLt x' y' := by
  have h1 : zLe (zAdd x (1, 0)) y := by
    dsimp [zLe, zAdd]; rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 y.2, ← Nat.add_assoc]; exact h
  have hx1 : zEq (zAdd x (1, 0)) (zAdd x' (1, 0)) := by
    dsimp [zEq, zAdd]; rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc x.1 1, Nat.add_comm 1 x'.2,
      ← Nat.add_assoc x.1 x'.2, hx, Nat.add_assoc x'.1 x.2, Nat.add_comm x.2 1, ← Nat.add_assoc]
  have h2 := zLe_congr hx1 hy h1
  dsimp [zLe, zAdd] at h2
  rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 y'.2, ← Nat.add_assoc] at h2
  exact h2

private theorem zAdd_comm (x y : Z) : zEq (zAdd x y) (zAdd y x) := by
  dsimp [zEq, zAdd]; rw [Nat.add_comm x.1 y.1, Nat.add_comm x.2 y.2]

private theorem zAdd_assoc (x y z : Z) : zEq (zAdd (zAdd x y) z) (zAdd x (zAdd y z)) := by
  dsimp [zEq, zAdd]; rw [Nat.add_assoc x.1 y.1 z.1, Nat.add_assoc x.2 y.2 z.2]

private theorem zAdd_zero_r (x : Z) : zEq (zAdd x (0, 0)) x := rfl

private theorem zAdd_zero_l (x : Z) : zEq (zAdd (0, 0) x) x := by
  dsimp [zEq, zAdd]; rw [Nat.zero_add, Nat.zero_add]

private theorem zAdd_congr {x x' y y' : Z} (hx : zEq x x') (hy : zEq y y') :
    zEq (zAdd x y) (zAdd x' y') := by
  dsimp [zEq, zAdd]
  rw [Nat.add_add_add_comm x.1 y.1 x'.2 y'.2, hx, hy, Nat.add_add_add_comm x'.1 x.2 y'.1 y.2]

private theorem zNeg_congr {x x' : Z} (hx : zEq x x') : zEq (zNeg x) (zNeg x') := by
  dsimp [zEq, zNeg]; rw [Nat.add_comm x.2 x'.1, Nat.add_comm x'.2 x.1]; exact hx.symm

private theorem zSub_congr {x x' y y' : Z} (hx : zEq x x') (hy : zEq y y') :
    zEq (zSub x y) (zSub x' y') := zAdd_congr hx (zNeg_congr hy)

private theorem zSub_self (x : Z) : zEq (zSub x x) (0, 0) := by
  dsimp [zEq, zSub]; rw [Nat.zero_add, Nat.add_comm]

private theorem zNeg_neg (x : Z) : zEq (zNeg (zNeg x)) x := rfl

private theorem zLe_neg {x y : Z} (h : zLe x y) : zLe (zNeg y) (zNeg x) := by
  dsimp [zLe, zNeg]; rw [Nat.add_comm y.2 x.1, Nat.add_comm x.2 y.1]; exact h

private theorem zLe_add {x1 x2 y1 y2 : Z} (hx : zLe x1 x2) (hy : zLe y1 y2) :
    zLe (zAdd x1 y1) (zAdd x2 y2) := by
  dsimp [zLe, zAdd]
  rw [Nat.add_add_add_comm x1.1 y1.1 x2.2 y2.2, Nat.add_add_add_comm x2.1 y2.1 x1.2 y1.2]
  exact Nat.add_le_add hx hy

private theorem zLe_add_cancel_r {x y c : Z} (h : zLe (zAdd x c) (zAdd y c)) : zLe x y := by
  dsimp [zLe, zAdd] at h
  rw [Nat.add_add_add_comm x.1 c.1 y.2 c.2, Nat.add_add_add_comm y.1 c.1 x.2 c.2] at h
  exact le_of_add_le_add_r h

private theorem zLe_iff_sub_nonneg {x y : Z} (h : zLe (0, 0) (zSub y x)) : zLe x y := by
  dsimp [zLe, zSub] at h; rw [Nat.zero_add, Nat.add_comm y.2 x.1] at h; exact h

private theorem zSub_nonneg_of_le {x y : Z} (h : zLe x y) : zLe (0, 0) (zSub y x) := by
  dsimp [zLe, zSub]; rw [Nat.zero_add, Nat.add_comm y.2 x.1]; exact h

private theorem zMul_comm (x y : Z) : zEq (zMul x y) (zMul y x) := by
  dsimp [zEq, zMul]
  rw [Nat.mul_comm x.1 y.1, Nat.mul_comm x.2 y.2, Nat.mul_comm x.1 y.2, Nat.mul_comm x.2 y.1,
      Nat.add_comm (y.2 * x.1) (y.1 * x.2)]

private theorem zMul_add (x y z : Z) : zEq (zMul x (zAdd y z)) (zAdd (zMul x y) (zMul x z)) := by
  dsimp [zEq, zMul, zAdd]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.add_add_add_comm (x.1 * y.1) (x.1 * z.1) (x.2 * y.2) (x.2 * z.2),
      Nat.add_add_add_comm (x.1 * y.2) (x.1 * z.2) (x.2 * y.1) (x.2 * z.1)]

private theorem zAdd_mul (x y z : Z) : zEq (zMul (zAdd x y) z) (zAdd (zMul x z) (zMul y z)) := by
  dsimp [zEq, zMul, zAdd]
  rw [dist2, dist2, dist2, dist2,
      Nat.add_add_add_comm (x.1 * z.1) (y.1 * z.1) (x.2 * z.2) (y.2 * z.2),
      Nat.add_add_add_comm (x.1 * z.2) (y.1 * z.2) (x.2 * z.1) (y.2 * z.1)]

private theorem zMul_neg_r (x y : Z) : zEq (zMul x (zNeg y)) (zNeg (zMul x y)) := by
  dsimp [zEq, zMul, zNeg]

private theorem zMul_neg_l (x y : Z) : zEq (zMul (zNeg x) y) (zNeg (zMul x y)) := by
  dsimp [zEq, zMul, zNeg]
  rw [Nat.add_comm (x.2 * y.1), Nat.add_comm (x.2 * y.2)]

private theorem zMul_assoc (x y z : Z) : zEq (zMul (zMul x y) z) (zMul x (zMul y z)) := by
  dsimp [zEq, zMul]
  rw [dist2, dist2, dist2, dist2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      assoc2, assoc2, assoc2, assoc2, assoc2, assoc2, assoc2, assoc2]
  -- Both sides have the exact same 8 products; pair them via add_comm/add_assoc
  have hL : (x.1 * (y.1 * z.1) + x.2 * (y.2 * z.1)) + (x.1 * (y.2 * z.2) + x.2 * (y.1 * z.2)) =
            (x.1 * (y.1 * z.1) + x.1 * (y.2 * z.2)) + (x.2 * (y.1 * z.2) + x.2 * (y.2 * z.1)) := by
    rw [Nat.add_add_add_comm (x.1 * (y.1 * z.1)) (x.2 * (y.2 * z.1)) (x.1 * (y.2 * z.2)) (x.2 * (y.1 * z.2)),
        Nat.add_comm (x.2 * (y.2 * z.1)) (x.2 * (y.1 * z.2))]
  have hR : (x.1 * (y.1 * z.2) + x.2 * (y.2 * z.2)) + (x.1 * (y.2 * z.1) + x.2 * (y.1 * z.1)) =
            (x.1 * (y.1 * z.2) + x.1 * (y.2 * z.1)) + (x.2 * (y.1 * z.1) + x.2 * (y.2 * z.2)) := by
    rw [Nat.add_add_add_comm (x.1 * (y.1 * z.2)) (x.2 * (y.2 * z.2)) (x.1 * (y.2 * z.1)) (x.2 * (y.1 * z.1)),
        Nat.add_comm (x.2 * (y.2 * z.2)) (x.2 * (y.1 * z.1))]
  rw [hL, hR]

private theorem zMul_congr_r {x y y' : Z} (hy : zEq y y') : zEq (zMul x y) (zMul x y') := by
  dsimp [zEq, zMul]
  have h1 : x.1 * (y.1 + y'.2) = x.1 * (y'.1 + y.2) := congrArg (x.1 * ·) hy
  have h2 : x.2 * (y'.1 + y.2) = x.2 * (y.1 + y'.2) := congrArg (x.2 * ·) hy.symm
  rw [Nat.mul_add, Nat.mul_add] at h1 h2
  have h12 : (x.1 * y.1 + x.1 * y'.2) + (x.2 * y'.1 + x.2 * y.2) =
             (x.1 * y'.1 + x.1 * y.2) + (x.2 * y.1 + x.2 * y'.2) := by
    rw [h1, h2]
  have hl : (x.1 * y.1 + x.2 * y.2) + (x.1 * y'.2 + x.2 * y'.1) =
            (x.1 * y.1 + x.1 * y'.2) + (x.2 * y'.1 + x.2 * y.2) := by
    rw [Nat.add_add_add_comm (x.1 * y.1) (x.2 * y.2) (x.1 * y'.2) (x.2 * y'.1),
        Nat.add_comm (x.2 * y.2) (x.2 * y'.1)]
  have hr : (x.1 * y'.1 + x.2 * y'.2) + (x.1 * y.2 + x.2 * y.1) =
            (x.1 * y'.1 + x.1 * y.2) + (x.2 * y.1 + x.2 * y'.2) := by
    rw [Nat.add_add_add_comm (x.1 * y'.1) (x.2 * y'.2) (x.1 * y.2) (x.2 * y.1),
        Nat.add_comm (x.2 * y'.2) (x.2 * y.1)]
  rw [hl, hr]; exact h12

private theorem zMul_congr {x x' y y' : Z} (hx : zEq x x') (hy : zEq y y') :
    zEq (zMul x y) (zMul x' y') :=
  zEq_trans (zMul_congr_r hy)
    (zEq_trans (zMul_comm x y') (zEq_trans (zMul_congr_r hx) (zMul_comm y' x')))

private theorem zMul_le_mul_nonneg {k x y : Z} (hk : zLe (0, 0) k) (hxy : zLe x y) :
    zLe (zMul k x) (zMul k y) := by
  dsimp [zLe] at hk hxy
  rw [Nat.zero_add] at hk
  have hk_sub := sub_add_eq hk
  generalize hd : k.1 - k.2 = d at hk_sub
  have hle : d * (x.1 + y.2) ≤ d * (y.1 + x.2) := Nat.mul_le_mul_left d hxy
  rw [Nat.mul_add, Nat.mul_add] at hle
  have h2 := Nat.add_le_add_right hle (k.2 * (x.1 + y.2) + k.2 * (y.1 + x.2))
  dsimp [zLe, zMul]
  have expand_l :
      (k.1 * x.1 + k.2 * x.2) + (k.1 * y.2 + k.2 * y.1) =
      (d * x.1 + d * y.2) + (k.2 * (x.1 + y.2) + k.2 * (y.1 + x.2)) := by
    rw [← hk_sub, dist2, dist2, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (d * x.1) (k.2 * x.1) (k.2 * x.2),
        Nat.add_assoc (d * y.2) (k.2 * y.2) (k.2 * y.1),
        Nat.add_add_add_comm (d * x.1) _ (d * y.2) _,
        Nat.add_add_add_comm (k.2 * x.1) (k.2 * x.2) (k.2 * y.2) (k.2 * y.1),
        Nat.add_comm (k.2 * x.2) (k.2 * y.1)]
  have expand_r :
      (k.1 * y.1 + k.2 * y.2) + (k.1 * x.2 + k.2 * x.1) =
      (d * y.1 + d * x.2) + (k.2 * (x.1 + y.2) + k.2 * (y.1 + x.2)) := by
    rw [← hk_sub, dist2, dist2, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (d * y.1) (k.2 * y.1) (k.2 * y.2),
        Nat.add_assoc (d * x.2) (k.2 * x.2) (k.2 * x.1),
        Nat.add_add_add_comm (d * y.1) _ (d * x.2) _,
        Nat.add_add_add_comm (k.2 * y.1) (k.2 * y.2) (k.2 * x.2) (k.2 * x.1),
        Nat.add_comm (k.2 * y.1 + k.2 * x.2) (k.2 * y.2 + k.2 * x.1),
        Nat.add_comm (k.2 * y.2) (k.2 * x.1)]
  rw [expand_l, expand_r]; exact h2

private theorem zMul_nonneg {x y : Z} (hx : zLe (0, 0) x) (hy : zLe (0, 0) y) :
    zLe (0, 0) (zMul x y) := by
  have h := zMul_le_mul_nonneg hx hy
  have h0 : zEq (zMul x (0, 0)) (0, 0) := by
    dsimp [zEq, zMul]
  exact zLe_congr h0 (zEq_refl _) h

private theorem zLe_of_mul_pos {k x y : Z} (hk : zLt (0, 0) k) (h : zLe (zMul k x) (zMul k y)) :
    zLe x y := by
  dsimp [zLt] at hk; rw [Nat.zero_add] at hk
  have hk_sub := sub_add_eq (Nat.le_of_lt hk)
  generalize hd : k.1 - k.2 = d at hk_sub
  have hpos : 0 < d := by
    cases d with
    | zero => rw [Nat.zero_add] at hk_sub; rw [hk_sub] at hk; exact False.elim (Nat.lt_irrefl _ hk)
    | succ d' => exact Nat.zero_lt_succ d'
  dsimp [zLe, zMul] at h
  have expand_l :
      (k.1 * x.1 + k.2 * x.2) + (k.1 * y.2 + k.2 * y.1) =
      d * (x.1 + y.2) + (k.2 * (x.1 + y.2) + k.2 * (y.1 + x.2)) := by
    rw [← hk_sub, dist2, dist2, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (d * x.1) (k.2 * x.1) (k.2 * x.2),
        Nat.add_assoc (d * y.2) (k.2 * y.2) (k.2 * y.1),
        Nat.add_add_add_comm (d * x.1) _ (d * y.2) _,
        Nat.add_add_add_comm (k.2 * x.1) (k.2 * x.2) (k.2 * y.2) (k.2 * y.1),
        Nat.add_comm (k.2 * x.2) (k.2 * y.1)]
  have expand_r :
      (k.1 * y.1 + k.2 * y.2) + (k.1 * x.2 + k.2 * x.1) =
      d * (y.1 + x.2) + (k.2 * (x.1 + y.2) + k.2 * (y.1 + x.2)) := by
    rw [← hk_sub, dist2, dist2, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (d * y.1) (k.2 * y.1) (k.2 * y.2),
        Nat.add_assoc (d * x.2) (k.2 * x.2) (k.2 * x.1),
        Nat.add_add_add_comm (d * y.1) _ (d * x.2) _,
        Nat.add_add_add_comm (k.2 * y.1) (k.2 * y.2) (k.2 * x.2) (k.2 * x.1),
        Nat.add_comm (k.2 * y.1 + k.2 * x.2) (k.2 * y.2 + k.2 * x.1),
        Nat.add_comm (k.2 * y.2) (k.2 * x.1)]
  rw [expand_l, expand_r] at h
  exact le_of_mul_le_mul_l hpos (le_of_add_le_add_r h)

private theorem zAbsLe_congr {x x' b b' : Z} (hx : zEq x x') (hb : zEq b b') (h : zAbsLe x b) :
    zAbsLe x' b' :=
  ⟨zLe_congr (zNeg_congr hb) hx h.1, zLe_congr hx hb h.2⟩

private theorem zAbsLe_trans {x b1 b2 : Z} (h : zAbsLe x b1) (hle : zLe b1 b2) : zAbsLe x b2 :=
  ⟨zLe_trans (zLe_neg hle) h.1, zLe_trans h.2 hle⟩

private theorem zAbsLe_nonneg {x b : Z} (h : zAbsLe x b) : zLe (0, 0) b := by
  have h1 := zLe_trans h.1 h.2
  dsimp [zLe, zNeg] at h1
  have h2 : 2 * b.2 ≤ 2 * b.1 := by rw [Nat.two_mul, Nat.two_mul]; exact h1
  dsimp [zLe]; rw [Nat.zero_add]
  exact le_of_mul_le_mul_l (by decide) h2

private theorem zAbsLe_neg {x b : Z} (h : zAbsLe x b) : zAbsLe (zNeg x) b :=
  ⟨zLe_neg h.2, zLe_congr (zEq_refl _) (zNeg_neg b) (zLe_neg h.1)⟩

private theorem zAbsLe_add {x y bx by_ : Z} (hx : zAbsLe x bx) (hy : zAbsLe y by_) :
    zAbsLe (zAdd x y) (zAdd bx by_) :=
  ⟨zLe_add hx.1 hy.1, zLe_add hx.2 hy.2⟩

private theorem zAbsLe_sub {x y bx by_ : Z} (hx : zAbsLe x bx) (hy : zAbsLe y by_) :
    zAbsLe (zSub x y) (zAdd bx by_) :=
  zAbsLe_add hx (zAbsLe_neg hy)

private theorem zAbsLe_mul {x y bx by_ : Z} (hx : zAbsLe x bx) (hy : zAbsLe y by_) :
    zAbsLe (zMul x y) (zMul bx by_) := by
  have h1 := zMul_nonneg (zSub_nonneg_of_le hx.2) (zSub_nonneg_of_le hy.2) -- (bx - x)(by - y) >= 0
  have h2 := zMul_nonneg (zSub_nonneg_of_le hx.1) (zSub_nonneg_of_le hy.1) -- (x + bx)(y + by) >= 0
  have h3 := zMul_nonneg (zSub_nonneg_of_le hx.2) (zSub_nonneg_of_le hy.1) -- (bx - x)(y + by) >= 0
  have h4 := zMul_nonneg (zSub_nonneg_of_le hx.1) (zSub_nonneg_of_le hy.2) -- (x + bx)(by - y) >= 0
  -- Helper: (u1 - u2)(v1 - v2) + (u1 + u2)(v1 + v2) = 2*(u1*v1 + u2*v2)
  have hsum_lo : zLe (0, 0) (zMul (2, 0) (zAdd (zMul bx by_) (zMul x y))) := by
    have h12 := zLe_add h1 h2
    -- Pure Nat expansion directly!
    have heq : zEq (zAdd (zMul (zSub bx x) (zSub by_ y)) (zMul (zSub x (zNeg bx)) (zSub y (zNeg by_))))
                   (zMul (2, 0) (zAdd (zMul bx by_) (zMul x y))) := by
      have e1 : zEq (zMul (zSub bx x) (zSub by_ y))
                    (zAdd (zSub (zMul bx by_) (zMul bx y)) (zSub (zMul x y) (zMul x by_))) := by
        have a := zAdd_mul bx (zNeg x) (zSub by_ y)
        have b := zMul_add bx by_ (zNeg y)
        have c := zMul_add (zNeg x) by_ (zNeg y)
        have d1 : zEq (zMul bx (zNeg y)) (zNeg (zMul bx y)) := zMul_neg_r bx y
        have d2 : zEq (zMul (zNeg x) by_) (zNeg (zMul x by_)) := zMul_neg_l x by_
        have d3 : zEq (zMul (zNeg x) (zNeg y)) (zMul x y) :=
          zEq_trans (zMul_neg_r (zNeg x) y) (zEq_trans (zNeg_congr (zMul_neg_l x y)) (zNeg_neg _))
        exact zEq_trans a (zAdd_congr
          (zEq_trans b (zAdd_congr (zEq_refl _) d1))
          (zEq_trans c (zEq_trans (zAdd_congr d2 d3) (zAdd_comm _ _))))
      have e2 : zEq (zMul (zSub x (zNeg bx)) (zSub y (zNeg by_)))
                    (zAdd (zAdd (zMul bx by_) (zMul bx y)) (zAdd (zMul x y) (zMul x by_))) := by
        have hx' : zEq (zSub x (zNeg bx)) (zAdd bx x) := by
          dsimp [zEq, zSub, zNeg, zAdd]; rw [Nat.add_comm x.1 bx.1, Nat.add_comm x.2 bx.2]
        have hy' : zEq (zSub y (zNeg by_)) (zAdd by_ y) := by
          dsimp [zEq, zSub, zNeg, zAdd]; rw [Nat.add_comm y.1 by_.1, Nat.add_comm y.2 by_.2]
        exact zEq_trans (zMul_congr hx' hy')
          (zEq_trans (zAdd_mul bx x (zAdd by_ y))
            (zAdd_congr (zMul_add bx by_ y) (zEq_trans (zMul_add x by_ y) (zAdd_comm _ _))))
      have e12 := zAdd_congr e1 e2
      -- Now (A - B + (C - D)) + (A + B + (C + D)) = 2*(A + C)
      have cancel (A B C D : Z) :
          zEq (zAdd (zAdd (zSub A B) (zSub C D)) (zAdd (zAdd A B) (zAdd C D)))
              (zMul (2, 0) (zAdd A C)) := by
        dsimp [zEq, zAdd, zSub, zMul]
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
        -- Both sides are sums of A.1, A.1, C.1, C.1, B.1, B.2, D.1, D.2 + neg counterparts!
        -- Prove directly by collecting pairs
        have hpair (u1 u2 v1 v2 : Nat) : (u1 + v2) + (u2 + v1) = (u1 + u2) + (v1 + v2) := by
          rw [Nat.add_add_add_comm u1 v2 u2 v1, Nat.add_comm v2 v1]
        have h1' : ((A.1 + B.2) + (C.1 + D.2)) + ((A.1 + B.1) + (C.1 + D.1)) =
                   ((A.1 + C.1) + (A.1 + C.1)) + ((B.1 + B.2) + (D.1 + D.2)) := by
          rw [Nat.add_add_add_comm (A.1 + B.2) (C.1 + D.2) (A.1 + B.1) (C.1 + D.1),
              hpair A.1 A.1 B.1 B.2, hpair C.1 C.1 D.1 D.2,
              Nat.add_add_add_comm (A.1 + A.1) (B.1 + B.2) (C.1 + C.1) (D.1 + D.2),
              Nat.add_add_add_comm A.1 A.1 C.1 C.1]
        have h2' : ((A.2 + B.1) + (C.2 + D.1)) + ((A.2 + B.2) + (C.2 + D.2)) =
                   ((A.2 + C.2) + (A.2 + C.2)) + ((B.1 + B.2) + (D.1 + D.2)) := by
          rw [Nat.add_add_add_comm (A.2 + B.1) (C.2 + D.1) (A.2 + B.2) (C.2 + D.2),
              Nat.add_add_add_comm A.2 B.1 A.2 B.2, Nat.add_add_add_comm C.2 D.1 C.2 D.2,
              Nat.add_add_add_comm (A.2 + A.2) (B.1 + B.2) (C.2 + C.2) (D.1 + D.2),
              Nat.add_add_add_comm A.2 A.2 C.2 C.2]
        rw [h1', h2']
        rw [Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1)),
            Nat.add_comm ((B.1 + B.2) + (D.1 + D.2)) ((A.2 + C.2) + (A.2 + C.2)),
            ← Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1)),
            Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1))]
      exact zEq_trans e12 (cancel _ _ _ _)
    exact zLe_congr (zEq_refl (0, 0)) heq h12
  have hsum_hi : zLe (0, 0) (zMul (2, 0) (zSub (zMul bx by_) (zMul x y))) := by
    have h34 := zLe_add h3 h4
    have heq : zEq (zAdd (zMul (zSub bx x) (zSub y (zNeg by_))) (zMul (zSub x (zNeg bx)) (zSub by_ y)))
                   (zMul (2, 0) (zSub (zMul bx by_) (zMul x y))) := by
      have hy' : zEq (zSub y (zNeg by_)) (zAdd by_ y) := by
        dsimp [zEq, zSub, zNeg, zAdd]; rw [Nat.add_comm y.1 by_.1, Nat.add_comm y.2 by_.2]
      have hx' : zEq (zSub x (zNeg bx)) (zAdd bx x) := by
        dsimp [zEq, zSub, zNeg, zAdd]; rw [Nat.add_comm x.1 bx.1, Nat.add_comm x.2 bx.2]
      have e3 : zEq (zMul (zSub bx x) (zSub y (zNeg by_)))
                    (zAdd (zAdd (zMul bx by_) (zMul bx y)) (zSub (zNeg (zMul x y)) (zMul x by_))) := by
        refine zEq_trans (zMul_congr (zEq_refl _) hy') (zEq_trans (zAdd_mul bx (zNeg x) (zAdd by_ y)) ?_)
        refine zAdd_congr (zMul_add bx by_ y) (zEq_trans (zMul_add (zNeg x) by_ y) ?_)
        exact zEq_trans (zAdd_congr (zMul_neg_l x by_) (zMul_neg_l x y)) (zAdd_comm _ _)
      have e4 : zEq (zMul (zSub x (zNeg bx)) (zSub by_ y))
                    (zAdd (zSub (zMul bx by_) (zMul bx y)) (zAdd (zNeg (zMul x y)) (zMul x by_))) := by
        refine zEq_trans (zMul_congr hx' (zEq_refl _)) (zEq_trans (zAdd_mul bx x (zSub by_ y)) ?_)
        refine zAdd_congr (zEq_trans (zMul_add bx by_ (zNeg y)) (zAdd_congr (zEq_refl _) (zMul_neg_r bx y))) ?_
        exact zEq_trans (zMul_add x by_ (zNeg y))
          (zEq_trans (zAdd_congr (zEq_refl _) (zMul_neg_r x y)) (zAdd_comm _ _))
      have cancel2 (A B C D : Z) :
          zEq (zAdd (zAdd (zAdd A B) (zSub C D)) (zAdd (zSub A B) (zAdd C D)))
              (zMul (2, 0) (zAdd A C)) := by
        dsimp [zEq, zAdd, zSub, zMul]
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
        have hpair (u1 u2 v1 v2 : Nat) : (u1 + v2) + (u2 + v1) = (u1 + u2) + (v1 + v2) := by
          rw [Nat.add_add_add_comm u1 v2 u2 v1, Nat.add_comm v2 v1]
        have h1' : ((A.1 + B.1) + (C.1 + D.2)) + ((A.1 + B.2) + (C.1 + D.1)) =
                   ((A.1 + C.1) + (A.1 + C.1)) + ((B.1 + B.2) + (D.1 + D.2)) := by
          rw [Nat.add_add_add_comm (A.1 + B.1) (C.1 + D.2) (A.1 + B.2) (C.1 + D.1),
              Nat.add_add_add_comm A.1 B.1 A.1 B.2, hpair C.1 C.1 D.1 D.2,
              Nat.add_add_add_comm (A.1 + A.1) (B.1 + B.2) (C.1 + C.1) (D.1 + D.2),
              Nat.add_add_add_comm A.1 A.1 C.1 C.1]
        have h2' : ((A.2 + B.2) + (C.2 + D.1)) + ((A.2 + B.1) + (C.2 + D.2)) =
                   ((A.2 + C.2) + (A.2 + C.2)) + ((B.1 + B.2) + (D.1 + D.2)) := by
          rw [Nat.add_add_add_comm (A.2 + B.2) (C.2 + D.1) (A.2 + B.1) (C.2 + D.2),
              hpair A.2 A.2 B.1 B.2, Nat.add_add_add_comm C.2 D.1 C.2 D.2,
              Nat.add_add_add_comm (A.2 + A.2) (B.1 + B.2) (C.2 + C.2) (D.1 + D.2),
              Nat.add_add_add_comm A.2 A.2 C.2 C.2]
        rw [h1', h2']
        rw [Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1)),
            Nat.add_comm ((B.1 + B.2) + (D.1 + D.2)) ((A.2 + C.2) + (A.2 + C.2)),
            ← Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1)),
            Nat.add_assoc ((A.1 + C.1) + (A.1 + C.1))]
      exact zEq_trans (zAdd_congr e3 e4) (cancel2 _ _ _ _)
    exact zLe_congr (zEq_refl (0, 0)) heq h34
  have h2pos : zLt (0, 0) (2, 0) := by dsimp [zLt]; exact Nat.zero_lt_succ 1
  have h0mul : zEq (0, 0) (zMul (2, 0) (0, 0)) := rfl
  have hlo0 := zLe_of_mul_pos h2pos (zLe_congr h0mul (zEq_refl _) hsum_lo)
  have hhi0 := zLe_of_mul_pos h2pos (zLe_congr h0mul (zEq_refl _) hsum_hi)
  refine ⟨?_, zLe_iff_sub_nonneg hhi0⟩
  have hlo' : zLe (0, 0) (zSub (zMul x y) (zNeg (zMul bx by_))) := by
    refine zLe_congr (zEq_refl _) ?_ hlo0
    dsimp [zEq, zAdd, zSub, zNeg]; rw [Nat.add_comm (zMul bx by_).1, Nat.add_comm (zMul bx by_).2]
  exact zLe_iff_sub_nonneg hlo'

/-! ### Bridge from Lean `Int` to Zero-Axiom `Z` -/

def toZ : Int → Z
  | Int.ofNat n   => (n, 0)
  | Int.negSucc n => (0, n + 1)

def iLe (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m,   Int.ofNat n   => Nat.ble m n
  | Int.ofNat _,   Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _   => true
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

def iLt (a b : Int) : Bool := iLe (a + 1) b

def iabs (x : Int) : Int :=
  match x with
  | Int.ofNat n   => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

def imin (a b : Int) : Int := if iLe a b then a else b
def imax0 (x : Int) : Int := match x with | Int.ofNat n => Int.ofNat n | Int.negSucc _ => 0

private theorem nat_le_of_ble : ∀ m n : Nat, Nat.ble m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => Nat.succ_le_succ (nat_le_of_ble m n h)

private theorem nat_lt_of_ble_false : ∀ m n : Nat, Nat.ble m n = false → n < m
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | m + 1, n + 1, h => Nat.succ_lt_succ (nat_lt_of_ble_false m n h)

private theorem zLe_of_iLe (a b : Int) (h : iLe a b = true) : zLe (toZ a) (toZ b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nat_le_of_ble m n h
    | negSucc n => exact Bool.noConfusion h
  | negSucc m =>
    cases b with
    | ofNat n => exact Nat.zero_le _
    | negSucc n =>
      dsimp [zLe, toZ]; rw [Nat.zero_add, Nat.zero_add]
      exact Nat.succ_le_succ (nat_le_of_ble n m h)

private theorem zLt_of_iLe_false (a b : Int) (h : iLe a b = false) : zLt (toZ b) (toZ a) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nat_lt_of_ble_false m n h
    | negSucc n =>
      dsimp [zLt, toZ]; rw [Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) (Nat.le_add_right (n + 1) m)
  | negSucc m =>
    cases b with
    | ofNat n => exact Bool.noConfusion h
    | negSucc n =>
      dsimp [zLt, toZ]; rw [Nat.zero_add, Nat.zero_add]
      exact Nat.succ_lt_succ (nat_lt_of_ble_false n m h)

private theorem toZ_neg (x : Int) : zEq (toZ (-x)) (zNeg (toZ x)) := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem toZ_subNatNat (m n : Nat) : zEq (toZ (Int.subNatNat m n)) (m, n) := by
  dsimp [Int.subNatNat]
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := by
      cases Nat.le_total n m with
      | inl h1 => exact h1
      | inr h2 =>
        cases Nat.eq_or_lt_of_le h2 with
        | inl heq => rw [heq]; exact Nat.le_refl _
        | inr hlt =>
          have hsub := sub_add_eq (Nat.le_of_lt hlt)
          rw [h, Nat.zero_add] at hsub
          rw [hsub] at hlt
          exact False.elim (Nat.lt_irrefl n hlt)
    exact sub_add_eq hle
  | succ k =>
    have hlt : m < n := by
      cases Nat.le_total n m with
      | inl h1 => rw [sub_eq_zero_of_le h1] at h; exact Nat.noConfusion h
      | inr h2 =>
        cases Nat.eq_or_lt_of_le h2 with
        | inl heq => rw [heq, Nat.sub_self] at h; exact Nat.noConfusion h
        | inr hlt => exact hlt
    dsimp [zEq, toZ]; rw [Nat.zero_add, Nat.add_comm]
    have hsub := sub_add_eq (Nat.le_of_lt hlt)
    rw [h] at hsub; exact hsub.symm

private theorem toZ_add (x y : Int) : zEq (toZ (x + y)) (zAdd (toZ x) (toZ y)) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      change zEq (toZ (Int.subNatNat m (n + 1))) (m + 0, 0 + (n + 1))
      rw [Nat.add_zero, Nat.zero_add]; exact toZ_subNatNat m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      change zEq (toZ (Int.subNatNat n (m + 1))) (0 + n, (m + 1) + 0)
      rw [Nat.zero_add, Nat.add_zero]; exact toZ_subNatNat n (m + 1)
    | negSucc n =>
      change zEq (0, (m + n + 1) + 1) (0 + 0, (m + 1) + (n + 1))
      dsimp [zEq]; rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc m 1 (n + 1),
        Nat.add_comm 1 (n + 1), ← Nat.add_assoc m (n + 1) 1, ← Nat.add_assoc m n 1]

private theorem toZ_sub (x y : Int) : zEq (toZ (x - y)) (zSub (toZ x) (toZ y)) :=
  zEq_trans (toZ_add x (-y)) (zAdd_congr (zEq_refl _) (toZ_neg y))

private theorem toZ_mul (x y : Int) : zEq (toZ (x * y)) (zMul (toZ x) (toZ y)) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change zEq (m * n, 0) (m * n + 0 * 0, m * 0 + 0 * n)
      dsimp [zEq]; rw [Nat.zero_mul, Nat.add_zero]
    | negSucc n =>
      change zEq (toZ (Int.negOfNat (m * (n + 1)))) (m * 0 + 0 * (n + 1), m * (n + 1) + 0 * 0)
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      cases m * (n + 1) <;> rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      change zEq (toZ (Int.negOfNat ((m + 1) * n))) (0 * n + (m + 1) * 0, 0 * 0 + (m + 1) * n)
      rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      cases hm : (m + 1) * n with
      | zero => rfl
      | succ k => dsimp [zEq, toZ, Int.negOfNat]; rw [Nat.zero_add]
    | negSucc n =>
      change zEq ((m + 1) * (n + 1), 0) (0 * 0 + (m + 1) * (n + 1), 0 * (n + 1) + (m + 1) * 0)
      dsimp [zEq]; rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]

private theorem zLt_of_iLt (a b : Int) (h : iLt a b = true) : zLt (toZ a) (toZ b) := by
  have hle := zLe_of_iLe (a + 1) b h
  have h1 := zLe_congr (toZ_add a 1) (zEq_refl _) hle
  dsimp [zLe, zAdd] at h1
  change (toZ a).1 + 1 + (toZ b).2 ≤ (toZ b).1 + (toZ a).2 at h1
  rw [Nat.add_assoc (toZ a).1 1 (toZ b).2, Nat.add_comm 1 (toZ b).2, ← Nat.add_assoc] at h1
  exact h1

private theorem zAbsLe_iabs (x : Int) : zAbsLe (toZ x) (toZ (iabs x)) := by
  cases x with
  | ofNat n =>
    refine ⟨?_, zLe_refl _⟩
    dsimp [zLe, zNeg, toZ, iabs]; exact Nat.zero_le _
  | negSucc n =>
    refine ⟨zLe_refl _, ?_⟩
    dsimp [zLe, toZ, iabs]; exact Nat.zero_le _

private theorem iabs_nonneg (x : Int) : zLe (0, 0) (toZ (iabs x)) :=
  zAbsLe_nonneg (zAbsLe_iabs x)

private theorem imin_le_l (a b : Int) : zLe (toZ (imin a b)) (toZ a) := by
  dsimp [imin]
  cases h : iLe a b with
  | true => exact zLe_refl _
  | false => exact zLe_of_zLt (zLt_of_iLe_false a b h)

private theorem imin_le_r (a b : Int) : zLe (toZ (imin a b)) (toZ b) := by
  dsimp [imin]
  cases h : iLe a b with
  | true => exact zLe_of_iLe a b h
  | false => exact zLe_refl _

private theorem imax0_ge_0 (x : Int) : zLe (0, 0) (toZ (imax0 x)) := by
  cases x with
  | ofNat n => exact Nat.zero_le _
  | negSucc _ => exact Nat.le_refl _

private theorem imax0_ge_self (x : Int) : zLe (toZ x) (toZ (imax0 x)) := by
  cases x with
  | ofNat n => exact Nat.le_refl _
  | negSucc n => exact Nat.zero_le _

/-! ## Section 2: `JointDist` Exact 6-Cycle Semantics & `ℤ₂ × ℤ₂` Symmetries -/

def routeIsZero : PureRoute → Bool
  | .zero => true
  | .one  => false

def routeFlip : PureRoute → PureRoute
  | .zero => .one
  | .one  => .zero

def jdValid (d : JointDist) : Prop :=
  0 < d.D ∧ JointDist.weightSum d.tables = d.D

def jdZSum (q x : Bool) : List (Nat × PureMooreTable) → Nat
  | [] => 0
  | (w, t) :: ts => (if routeIsZero (t.read (t.upd q x)) then w else 0) + jdZSum q x ts

def jdZNum (d : JointDist) (q x : Bool) : Nat := jdZSum q x d.tables

private theorem p0_add_p1_sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.p0Sum q x ts + JointDist.p1Sum q x ts = JointDist.weightSum ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.p0Sum, JointDist.p1Sum, JointDist.weightSum]
      cases t.upd q x <;> dsimp
      · rw [Nat.zero_add, Nat.add_assoc, ih]
      · rw [Nat.zero_add, Nat.add_comm (JointDist.p0Sum q x ts), Nat.add_assoc,
            Nat.add_comm (JointDist.p1Sum q x ts), ih]

private theorem jd_p0_add_p1 (d : JointDist) (hv : jdValid d) (q x : Bool) :
    d.p0Num q x + d.p1Num q x = d.D := by
  rw [JointDist.p0Num, JointDist.p1Num, p0_add_p1_sum, hv.2]

private theorem jd_p1_le_D (d : JointDist) (hv : jdValid d) (q x : Bool) :
    d.p1Num q x ≤ d.D := by
  rw [← jd_p0_add_p1 d hv q x]; exact Nat.le_add_left _ _

private theorem stepCost_false_sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.costSum q false x ts + 4 * jdZSum q x ts = 5 * JointDist.weightSum ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.costSum, jdZSum, JointDist.weightSum, PureMooreTable.cost]
      rw [Nat.mul_add, Nat.mul_add]
      cases t.read (t.upd q x) with
      | zero =>
        dsimp [routeCost, routeIsZero]
        rw [Nat.mul_one, Nat.add_add_add_comm w _ (4 * w) _, ih,
            Nat.mul_comm 4 w, Nat.mul_comm 5 w, Nat.add_comm w (w * 4), ← Nat.mul_succ w 4]
      | one =>
        dsimp [routeCost, routeIsZero]
        rw [Nat.zero_add, Nat.add_assoc, ih, Nat.mul_comm w 5]

private theorem stepCost_true_sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.costSum q true x ts = JointDist.weightSum ts + 4 * jdZSum q x ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.costSum, jdZSum, JointDist.weightSum, PureMooreTable.cost]
      rw [Nat.mul_add]
      cases t.read (t.upd q x) with
      | zero =>
        dsimp [routeCost, routeIsZero]
        rw [Nat.add_add_add_comm w _ (4 * w) _, ← ih,
            Nat.mul_comm 4 w, Nat.add_comm w (w * 4), ← Nat.mul_succ w 4]
      | one =>
        dsimp [routeCost, routeIsZero]
        rw [Nat.mul_one, Nat.zero_add, Nat.add_assoc, ← ih]

private theorem jd_stepCost_false (d : JointDist) (hv : jdValid d) (q x : Bool) :
    d.stepCostNum q false x + 4 * jdZNum d q x = 5 * d.D := by
  rw [JointDist.stepCostNum, jdZNum, stepCost_false_sum, hv.2]

private theorem jd_stepCost_true (d : JointDist) (hv : jdValid d) (q x : Bool) :
    d.stepCostNum q true x = d.D + 4 * jdZNum d q x := by
  rw [JointDist.stepCostNum, jdZNum, stepCost_true_sum, hv.2]

def jdNextNum (d : JointDist) (x : Bool) (num bar : Nat) : Nat :=
  d.p1Num false x * bar + d.p1Num true x * num

def jdNextBar (d : JointDist) (x : Bool) (num bar : Nat) : Nat :=
  d.p0Num false x * bar + d.p0Num true x * num

private theorem jd_next_sum (d : JointDist) (hv : jdValid d) (x : Bool) (num bar : Nat) :
    jdNextNum d x num bar + jdNextBar d x num bar = d.D * (num + bar) := by
  dsimp [jdNextNum, jdNextBar]
  rw [Nat.add_add_add_comm, ← dist2, ← dist2,
      Nat.add_comm (d.p1Num false x), Nat.add_comm (d.p1Num true x),
      jd_p0_add_p1 d hv false x, jd_p0_add_p1 d hv true x, Nat.add_comm (d.D * bar), ← Nat.mul_add]

/-- Exact rational trajectory & cumulative expected cost along `seq` from belief `num / (num + bar)`
    and previous input `xp`, scaled by `(num + bar) * d.D ^ seq.length`. -/
def jdCycleWalk (d : JointDist) : Bool → List Bool → Nat → Nat → Nat × Nat × Nat
  | _, [], num, bar => (num, bar, 0)
  | xp, x :: xs, num, bar =>
    let cHere := bar * d.stepCostNum false xp x + num * d.stepCostNum true xp x
    let n' := jdNextNum d x num bar
    let b' := jdNextBar d x num bar
    let res := jdCycleWalk d x xs n' b'
    (res.1, res.2.1, cHere * d.D ^ xs.length + res.2.2)

private theorem jd_cycleWalk_sum (d : JointDist) (hv : jdValid d) :
    ∀ (xp : Bool) (seq : List Bool) (num bar : Nat),
      (jdCycleWalk d xp seq num bar).1 + (jdCycleWalk d xp seq num bar).2.1 =
      (num + bar) * d.D ^ seq.length
  | _, [], num, bar => by dsimp [jdCycleWalk]; rw [Nat.mul_one]
  | xp, x :: xs, num, bar => by
    dsimp [jdCycleWalk]
    rw [jd_cycleWalk_sum d hv x xs (jdNextNum d x num bar) (jdNextBar d x num bar),
        jd_next_sum d hv x num bar, Nat.mul_comm d.D (num + bar), assoc2,
        Nat.pow_succ, Nat.mul_comm d.D (d.D ^ xs.length)]

private theorem jd_cycleWalk_scale (d : JointDist) (k : Nat) :
    ∀ (xp : Bool) (seq : List Bool) (num bar : Nat),
      jdCycleWalk d xp seq (k * num) (k * bar) =
      let r := jdCycleWalk d xp seq num bar
      (k * r.1, k * r.2.1, k * r.2.2)
  | _, [], _, _ => rfl
  | xp, x :: xs, num, bar => by
    have hn : jdNextNum d x (k * num) (k * bar) = k * jdNextNum d x num bar := by
      dsimp [jdNextNum]
      rw [Nat.mul_add, ← assoc2 (d.p1Num false x) k bar, Nat.mul_comm (d.p1Num false x) k, assoc2 k,
          ← assoc2 (d.p1Num true x) k num, Nat.mul_comm (d.p1Num true x) k, assoc2 k]
    have hb : jdNextBar d x (k * num) (k * bar) = k * jdNextBar d x num bar := by
      dsimp [jdNextBar]
      rw [Nat.mul_add, ← assoc2 (d.p0Num false x) k bar, Nat.mul_comm (d.p0Num false x) k, assoc2 k,
          ← assoc2 (d.p0Num true x) k num, Nat.mul_comm (d.p0Num true x) k, assoc2 k]
    dsimp [jdCycleWalk]
    rw [hn, hb, jd_cycleWalk_scale d k x xs (jdNextNum d x num bar) (jdNextBar d x num bar)]
    dsimp
    have hc : (k * bar * d.stepCostNum false xp x + k * num * d.stepCostNum true xp x) * d.D ^ xs.length =
              k * ((bar * d.stepCostNum false xp x + num * d.stepCostNum true xp x) * d.D ^ xs.length) := by
      rw [assoc2 k bar, assoc2 k num, ← Nat.mul_add k, assoc2 k]
    rw [hc, ← Nat.mul_add k]

def lastBitAux (cur : Bool) : List Bool → Bool
  | [] => cur
  | y :: ys => lastBitAux y ys

def lastBit : List Bool → Bool
  | [] => false
  | x :: xs => lastBitAux x xs

private theorem jd_cycleWalk_append (d : JointDist) (s1 s2 : List Bool) :
    ∀ (xp : Bool) (num bar : Nat),
      let r1 := jdCycleWalk d xp s1 num bar
      let r2 := jdCycleWalk d (lastBitAux xp s1) s2 r1.1 r1.2.1
      jdCycleWalk d xp (s1 ++ s2) num bar = (r2.1, r2.2.1, r1.2.2 * d.D ^ s2.length + r2.2.2) := by
  induction s1 with
  | nil =>
    intro xp num bar
    dsimp [jdCycleWalk, lastBitAux]; rw [Nat.zero_mul, Nat.zero_add]
  | cons x xs ih =>
    intro xp num bar
    have h1 := ih x (jdNextNum d x num bar) (jdNextBar d x num bar)
    dsimp [jdCycleWalk, lastBitAux] at h1 ⊢
    rw [h1]
    have hpow : d.D ^ (xs ++ s2).length = d.D ^ xs.length * d.D ^ s2.length := by
      rw [len_append2, pow_add2]
    rw [hpow]
    apply congrArg (Prod.mk _); apply congrArg (Prod.mk _)
    rw [dist2 _ _ (d.D ^ s2.length), Nat.add_assoc, assoc2]

/-- The 6 canonical test cycles `Σ₆ = {0*, 1*, (01)*, (001)*, (011)*, (0011)*}`. -/
def sig6 : List (List Bool) :=
  [[false], [true], [false, true], [false, false, true], [false, true, true], [false, false, true, true]]

/-- `num / (num + bar)` is an exact invariant belief of `d` on cycle `seq`. -/
def IsInvCycle (d : JointDist) (seq : List Bool) (num bar : Nat) : Prop :=
  0 < num + bar ∧ (jdCycleWalk d (lastBit seq) seq num bar).1 = num * d.D ^ seq.length

/-- Cycle average expected cost of `d` on `seq` from `(num, bar)` is `≥ Tnum / Tden`. -/
def CycleCostGe (d : JointDist) (seq : List Bool) (num bar Tnum Tden : Nat) : Prop :=
  Tnum * (seq.length * (num + bar) * d.D ^ seq.length) ≤
  Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2

/-- Existence of a test cycle in `Σ₆` and an exact rational invariant belief with cost `≥ Tnum / Tden`. -/
def HasCycleGe (d : JointDist) (Tnum Tden : Nat) : Prop :=
  ∃ seq, seq ∈ sig6 ∧ ∃ num bar, IsInvCycle d seq num bar ∧ CycleCostGe d seq num bar Tnum Tden

private theorem inv_bar_of_inv (d : JointDist) (hv : jdValid d) (seq : List Bool) (num bar : Nat)
    (hinv : IsInvCycle d seq num bar) :
    (jdCycleWalk d (lastBit seq) seq num bar).2.1 = bar * d.D ^ seq.length := by
  have hsum := jd_cycleWalk_sum d hv (lastBit seq) seq num bar
  rw [hinv.2, dist2] at hsum
  apply eq_of_add_eq_add_r (c := num * d.D ^ seq.length)
  rw [Nat.add_comm _ (num * d.D ^ seq.length), hsum, Nat.add_comm]

private theorem lastBitAux_append_singleton (x : Bool) : ∀ (cur : Bool) (xs : List Bool),
    lastBitAux cur (xs ++ [x]) = x
  | _, [] => rfl
  | _, y :: ys => lastBitAux_append_singleton x y ys

private theorem lastBit_append_singleton (x : Bool) : ∀ (xs : List Bool), xs ≠ [] → lastBit (xs ++ [x]) = x
  | [], h => False.elim (h rfl)
  | y :: ys, _ => lastBitAux_append_singleton x y ys

private theorem lastBitAux_map_not : ∀ (cur : Bool) (s : List Bool),
    lastBitAux (!cur) (s.map (!·)) = !(lastBitAux cur s)
  | _, [] => rfl
  | _, y :: ys => lastBitAux_map_not y ys

private theorem lastBit_map_not : ∀ (s : List Bool), s ≠ [] → lastBit (s.map (!·)) = !(lastBit s)
  | [], h => False.elim (h rfl)
  | y :: ys, _ => lastBitAux_map_not y ys

/-- Rotation invariance: rotating `x :: xs` to `xs ++ [x]` preserves invariant-belief cycle cost! -/
private theorem cycle_rotate_inv (d : JointDist) (hv : jdValid d) (x : Bool) (xs : List Bool)
    (hxs : xs ≠ []) (num bar Tnum Tden : Nat)
    (hinv : IsInvCycle d (x :: xs) num bar)
    (hcost : CycleCostGe d (x :: xs) num bar Tnum Tden) :
    IsInvCycle d (xs ++ [x]) (jdNextNum d x num bar) (jdNextBar d x num bar) ∧
    CycleCostGe d (xs ++ [x]) (jdNextNum d x num bar) (jdNextBar d x num bar) Tnum Tden := by
  have hlb_app : lastBit (xs ++ [x]) = x := lastBit_append_singleton x xs hxs
  have hlb_cons : lastBit (x :: xs) = lastBit xs := by
    cases xs with
    | nil => exact False.elim (hxs rfl)
    | cons _ _ => rfl
  have hlen : (xs ++ [x]).length = (x :: xs).length := by
    rw [len_append2]; rfl
  have hbar := inv_bar_of_inv d hv (x :: xs) num bar hinv
  have hw_cons : jdCycleWalk d (lastBit (x :: xs)) (x :: xs) num bar =
      let c0 := bar * d.stepCostNum false (lastBit xs) x + num * d.stepCostNum true (lastBit xs) x
      let r := jdCycleWalk d x xs (jdNextNum d x num bar) (jdNextBar d x num bar)
      (r.1, r.2.1, c0 * d.D ^ xs.length + r.2.2) := by
    rw [hlb_cons]; rfl
  have hr1 : (jdCycleWalk d x xs (jdNextNum d x num bar) (jdNextBar d x num bar)).1 = num * d.D ^ (x :: xs).length := by
    have := hinv.2; rw [hw_cons] at this; exact this
  have hr2 : (jdCycleWalk d x xs (jdNextNum d x num bar) (jdNextBar d x num bar)).2.1 = bar * d.D ^ (x :: xs).length := by
    have := hbar; rw [hw_cons] at this; exact this
  have hw_app :
      let r1 := jdCycleWalk d x xs (jdNextNum d x num bar) (jdNextBar d x num bar)
      let r2 := jdCycleWalk d (lastBit xs) [x] r1.1 r1.2.1
      jdCycleWalk d x (xs ++ [x]) (jdNextNum d x num bar) (jdNextBar d x num bar) =
        (r2.1, r2.2.1, r1.2.2 * d.D ^ 1 + r2.2.2) := by
    have h0 := jd_cycleWalk_append d xs [x] x (jdNextNum d x num bar) (jdNextBar d x num bar)
    cases xs with
    | nil => exact False.elim (hxs rfl)
    | cons _ _ => exact h0
  dsimp at hw_app
  rw [hr1, hr2] at hw_app
  have hw1 : jdCycleWalk d (lastBit xs) [x] (num * d.D ^ (x :: xs).length) (bar * d.D ^ (x :: xs).length) =
      let k := d.D ^ (x :: xs).length
      (k * jdNextNum d x num bar, k * jdNextBar d x num bar,
       k * (bar * d.stepCostNum false (lastBit xs) x + num * d.stepCostNum true (lastBit xs) x)) := by
    have hsc := jd_cycleWalk_scale d (d.D ^ (x :: xs).length) (lastBit xs) [x] num bar
    rw [Nat.mul_comm (d.D ^ (x :: xs).length) num, Nat.mul_comm (d.D ^ (x :: xs).length) bar] at hsc
    rw [hsc]
    dsimp [jdCycleWalk]
    rw [Nat.mul_one]
  rw [hw1] at hw_app
  dsimp at hw_app
  have hD_pos : 0 < d.D := hv.1
  have hsum_n : jdNextNum d x num bar + jdNextBar d x num bar = d.D * (num + bar) := jd_next_sum d hv x num bar
  refine ⟨⟨by rw [hsum_n]; exact mul_pos2 hD_pos hinv.1, ?_⟩, ?_⟩
  · rw [hlb_app, hw_app]; dsimp
    rw [hlen, Nat.mul_comm]; rfl
  · dsimp [CycleCostGe] at hcost ⊢
    rw [hlb_app, hw_app, hlen, hsum_n]
    dsimp
    have hcost_eq :
        (jdCycleWalk d x xs (jdNextNum d x num bar) (jdNextBar d x num bar)).2.2 * d.D ^ 1 +
        d.D ^ (xs.length + 1) *
          (bar * d.stepCostNum false (lastBit xs) x + num * d.stepCostNum true (lastBit xs) x) =
        d.D * (jdCycleWalk d (lastBit (x :: xs)) (x :: xs) num bar).2.2 := by
      rw [hw_cons]; dsimp
      rw [Nat.pow_succ d.D 0, Nat.pow_zero, Nat.one_mul, Nat.mul_add d.D, Nat.add_comm _ (d.D ^ (xs.length + 1) * _), Nat.mul_comm _ d.D]
      have hpow : d.D ^ (xs.length + 1) = d.D * d.D ^ xs.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, assoc2, Nat.mul_comm (d.D ^ xs.length)]
    rw [hcost_eq, ← assoc2 Tden d.D, Nat.mul_comm Tden d.D, assoc2 d.D Tden]
    have hlhs :
        Tnum * ((xs.length + 1) * (d.D * (num + bar)) * d.D ^ (xs.length + 1)) =
        d.D * (Tnum * ((xs.length + 1) * (num + bar) * d.D ^ (xs.length + 1))) := by
      rw [← assoc2 (xs.length + 1) d.D (num + bar), Nat.mul_comm (xs.length + 1) d.D,
          assoc2 d.D (xs.length + 1) (num + bar), assoc2 d.D ((xs.length + 1) * (num + bar)),
          ← assoc2 Tnum d.D, Nat.mul_comm Tnum d.D, assoc2 d.D Tnum]
    rw [hlhs]
    exact Nat.mul_le_mul_left d.D hcost

/-! ### Symmetry 1: State Flip (`q ↔ !q`) -/

def tableFlipState (t : PureMooreTable) : PureMooreTable :=
  { u00 := !t.u10, u01 := !t.u11, u10 := !t.u00, u11 := !t.u01, r0 := t.r1, r1 := t.r0 }

def jdFlipState (d : JointDist) : JointDist :=
  { D := d.D, tables := d.tables.map (fun p => (p.1, tableFlipState p.2)) }

private theorem flipState_upd (t : PureMooreTable) (q x : Bool) :
    (tableFlipState t).upd q x = !(t.upd (!q) x) := by
  cases q <;> cases x <;> rfl

private theorem flipState_read (t : PureMooreTable) (q : Bool) :
    (tableFlipState t).read q = t.read (!q) := by
  cases q <;> rfl

private theorem flipState_cost (t : PureMooreTable) (q xp x : Bool) :
    (tableFlipState t).cost q xp x = t.cost (!q) xp x := by
  dsimp [PureMooreTable.cost]
  rw [flipState_upd, flipState_read, Bool.not_not]

private theorem flipState_weightSum (ts : List (Nat × PureMooreTable)) :
    JointDist.weightSum (ts.map (fun p => (p.1, tableFlipState p.2))) = JointDist.weightSum ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih => cases hd; dsimp [JointDist.weightSum, List.map]; rw [ih]

private theorem flipState_p1Sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.p1Sum q x (ts.map (fun p => (p.1, tableFlipState p.2))) = JointDist.p0Sum (!q) x ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.p1Sum, JointDist.p0Sum, List.map]
      rw [flipState_upd, ih]
      cases t.upd (!q) x <;> rfl

private theorem flipState_p0Sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.p0Sum q x (ts.map (fun p => (p.1, tableFlipState p.2))) = JointDist.p1Sum (!q) x ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.p0Sum, JointDist.p1Sum, List.map]
      rw [flipState_upd, ih]
      cases t.upd (!q) x <;> rfl

private theorem flipState_costSum (q xp x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.costSum q xp x (ts.map (fun p => (p.1, tableFlipState p.2))) = JointDist.costSum (!q) xp x ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t =>
      dsimp [JointDist.costSum, List.map]
      rw [flipState_cost, ih]

private theorem flipState_valid (d : JointDist) (hv : jdValid d) : jdValid (jdFlipState d) :=
  ⟨hv.1, by rw [jdFlipState, flipState_weightSum, hv.2]⟩

private theorem flipState_cycleWalk (d : JointDist) :
    ∀ (xp : Bool) (seq : List Bool) (num bar : Nat),
      jdCycleWalk (jdFlipState d) xp seq num bar =
      let r := jdCycleWalk d xp seq bar num
      (r.2.1, r.1, r.2.2)
  | _, [], _, _ => rfl
  | xp, x :: xs, num, bar => by
    have hn : jdNextNum (jdFlipState d) x num bar = jdNextBar d x bar num := by
      dsimp [jdNextNum, jdNextBar, JointDist.p1Num, JointDist.p0Num, jdFlipState]
      rw [flipState_p1Sum false x, flipState_p1Sum true x, Nat.add_comm]; rfl
    have hb : jdNextBar (jdFlipState d) x num bar = jdNextNum d x bar num := by
      dsimp [jdNextNum, jdNextBar, JointDist.p1Num, JointDist.p0Num, jdFlipState]
      rw [flipState_p0Sum false x, flipState_p0Sum true x, Nat.add_comm]; rfl
    have hc : bar * (jdFlipState d).stepCostNum false xp x + num * (jdFlipState d).stepCostNum true xp x =
              num * d.stepCostNum false xp x + bar * d.stepCostNum true xp x := by
      dsimp [JointDist.stepCostNum, jdFlipState]
      rw [flipState_costSum false xp x, flipState_costSum true xp x, Nat.add_comm]; rfl
    dsimp [jdCycleWalk]
    rw [hn, hb, hc, flipState_cycleWalk d x xs (jdNextBar d x bar num) (jdNextNum d x bar num)]
    rfl

private theorem hasCycleGe_of_flipState (d : JointDist) (hv : jdValid d) (Tnum Tden : Nat)
    (h : HasCycleGe (jdFlipState d) Tnum Tden) : HasCycleGe d Tnum Tden := by
  obtain ⟨seq, hmem, num, bar, hinv, hcost⟩ := h
  refine ⟨seq, hmem, bar, num, ?_, ?_⟩
  · have hbar := inv_bar_of_inv (jdFlipState d) (flipState_valid d hv) seq num bar hinv
    rw [flipState_cycleWalk] at hbar
    exact ⟨by rw [Nat.add_comm]; exact hinv.1, hbar⟩
  · dsimp [CycleCostGe] at hcost ⊢
    rw [flipState_cycleWalk] at hcost
    dsimp at hcost
    rw [Nat.add_comm bar num]; exact hcost

/-! ### Symmetry 2: Input Flip (`x ↔ !x`, `zero ↔ one`) -/

def tableFlipInput (t : PureMooreTable) : PureMooreTable :=
  { u00 := t.u01, u01 := t.u00, u10 := t.u11, u11 := t.u10, r0 := routeFlip t.r0, r1 := routeFlip t.r1 }

def jdFlipInput (d : JointDist) : JointDist :=
  { D := d.D, tables := d.tables.map (fun p => (p.1, tableFlipInput p.2)) }

private theorem flipInput_upd (t : PureMooreTable) (q x : Bool) :
    (tableFlipInput t).upd q x = t.upd q (!x) := by
  cases q <;> cases x <;> rfl

private theorem flipInput_cost (t : PureMooreTable) (q xp x : Bool) :
    (tableFlipInput t).cost q xp x = t.cost q (!xp) (!x) := by
  dsimp [PureMooreTable.cost]
  rw [flipInput_upd]
  cases t.upd q (!x) with
  | false => dsimp [PureMooreTable.read, tableFlipInput]; cases xp <;> cases t.r0 <;> rfl
  | true  => dsimp [PureMooreTable.read, tableFlipInput]; cases xp <;> cases t.r1 <;> rfl

private theorem flipInput_weightSum (ts : List (Nat × PureMooreTable)) :
    JointDist.weightSum (ts.map (fun p => (p.1, tableFlipInput p.2))) = JointDist.weightSum ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih => cases hd; dsimp [JointDist.weightSum, List.map]; rw [ih]

private theorem flipInput_p1Sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.p1Sum q x (ts.map (fun p => (p.1, tableFlipInput p.2))) = JointDist.p1Sum q (!x) ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t => dsimp [JointDist.p1Sum, List.map]; rw [flipInput_upd, ih]

private theorem flipInput_p0Sum (q x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.p0Sum q x (ts.map (fun p => (p.1, tableFlipInput p.2))) = JointDist.p0Sum q (!x) ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t => dsimp [JointDist.p0Sum, List.map]; rw [flipInput_upd, ih]

private theorem flipInput_costSum (q xp x : Bool) (ts : List (Nat × PureMooreTable)) :
    JointDist.costSum q xp x (ts.map (fun p => (p.1, tableFlipInput p.2))) = JointDist.costSum q (!xp) (!x) ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    cases hd with
    | mk w t => dsimp [JointDist.costSum, List.map]; rw [flipInput_cost, ih]

private theorem flipInput_valid (d : JointDist) (hv : jdValid d) : jdValid (jdFlipInput d) :=
  ⟨hv.1, by rw [jdFlipInput, flipInput_weightSum, hv.2]⟩

private theorem flipInput_cycleWalk (d : JointDist) :
    ∀ (xp : Bool) (seq : List Bool) (num bar : Nat),
      jdCycleWalk (jdFlipInput d) xp seq num bar =
      jdCycleWalk d (!xp) (seq.map (!·)) num bar
  | _, [], _, _ => rfl
  | xp, x :: xs, num, bar => by
    have hn : jdNextNum (jdFlipInput d) x num bar = jdNextNum d (!x) num bar := by
      dsimp [jdNextNum, JointDist.p1Num, jdFlipInput]
      rw [flipInput_p1Sum false x, flipInput_p1Sum true x]
    have hb : jdNextBar (jdFlipInput d) x num bar = jdNextBar d (!x) num bar := by
      dsimp [jdNextBar, JointDist.p0Num, jdFlipInput]
      rw [flipInput_p0Sum false x, flipInput_p0Sum true x]
    have hc : bar * (jdFlipInput d).stepCostNum false xp x + num * (jdFlipInput d).stepCostNum true xp x =
              bar * d.stepCostNum false (!xp) (!x) + num * d.stepCostNum true (!xp) (!x) := by
      dsimp [JointDist.stepCostNum, jdFlipInput]
      rw [flipInput_costSum false xp x, flipInput_costSum true xp x]
    dsimp [jdCycleWalk, List.map]
    rw [hn, hb, hc, flipInput_cycleWalk d x xs (jdNextNum d (!x) num bar) (jdNextBar d (!x) num bar),
        len_map2]
    rfl

private theorem hasCycleGe_of_flipInput (d : JointDist) (hv : jdValid d) (Tnum Tden : Nat)
    (h : HasCycleGe (jdFlipInput d) Tnum Tden) : HasCycleGe d Tnum Tden := by
  obtain ⟨seq, hmem, num, bar, hinv, hcost⟩ := h
  have hmem' : seq = [false] ∨ seq = [true] ∨ seq = [false, true] ∨
               seq = [false, false, true] ∨ seq = [false, true, true] ∨
               seq = [false, false, true, true] := by
    cases hmem with
    | head => exact Or.inl rfl
    | tail _ h1 => cases h1 with
      | head => exact Or.inr (Or.inl rfl)
      | tail _ h2 => cases h2 with
        | head => exact Or.inr (Or.inr (Or.inl rfl))
        | tail _ h3 => cases h3 with
          | head => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | tail _ h4 => cases h4 with
            | head => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            | tail _ h5 => cases h5 with
              | head => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              | tail _ h6 => cases h6
  have liftMap (s : List Bool) (hne : s ≠ []) (hs : seq = s) :
      IsInvCycle d (s.map (!·)) num bar ∧ CycleCostGe d (s.map (!·)) num bar Tnum Tden := by
    rw [hs] at hinv hcost
    have hlb : lastBit (s.map (!·)) = !(lastBit s) := lastBit_map_not s hne
    have hinv' : IsInvCycle d (s.map (!·)) num bar := by
      dsimp [IsInvCycle] at hinv ⊢
      rw [flipInput_cycleWalk] at hinv
      rw [hlb, len_map2]; exact hinv
    have hcost' : CycleCostGe d (s.map (!·)) num bar Tnum Tden := by
      dsimp [CycleCostGe] at hcost ⊢
      rw [flipInput_cycleWalk] at hcost
      rw [hlb, len_map2]; exact hcost
    exact ⟨hinv', hcost'⟩
  rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hi, hc⟩ := liftMap [false] (fun h => by cases h) rfl
    exact ⟨[true], List.Mem.tail _ (List.Mem.head _), num, bar, hi, hc⟩
  · obtain ⟨hi, hc⟩ := liftMap [true] (fun h => by cases h) rfl
    exact ⟨[false], List.Mem.head _, num, bar, hi, hc⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv d hv true [false] (fun h => by cases h) num bar Tnum Tden hi hc
    exact ⟨[false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, _, hi1, hc1⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, false, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv d hv true [true, false] (fun h => by cases h) num bar Tnum Tden hi hc
    obtain ⟨hi2, hc2⟩ := cycle_rotate_inv d hv true [false, true] (fun h => by cases h) _ _ Tnum Tden hi1 hc1
    exact ⟨[false, true, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, _, hi2, hc2⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, true, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv d hv true [false, false] (fun h => by cases h) num bar Tnum Tden hi hc
    exact ⟨[false, false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, _, hi1, hc1⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, false, true, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv d hv true [true, false, false] (fun h => by cases h) num bar Tnum Tden hi hc
    obtain ⟨hi2, hc2⟩ := cycle_rotate_inv d hv true [false, false, true] (fun h => by cases h) _ _ Tnum Tden hi1 hc1
    exact ⟨[false, false, true, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), _, _, hi2, hc2⟩

def jdS0 (d : JointDist) : Nat := d.p1Num false false + d.p1Num true false
def jdS1 (d : JointDist) : Nat := d.p1Num false true  + d.p1Num true true

private theorem flipState_s0_s1 (d : JointDist) (hv : jdValid d) :
    jdS0 (jdFlipState d) + jdS0 d = 2 * d.D ∧ jdS1 (jdFlipState d) + jdS1 d = 2 * d.D := by
  have h00 := jd_p0_add_p1 d hv false false
  have h10 := jd_p0_add_p1 d hv true  false
  have h01 := jd_p0_add_p1 d hv false true
  have h11 := jd_p0_add_p1 d hv true  true
  constructor
  · dsimp [jdS0, JointDist.p1Num, jdFlipState]
    rw [flipState_p1Sum false false, flipState_p1Sum true false]
    change (d.p0Num true false + d.p0Num false false) + (d.p1Num false false + d.p1Num true false) = 2 * d.D
    rw [Nat.add_comm (d.p0Num true false), Nat.add_add_add_comm, h00, h10, Nat.two_mul]
  · dsimp [jdS1, JointDist.p1Num, jdFlipState]
    rw [flipState_p1Sum false true, flipState_p1Sum true true]
    change (d.p0Num true true + d.p0Num false true) + (d.p1Num false true + d.p1Num true true) = 2 * d.D
    rw [Nat.add_comm (d.p0Num true true), Nat.add_add_add_comm, h01, h11, Nat.two_mul]

private theorem flipInput_s0_s1 (d : JointDist) :
    jdS0 (jdFlipInput d) = jdS1 d ∧ jdS1 (jdFlipInput d) = jdS0 d := by
  constructor <;>
  · dsimp [jdS0, jdS1, JointDist.p1Num, jdFlipInput]
    rw [flipInput_p1Sum, flipInput_p1Sum]; rfl

/-- Exact 4× Symmetry Reduction: it suffices to prove `HasCycleGe` on the fundamental domain
    `jdS0 d ≤ jdS1 d ∧ jdS0 d + jdS1 d ≤ 2 * d.D`. -/
theorem reduce_to_fundamental_domain (Tnum Tden : Nat)
    (hfund : ∀ d : JointDist, jdValid d → jdS0 d ≤ jdS1 d → jdS0 d + jdS1 d ≤ 2 * d.D → HasCycleGe d Tnum Tden) :
    ∀ d : JointDist, jdValid d → HasCycleGe d Tnum Tden := by
  intro d hv
  suffices hhalf : ∀ d' : JointDist, jdValid d' → jdS0 d' + jdS1 d' ≤ 2 * d'.D → HasCycleGe d' Tnum Tden by
    cases Nat.le_total (jdS0 d + jdS1 d) (2 * d.D) with
    | inl hle => exact hhalf d hv hle
    | inr hge =>
      apply hasCycleGe_of_flipState d hv Tnum Tden
      apply hhalf (jdFlipState d) (flipState_valid d hv)
      obtain ⟨hs0, hs1⟩ := flipState_s0_s1 d hv
      have hsum : (jdS0 (jdFlipState d) + jdS1 (jdFlipState d)) + (jdS0 d + jdS1 d) = 2 * d.D + 2 * d.D := by
        rw [Nat.add_add_add_comm, hs0, hs1]
      apply le_of_add_le_add_r (c := jdS0 d + jdS1 d)
      rw [hsum]
      exact Nat.add_le_add_left hge (2 * d.D)
  intro d' hv' hsum'
  cases Nat.le_total (jdS0 d') (jdS1 d') with
  | inl hle => exact hfund d' hv' hle hsum'
  | inr hge =>
    apply hasCycleGe_of_flipInput d' hv' Tnum Tden
    obtain ⟨h0, h1⟩ := flipInput_s0_s1 d'
    exact hfund (jdFlipInput d') (flipInput_valid d' hv') (by rw [h0, h1]; exact hge)
      (by rw [h0, h1, Nat.add_comm]; exact hsum')

/-! ## Section 3: Exact Fixed-Point Affine Arithmetic (`SAa`) & Soundness -/

def S_nat : Nat := 1228800
def S : Int := 1228800
def L_SUM_nat : Nat := 1024
def L_SUM : Int := 1024
def SCALE_12L : Int := 100

structure SAa where
  c0  : Int
  e0  : Int
  e1  : Int
  e2  : Int
  e3  : Int
  err : Int

structure Box4 where
  c0 : Int
  r0 : Int
  c1 : Int
  r1 : Int
  c2 : Int
  r2 : Int
  c3 : Int
  r3 : Int

inductive CertTree where
  | sym
  | lf (l0 l1 l2 l3 l4 l5 : Nat) (m0 m1 m2 m3 : Int)
  | lf01 (m00 m01 m02 m03 m10 m11 m12 m13 : Int)
  | sp (d : Nat) (l r : CertTree)

def safeDivCeil (a b : Int) : Int :=
  if iLe a 0 then 0
  else
    let q := Int.tdiv (a + b - 1) b
    if iLe a (b * q) then q else a

def SAa.pt (v : Int) : SAa := ⟨v, 0, 0, 0, 0, 0⟩
def SAa.rad : SAa → Int
  | ⟨_, e0, e1, e2, e3, err⟩ => iabs e0 + iabs e1 + iabs e2 + iabs e3 + err
def SAa.add : SAa → SAa → SAa
  | ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩, ⟨bc0, be0, be1, be2, be3, berr⟩ =>
    ⟨ac0 + bc0, ae0 + be0, ae1 + be1, ae2 + be2, ae3 + be3, aerr + berr⟩
def SAa.sub : SAa → SAa → SAa
  | ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩, ⟨bc0, be0, be1, be2, be3, berr⟩ =>
    ⟨ac0 - bc0, ae0 - be0, ae1 - be1, ae2 - be2, ae3 - be3, aerr + berr⟩
def SAa.scaleInt (k : Int) : SAa → SAa
  | ⟨c0, e0, e1, e2, e3, err⟩ => ⟨k * c0, k * e0, k * e1, k * e2, k * e3, iabs k * err⟩

def SAa.divPos : SAa → Int → SAa
  | ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩, d =>
    let c0 := Int.tdiv ac0 d
    let e0 := Int.tdiv ae0 d; let e1 := Int.tdiv ae1 d; let e2 := Int.tdiv ae2 d; let e3 := Int.tdiv ae3 d
    let rem := iabs (ac0 - d * c0) + iabs (ae0 - d * e0) + iabs (ae1 - d * e1) +
               iabs (ae2 - d * e2) + iabs (ae3 - d * e3) + aerr
    ⟨c0, e0, e1, e2, e3, safeDivCeil rem d⟩

def SAa.mul : SAa → SAa → SAa
  | ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩, ⟨bc0, be0, be1, be2, be3, berr⟩ =>
    let rx := iabs ae0 + iabs ae1 + iabs ae2 + iabs ae3 + aerr
    let ry := iabs be0 + iabs be1 + iabs be2 + iabs be3 + berr
    let n0 := ac0 * bc0
    let m0 := ac0 * be0 + bc0 * ae0; let m1 := ac0 * be1 + bc0 * ae1
    let m2 := ac0 * be2 + bc0 * ae2; let m3 := ac0 * be3 + bc0 * ae3
    let c0 := Int.tdiv n0 S; let e0 := Int.tdiv m0 S; let e1 := Int.tdiv m1 S
    let e2 := Int.tdiv m2 S; let e3 := Int.tdiv m3 S
    let rem := iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
               iabs (m2 - S * e2) + iabs (m3 - S * e3) +
               iabs ac0 * berr + iabs bc0 * aerr + rx * ry
    ⟨c0, e0, e1, e2, e3, safeDivCeil rem S⟩

def SAa.invPos : SAa → Bool × SAa
  | ⟨d0, ae0, ae1, ae2, ae3, aerr⟩ =>
    let r := iabs ae0 + iabs ae1 + iabs ae2 + iabs ae3 + aerr
    if iLe d0 r then (false, SAa.pt 0)
    else
      let dmin := d0 - r; let d0sq := d0 * d0; let ssq : Int := 1509949440000
      let remMax := safeDivCeil (ssq * r * r) (d0sq * dmin)
      let remMid := safeDivCeil remMax 2
      let q0 := Int.tdiv ssq d0
      let n0 := -(ssq * ae0); let n1 := -(ssq * ae1); let n2 := -(ssq * ae2); let n3 := -(ssq * ae3)
      let e0 := Int.tdiv n0 d0sq; let e1 := Int.tdiv n1 d0sq; let e2 := Int.tdiv n2 d0sq; let e3 := Int.tdiv n3 d0sq
      let linRem := d0 * iabs (ssq - d0 * q0) + iabs (n0 - d0sq * e0) + iabs (n1 - d0sq * e1) +
                    iabs (n2 - d0sq * e2) + iabs (n3 - d0sq * e3) + ssq * aerr
      (true, ⟨q0 + remMid, e0, e1, e2, e3, safeDivCeil linRem d0sq + remMid⟩)

private theorem zMul_sub (x y z : Z) : zEq (zMul x (zSub y z)) (zSub (zMul x y) (zMul x z)) :=
  zEq_trans (zMul_add x y (zNeg z)) (zAdd_congr (zEq_refl _) (zMul_neg_r x z))

private theorem zSub_mul (x y z : Z) : zEq (zMul (zSub x y) z) (zSub (zMul x z) (zMul y z)) :=
  zEq_trans (zAdd_mul x (zNeg y) z) (zAdd_congr (zEq_refl _) (zMul_neg_l y z))

private theorem safeDivCeil_spec (a b : Int) (hb : zLt (0, 0) (toZ b)) :
    zLe (0, 0) (toZ (safeDivCeil a b)) ∧ zLe (toZ a) (zMul (toZ b) (toZ (safeDivCeil a b))) := by
  dsimp [safeDivCeil]
  cases ha : iLe a 0 with
  | true =>
    have hle0 := zLe_of_iLe a 0 ha
    have h0 : zEq (zMul (toZ b) (toZ 0)) (0, 0) := by
      dsimp [zEq, zMul, toZ]
    exact ⟨zLe_refl (0, 0), zLe_congr (zEq_refl _) (zEq_symm h0) hle0⟩
  | false =>
    dsimp
    have hpos : zLt (0, 0) (toZ a) := zLt_of_iLe_false a 0 ha
    let q := Int.tdiv (a + b - 1) b
    change zLe (0, 0) (toZ (if iLe a (b * q) = true then q else a)) ∧
           zLe (toZ a) (zMul (toZ b) (toZ (if iLe a (b * q) = true then q else a)))
    cases hq : iLe a (b * q) with
    | true =>
      dsimp
      have hle := zLe_congr (zEq_refl _) (toZ_mul b q) (zLe_of_iLe a (b * q) hq)
      have hbq_pos : zLe (0, 0) (zMul (toZ b) (toZ q)) := zLe_trans (zLe_of_zLt hpos) hle
      have h0 : zEq (0, 0) (zMul (toZ b) (0, 0)) := by dsimp [zEq, zMul]
      exact ⟨zLe_of_mul_pos hb (zLe_congr h0 (zEq_refl _) hbq_pos), hle⟩
    | false =>
      dsimp
      have hb1 : zLe (1, 0) (toZ b) := by
        dsimp [zLt] at hb; dsimp [zLe]; rw [Nat.zero_add] at hb; rw [Nat.add_comm]; exact hb
      have h1a : zEq (toZ a) (zMul (1, 0) (toZ a)) := by
        dsimp [zEq, zMul]; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      have hba : zLe (zMul (1, 0) (toZ a)) (zMul (toZ b) (toZ a)) :=
        zLe_congr (zMul_comm (toZ a) (1, 0)) (zMul_comm (toZ a) (toZ b))
          (zMul_le_mul_nonneg (zLe_of_zLt hpos) hb1)
      exact ⟨zLe_of_zLt hpos, zLe_congr (zEq_symm h1a) (zEq_refl _) hba⟩

/-- Noise-variable context: `0 < M` and `|t_k| ≤ M` for `k = 0, 1, 2, 3`. -/
structure NoiseCtx where
  M  : Nat
  hM : 0 < M
  t0 : Z
  t1 : Z
  t2 : Z
  t3 : Z
  ht0 : zAbsLe t0 (zOfNat M)
  ht1 : zAbsLe t1 (zOfNat M)
  ht2 : zAbsLe t2 (zOfNat M)
  ht3 : zAbsLe t3 (zOfNat M)

def SAa.evalLin (ctx : NoiseCtx) (a : SAa) : Z :=
  zAdd (zMul (zOfNat ctx.M) (toZ a.c0))
    (zAdd (zMul (toZ a.e0) ctx.t0)
      (zAdd (zMul (toZ a.e1) ctx.t1)
        (zAdd (zMul (toZ a.e2) ctx.t2) (zMul (toZ a.e3) ctx.t3))))

/-- Core Affine Enclosure Invariant (pure `Z`, 0 axioms):
    `a` encloses rational `vNum / vDen` (`0 < vDen`) under `ctx` iff `0 ≤ a.err` and
    `|S * M * vNum - vDen * evalLin(a)| ≤ vDen * M * a.err`. -/
def Enc (ctx : NoiseCtx) (a : SAa) (vNum vDen : Z) : Prop :=
  zLt (0, 0) vDen ∧
  zLe (0, 0) (toZ a.err) ∧
  zAbsLe
    (zSub (zMul (zOfNat (S_nat * ctx.M)) vNum) (zMul vDen (a.evalLin ctx)))
    (zMul vDen (zMul (zOfNat ctx.M) (toZ a.err)))

private theorem zMul_ofNat (a b : Nat) : zEq (zMul (zOfNat a) (zOfNat b)) (zOfNat (a * b)) := by
  dsimp [zEq, zMul, zOfNat]; rw [Nat.zero_mul, Nat.add_zero]

private theorem zLt_ofNat_pos {n : Nat} (hn : 0 < n) : zLt (0, 0) (zOfNat n) := by
  dsimp [zLt, zOfNat]; exact hn

private theorem zMul_pos_pos {a b : Z} (ha : zLt (0, 0) a) (hb : zLt (0, 0) b) :
    zLt (0, 0) (zMul a b) := by
  dsimp [zLt] at ha hb ⊢
  rw [Nat.zero_add] at ha hb ⊢
  have has := sub_add_eq (Nat.le_of_lt ha)
  have hbs := sub_add_eq (Nat.le_of_lt hb)
  generalize hda : a.1 - a.2 = da at has
  generalize hdb : b.1 - b.2 = db at hbs
  have hpa : 0 < da := by
    cases da with
    | zero => rw [Nat.zero_add] at has; rw [has] at ha; exact False.elim (Nat.lt_irrefl _ ha)
    | succ k => exact Nat.zero_lt_succ k
  have hpb : 0 < db := by
    cases db with
    | zero => rw [Nat.zero_add] at hbs; rw [hbs] at hb; exact False.elim (Nat.lt_irrefl _ hb)
    | succ k => exact Nat.zero_lt_succ k
  have hprod : 0 < da * db := mul_pos2 hpa hpb
  dsimp [zMul]
  have heq : a.1 * b.1 + a.2 * b.2 = da * db + (a.1 * b.2 + a.2 * b.1) := by
    rw [← has, ← hbs, dist2 da a.2 (db + b.2), Nat.mul_add da db b.2, Nat.mul_add a.2 db b.2,
        dist2 da a.2 b.2]
    rw [Nat.add_assoc (da * db) (da * b.2), Nat.add_assoc (da * db),
        Nat.add_assoc (da * b.2), Nat.add_comm (a.2 * db + a.2 * b.2) (a.2 * b.2),
        ← Nat.add_assoc (da * b.2) (a.2 * b.2)]
  rw [heq]
  have hlt := Nat.add_lt_add_right hprod (a.1 * b.2 + a.2 * b.1)
  rw [Nat.zero_add] at hlt; exact hlt

private theorem zSub_eq_add_sub (a b c : Z) : zEq (zSub a c) (zAdd (zSub a b) (zSub b c)) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_assoc a.2 b.1, ← Nat.add_assoc b.1 b.2 c.1,
      Nat.add_comm a.2 ((b.1 + b.2) + c.1), Nat.add_assoc (b.1 + b.2) c.1 a.2,
      ← Nat.add_assoc (a.1 + c.2) (b.1 + b.2), Nat.add_comm c.1 a.2,
      Nat.add_add_add_comm a.1 c.2 b.1 b.2, Nat.add_comm c.2 b.2,
      Nat.add_add_add_comm a.1 b.1 b.2 c.2]

private theorem enc_congr {ctx : NoiseCtx} {a : SAa} {n1 n2 d1 d2 : Z}
    (hn : zEq n1 n2) (hd : zEq d1 d2) (h : Enc ctx a n1 d1) : Enc ctx a n2 d2 :=
  ⟨zLt_congr (zEq_refl _) hd h.1, h.2.1,
   zAbsLe_congr
     (zSub_congr (zMul_congr (zEq_refl _) hn) (zMul_congr hd (zEq_refl _)))
     (zMul_congr hd (zEq_refl _)) h.2.2⟩

private theorem enc_scale_rat {ctx : NoiseCtx} {a : SAa} {n d k : Z}
    (hk : zLt (0, 0) k) (h : Enc ctx a n d) : Enc ctx a (zMul k n) (zMul k d) := by
  refine ⟨zMul_pos_pos hk h.1, h.2.1, ?_⟩
  let sm := zOfNat (S_nat * ctx.M)
  have h1 : zAbsLe (zMul k (zSub (zMul sm n) (zMul d (a.evalLin ctx))))
                   (zMul k (zMul d (zMul (zOfNat ctx.M) (toZ a.err)))) :=
    zAbsLe_mul ⟨zLe_trans (zLe_neg (zLe_of_zLt hk)) (zLe_of_zLt hk), zLe_refl k⟩ h.2.2
  have hL : zEq (zMul k (zSub (zMul sm n) (zMul d (a.evalLin ctx))))
                (zSub (zMul sm (zMul k n)) (zMul (zMul k d) (a.evalLin ctx))) :=
    zEq_trans (zMul_sub k (zMul sm n) (zMul d (a.evalLin ctx)))
      (zSub_congr
        (zEq_trans (zEq_symm (zMul_assoc k sm n)) (zEq_trans (zMul_congr (zMul_comm k sm) (zEq_refl n)) (zMul_assoc sm k n)))
        (zEq_symm (zMul_assoc k d (a.evalLin ctx))))
  have hR : zEq (zMul k (zMul d (zMul (zOfNat ctx.M) (toZ a.err))))
                (zMul (zMul k d) (zMul (zOfNat ctx.M) (toZ a.err))) :=
    zEq_symm (zMul_assoc k d (zMul (zOfNat ctx.M) (toZ a.err)))
  exact zAbsLe_congr hL hR h1

private theorem enc_pt (ctx : NoiseCtx) (v : Int) :
    Enc ctx (SAa.pt v) (toZ v) (zOfNat S_nat) := by
  refine ⟨zLt_ofNat_pos (by decide), zLe_refl (0, 0), ?_⟩
  have hlin : zEq ((SAa.pt v).evalLin ctx) (zMul (zOfNat ctx.M) (toZ v)) := by
    dsimp [SAa.evalLin, SAa.pt]
    have h0 (t : Z) : zEq (zMul (0, 0) t) (0, 0) := by
      dsimp [zEq, zMul]; rw [Nat.zero_mul, Nat.zero_mul]
    have htail : zEq (zAdd (zMul (toZ 0) ctx.t0) (zAdd (zMul (toZ 0) ctx.t1) (zAdd (zMul (toZ 0) ctx.t2) (zMul (toZ 0) ctx.t3)))) (0, 0) :=
      zEq_trans (zAdd_congr (h0 ctx.t0) (zEq_trans (zAdd_congr (h0 ctx.t1) (zEq_trans (zAdd_congr (h0 ctx.t2) (h0 ctx.t3)) (zAdd_zero_r (0, 0)))) (zAdd_zero_r (0, 0)))) (zAdd_zero_r (0, 0))
    exact zEq_trans (zAdd_congr (zEq_refl _) htail) (zAdd_zero_r _)
  have hsub : zEq (zSub (zMul (zOfNat (S_nat * ctx.M)) (toZ v)) (zMul (zOfNat S_nat) ((SAa.pt v).evalLin ctx))) (0, 0) :=
    zEq_trans (zSub_congr (zMul_congr (zEq_symm (zMul_ofNat S_nat ctx.M)) (zEq_refl (toZ v)))
      (zEq_trans (zMul_congr (zEq_refl (zOfNat S_nat)) hlin) (zEq_symm (zMul_assoc (zOfNat S_nat) (zOfNat ctx.M) (toZ v)))))
      (zSub_self _)
  have h0 : zEq (0, 0) (zMul (zOfNat S_nat) (zMul (zOfNat ctx.M) (0, 0))) := by
    dsimp [zEq, zMul, zOfNat]
  exact zAbsLe_congr (zEq_symm hsub) h0 ⟨zLe_refl _, zLe_refl _⟩

private theorem evalLin_add (ctx : NoiseCtx) (a b : SAa) :
    zEq ((a.add b).evalLin ctx) (zAdd (a.evalLin ctx) (b.evalLin ctx)) := by
  cases a with | mk ac0 ae0 ae1 ae2 ae3 aerr =>
  cases b with | mk bc0 be0 be1 be2 be3 berr =>
  dsimp [SAa.add, SAa.evalLin]
  have hc := zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (toZ_add ac0 bc0)) (zMul_add (zOfNat ctx.M) (toZ ac0) (toZ bc0))
  have h0 := zEq_trans (zMul_congr (toZ_add ae0 be0) (zEq_refl ctx.t0)) (zAdd_mul (toZ ae0) (toZ be0) ctx.t0)
  have h1 := zEq_trans (zMul_congr (toZ_add ae1 be1) (zEq_refl ctx.t1)) (zAdd_mul (toZ ae1) (toZ be1) ctx.t1)
  have h2 := zEq_trans (zMul_congr (toZ_add ae2 be2) (zEq_refl ctx.t2)) (zAdd_mul (toZ ae2) (toZ be2) ctx.t2)
  have h3 := zEq_trans (zMul_congr (toZ_add ae3 be3) (zEq_refl ctx.t3)) (zAdd_mul (toZ ae3) (toZ be3) ctx.t3)
  have swap4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd]
    rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
  refine zEq_trans (zAdd_congr hc (zAdd_congr h0 (zAdd_congr h1 (zAdd_congr h2 h3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)) ?_
  exact swap4 _ _ _ _

private theorem evalLin_sub (ctx : NoiseCtx) (a b : SAa) :
    zEq ((a.sub b).evalLin ctx) (zSub (a.evalLin ctx) (b.evalLin ctx)) := by
  cases a with | mk ac0 ae0 ae1 ae2 ae3 aerr =>
  cases b with | mk bc0 be0 be1 be2 be3 berr =>
  dsimp [SAa.sub, SAa.evalLin]
  have hc := zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (toZ_sub ac0 bc0)) (zMul_sub (zOfNat ctx.M) (toZ ac0) (toZ bc0))
  have h0 := zEq_trans (zMul_congr (toZ_sub ae0 be0) (zEq_refl ctx.t0)) (zSub_mul (toZ ae0) (toZ be0) ctx.t0)
  have h1 := zEq_trans (zMul_congr (toZ_sub ae1 be1) (zEq_refl ctx.t1)) (zSub_mul (toZ ae1) (toZ be1) ctx.t1)
  have h2 := zEq_trans (zMul_congr (toZ_sub ae2 be2) (zEq_refl ctx.t2)) (zSub_mul (toZ ae2) (toZ be2) ctx.t2)
  have h3 := zEq_trans (zMul_congr (toZ_sub ae3 be3) (zEq_refl ctx.t3)) (zSub_mul (toZ ae3) (toZ be3) ctx.t3)
  have swap4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zSub u1 u2) (zSub v1 v2)) (zSub (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd, zSub]
    rw [Nat.add_add_add_comm u1.1 u2.2 v1.1 v2.2, Nat.add_add_add_comm u1.2 u2.1 v1.2 v2.1]
  refine zEq_trans (zAdd_congr hc (zAdd_congr h0 (zAdd_congr h1 (zAdd_congr h2 h3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)) ?_
  exact swap4 _ _ _ _

private theorem enc_add {ctx : NoiseCtx} {a b : SAa} {n1 n2 d : Z}
    (ha : Enc ctx a n1 d) (hb : Enc ctx b n2 d) : Enc ctx (a.add b) (zAdd n1 n2) d := by
  have herr_eq : zEq (toZ (a.add b).err) (zAdd (toZ a.err) (toZ b.err)) := by
    cases a; cases b; exact toZ_add _ _
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr_eq) (zLe_add ha.2.1 hb.2.1), ?_⟩
  let sm := zOfNat (S_nat * ctx.M)
  have hsum := zAbsLe_add ha.2.2 hb.2.2
  have hsw (u1 u2 v1 v2 : Z) : zEq (zAdd (zSub u1 u2) (zSub v1 v2)) (zSub (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm u1.1 u2.2 v1.1 v2.2, Nat.add_add_add_comm u1.2 u2.1 v1.2 v2.1]
  have hL : zEq (zAdd (zSub (zMul sm n1) (zMul d (a.evalLin ctx)))
                      (zSub (zMul sm n2) (zMul d (b.evalLin ctx))))
                (zSub (zMul sm (zAdd n1 n2)) (zMul d ((a.add b).evalLin ctx))) :=
    zEq_trans (hsw _ _ _ _)
      (zSub_congr (zEq_symm (zMul_add sm n1 n2))
        (zEq_trans (zEq_symm (zMul_add d (a.evalLin ctx) (b.evalLin ctx)))
          (zMul_congr (zEq_refl d) (zEq_symm (evalLin_add ctx a b)))))
  have hR : zEq (zAdd (zMul d (zMul (zOfNat ctx.M) (toZ a.err))) (zMul d (zMul (zOfNat ctx.M) (toZ b.err))))
                (zMul d (zMul (zOfNat ctx.M) (toZ (a.add b).err))) :=
    zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _)) (zMul_congr (zEq_refl _) (zEq_symm herr_eq))))
  exact zAbsLe_congr hL hR hsum

private theorem enc_sub {ctx : NoiseCtx} {a b : SAa} {n1 n2 d : Z}
    (ha : Enc ctx a n1 d) (hb : Enc ctx b n2 d) : Enc ctx (a.sub b) (zSub n1 n2) d := by
  have herr_eq : zEq (toZ (a.sub b).err) (zAdd (toZ a.err) (toZ b.err)) := by
    cases a; cases b; exact toZ_add _ _
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr_eq) (zLe_add ha.2.1 hb.2.1), ?_⟩
  let sm := zOfNat (S_nat * ctx.M)
  have hdiff := zAbsLe_sub ha.2.2 hb.2.2
  have hsw (u1 u2 v1 v2 : Z) : zEq (zSub (zSub u1 u2) (zSub v1 v2)) (zSub (zSub u1 v1) (zSub u2 v2)) := by
    dsimp [zEq, zSub]
    rw [Nat.add_add_add_comm u1.1 u2.2 v1.2 v2.1, Nat.add_add_add_comm u1.2 u2.1 v1.1 v2.2]
  have hL : zEq (zSub (zSub (zMul sm n1) (zMul d (a.evalLin ctx)))
                      (zSub (zMul sm n2) (zMul d (b.evalLin ctx))))
                (zSub (zMul sm (zSub n1 n2)) (zMul d ((a.sub b).evalLin ctx))) :=
    zEq_trans (hsw _ _ _ _)
      (zSub_congr (zEq_symm (zMul_sub sm n1 n2))
        (zEq_trans (zEq_symm (zMul_sub d (a.evalLin ctx) (b.evalLin ctx)))
          (zMul_congr (zEq_refl d) (zEq_symm (evalLin_sub ctx a b)))))
  have hR : zEq (zAdd (zMul d (zMul (zOfNat ctx.M) (toZ a.err))) (zMul d (zMul (zOfNat ctx.M) (toZ b.err))))
                (zMul d (zMul (zOfNat ctx.M) (toZ (a.sub b).err))) :=
    zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _)) (zMul_congr (zEq_refl _) (zEq_symm herr_eq))))
  exact zAbsLe_congr hL hR hdiff

private theorem evalLin_scaleInt (ctx : NoiseCtx) (k : Int) (a : SAa) :
    zEq ((a.scaleInt k).evalLin ctx) (zMul (toZ k) (a.evalLin ctx)) := by
  cases a with | mk ac0 ae0 ae1 ae2 ae3 aerr =>
  dsimp [SAa.scaleInt, SAa.evalLin]
  have hc : zEq (zMul (zOfNat ctx.M) (toZ (k * ac0))) (zMul (toZ k) (zMul (zOfNat ctx.M) (toZ ac0))) :=
    zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (toZ_mul k ac0))
      (zEq_trans (zEq_symm (zMul_assoc (zOfNat ctx.M) (toZ k) (toZ ac0)))
        (zEq_trans (zMul_congr (zMul_comm (zOfNat ctx.M) (toZ k)) (zEq_refl (toZ ac0))) (zMul_assoc (toZ k) (zOfNat ctx.M) (toZ ac0))))
  have h0 := zEq_trans (zMul_congr (toZ_mul k ae0) (zEq_refl ctx.t0)) (zMul_assoc (toZ k) (toZ ae0) ctx.t0)
  have h1 := zEq_trans (zMul_congr (toZ_mul k ae1) (zEq_refl ctx.t1)) (zMul_assoc (toZ k) (toZ ae1) ctx.t1)
  have h2 := zEq_trans (zMul_congr (toZ_mul k ae2) (zEq_refl ctx.t2)) (zMul_assoc (toZ k) (toZ ae2) ctx.t2)
  have h3 := zEq_trans (zMul_congr (toZ_mul k ae3) (zEq_refl ctx.t3)) (zMul_assoc (toZ k) (toZ ae3) ctx.t3)
  refine zEq_trans (zAdd_congr hc (zAdd_congr h0 (zAdd_congr h1 (zAdd_congr h2 h3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))) ?_
  exact zEq_symm (zMul_add (toZ k) _ _)

private theorem enc_scaleInt {ctx : NoiseCtx} {a : SAa} {n d : Z} (k : Int)
    (ha : Enc ctx a n d) : Enc ctx (a.scaleInt k) (zMul (toZ k) n) d := by
  have herr : zEq (toZ (a.scaleInt k).err) (zMul (toZ (iabs k)) (toZ a.err)) := by
    cases a; exact toZ_mul (iabs k) _
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr) (zMul_nonneg (iabs_nonneg k) ha.2.1), ?_⟩
  let sm := zOfNat (S_nat * ctx.M)
  have hm := zAbsLe_mul (zAbsLe_iabs k) ha.2.2
  have hL : zEq (zMul (toZ k) (zSub (zMul sm n) (zMul d (a.evalLin ctx))))
                (zSub (zMul sm (zMul (toZ k) n)) (zMul d ((a.scaleInt k).evalLin ctx))) :=
    zEq_trans (zMul_sub (toZ k) (zMul sm n) (zMul d (a.evalLin ctx)))
      (zSub_congr
        (zEq_trans (zEq_symm (zMul_assoc (toZ k) sm n)) (zEq_trans (zMul_congr (zMul_comm (toZ k) sm) (zEq_refl n)) (zMul_assoc sm (toZ k) n)))
        (zEq_trans (zEq_symm (zMul_assoc (toZ k) d (a.evalLin ctx)))
          (zEq_trans (zMul_congr (zMul_comm (toZ k) d) (zEq_refl (a.evalLin ctx)))
            (zEq_trans (zMul_assoc d (toZ k) (a.evalLin ctx)) (zMul_congr (zEq_refl d) (zEq_symm (evalLin_scaleInt ctx k a)))))))
  have hR : zEq (zMul (toZ (iabs k)) (zMul d (zMul (zOfNat ctx.M) (toZ a.err))))
                (zMul d (zMul (zOfNat ctx.M) (toZ (a.scaleInt k).err))) := by
    refine zEq_trans (zEq_symm (zMul_assoc (toZ (iabs k)) d _))
      (zEq_trans (zMul_congr (zMul_comm (toZ (iabs k)) d) (zEq_refl _))
        (zEq_trans (zMul_assoc d (toZ (iabs k)) _) (zMul_congr (zEq_refl d) ?_)))
    exact zEq_trans (zEq_symm (zMul_assoc (toZ (iabs k)) (zOfNat ctx.M) (toZ a.err)))
      (zEq_trans (zMul_congr (zMul_comm (toZ (iabs k)) (zOfNat ctx.M)) (zEq_refl (toZ a.err)))
        (zEq_trans (zMul_assoc (zOfNat ctx.M) (toZ (iabs k)) (toZ a.err)) (zMul_congr (zEq_refl (zOfNat ctx.M)) (zEq_symm herr))))
  exact zAbsLe_congr hL hR hm

private theorem evalLin_dev_bound (ctx : NoiseCtx) (a : SAa) :
    zAbsLe (zSub (a.evalLin ctx) (zMul (zOfNat ctx.M) (toZ a.c0)))
           (zMul (zOfNat ctx.M)
             (zAdd (toZ (iabs a.e0)) (zAdd (toZ (iabs a.e1)) (zAdd (toZ (iabs a.e2)) (toZ (iabs a.e3)))))) := by
  have b0 := zAbsLe_mul (zAbsLe_iabs a.e0) ctx.ht0
  have b1 := zAbsLe_mul (zAbsLe_iabs a.e1) ctx.ht1
  have b2 := zAbsLe_mul (zAbsLe_iabs a.e2) ctx.ht2
  have b3 := zAbsLe_mul (zAbsLe_iabs a.e3) ctx.ht3
  have bsum := zAbsLe_add b0 (zAbsLe_add b1 (zAbsLe_add b2 b3))
  have hsub_add (A B : Z) : zEq B (zSub (zAdd A B) A) := by
    dsimp [zEq, zAdd, zSub]
    rw [Nat.add_comm B.1 ((A.2 + B.2) + A.1), Nat.add_assoc A.2 B.2 A.1, Nat.add_comm B.2 A.1,
        ← Nat.add_assoc A.2 A.1 B.2, Nat.add_assoc (A.2 + A.1) B.2 B.1,
        Nat.add_comm (A.1 + B.1) A.2, ← Nat.add_assoc A.2 A.1 B.1, Nat.add_assoc (A.2 + A.1) B.1 B.2,
        Nat.add_comm B.2 B.1]
  have hL := hsub_add (zMul (zOfNat ctx.M) (toZ a.c0))
    (zAdd (zMul (toZ a.e0) ctx.t0) (zAdd (zMul (toZ a.e1) ctx.t1) (zAdd (zMul (toZ a.e2) ctx.t2) (zMul (toZ a.e3) ctx.t3))))
  have hR : zEq (zAdd (zMul (toZ (iabs a.e0)) (zOfNat ctx.M))
                   (zAdd (zMul (toZ (iabs a.e1)) (zOfNat ctx.M))
                     (zAdd (zMul (toZ (iabs a.e2)) (zOfNat ctx.M)) (zMul (toZ (iabs a.e3)) (zOfNat ctx.M)))))
                (zMul (zOfNat ctx.M)
                  (zAdd (toZ (iabs a.e0)) (zAdd (toZ (iabs a.e1)) (zAdd (toZ (iabs a.e2)) (toZ (iabs a.e3)))))) := by
    refine zEq_trans (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zMul_comm _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _))) ?_
    exact zEq_symm (zMul_add (zOfNat ctx.M) _ _)
  exact zAbsLe_congr hL hR bsum

private theorem toZ_sum4 (a b c d : Int) :
    zEq (toZ (a + b + c + d)) (zAdd (toZ a) (zAdd (toZ b) (zAdd (toZ c) (toZ d)))) :=
  zEq_trans (toZ_add (a + b + c) d)
    (zEq_trans (zAdd_congr (zEq_trans (toZ_add (a + b) c) (zAdd_congr (toZ_add a b) (zEq_refl (toZ c)))) (zEq_refl (toZ d)))
      (zEq_trans (zAdd_congr (zAdd_assoc (toZ a) (toZ b) (toZ c)) (zEq_refl (toZ d)))
        (zEq_trans (zAdd_assoc (toZ a) (zAdd (toZ b) (toZ c)) (toZ d))
          (zAdd_congr (zEq_refl (toZ a)) (zAdd_assoc (toZ b) (toZ c) (toZ d))))))

private theorem toZ_sum5 (a b c d e : Int) :
    zEq (toZ (a + b + c + d + e)) (zAdd (toZ a) (zAdd (toZ b) (zAdd (toZ c) (zAdd (toZ d) (toZ e))))) :=
  zEq_trans (toZ_add (a + b + c + d) e)
    (zEq_trans (zAdd_congr (toZ_sum4 a b c d) (zEq_refl (toZ e)))
      (zEq_trans (zAdd_assoc (toZ a) _ (toZ e))
        (zAdd_congr (zEq_refl (toZ a))
          (zEq_trans (zAdd_assoc (toZ b) _ (toZ e))
            (zAdd_congr (zEq_refl (toZ b)) (zAdd_assoc (toZ c) (toZ d) (toZ e)))))))

private theorem enc_rad_bound {ctx : NoiseCtx} {a : SAa} {n d : Z} (ha : Enc ctx a n d) :
    zAbsLe (zSub (zMul (zOfNat (S_nat * ctx.M)) n) (zMul d (zMul (zOfNat ctx.M) (toZ a.c0))))
           (zMul d (zMul (zOfNat ctx.M) (toZ a.rad))) := by
  let sm := zOfNat (S_nat * ctx.M)
  have hdev := zAbsLe_mul ⟨zLe_trans (zLe_neg (zLe_of_zLt ha.1)) (zLe_of_zLt ha.1), zLe_refl d⟩ (evalLin_dev_bound ctx a)
  have hsum := zAbsLe_add ha.2.2 hdev
  have hL : zEq (zAdd (zSub (zMul sm n) (zMul d (a.evalLin ctx)))
                      (zMul d (zSub (a.evalLin ctx) (zMul (zOfNat ctx.M) (toZ a.c0)))))
                (zSub (zMul sm n) (zMul d (zMul (zOfNat ctx.M) (toZ a.c0)))) :=
    zEq_trans (zAdd_congr (zEq_refl _) (zMul_sub d (a.evalLin ctx) (zMul (zOfNat ctx.M) (toZ a.c0))))
      (zEq_symm (zSub_eq_add_sub _ _ _))
  have hrad : zEq (toZ a.rad)
                  (zAdd (zAdd (toZ (iabs a.e0)) (zAdd (toZ (iabs a.e1)) (zAdd (toZ (iabs a.e2)) (toZ (iabs a.e3))))) (toZ a.err)) := by
    cases a with | mk ac0 ae0 ae1 ae2 ae3 aerr =>
    dsimp [SAa.rad]
    exact zEq_trans (toZ_add _ aerr) (zAdd_congr (toZ_sum4 (iabs ae0) (iabs ae1) (iabs ae2) (iabs ae3)) (zEq_refl (toZ aerr)))
  have hR : zEq (zAdd (zMul d (zMul (zOfNat ctx.M) (toZ a.err)))
                      (zMul d (zMul (zOfNat ctx.M) (zAdd (toZ (iabs a.e0)) (zAdd (toZ (iabs a.e1)) (zAdd (toZ (iabs a.e2)) (toZ (iabs a.e3))))))))
                (zMul d (zMul (zOfNat ctx.M) (toZ a.rad))) :=
    zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d)
        (zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _))
          (zMul_congr (zEq_refl (zOfNat ctx.M)) (zEq_trans (zAdd_comm _ _) (zEq_symm hrad)))))
  exact zAbsLe_congr hL hR hsum

private theorem round_lin_bound (ctx : NoiseCtx) (k : Int) (n0 m0 m1 m2 m3 c0 e0 e1 e2 e3 : Int) :
    zAbsLe
      (zSub (zAdd (zMul (zOfNat ctx.M) (toZ n0))
              (zAdd (zMul (toZ m0) ctx.t0) (zAdd (zMul (toZ m1) ctx.t1) (zAdd (zMul (toZ m2) ctx.t2) (zMul (toZ m3) ctx.t3)))))
            (zMul (toZ k) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, 0⟩)))
      (zMul (zOfNat ctx.M)
        (toZ (iabs (n0 - k * c0) + iabs (m0 - k * e0) + iabs (m1 - k * e1) + iabs (m2 - k * e2) + iabs (m3 - k * e3)))) := by
  have b0 := zAbsLe_mul ⟨zLe_trans (zLe_neg (zLe_of_zLt (zLt_ofNat_pos ctx.hM))) (zLe_of_zLt (zLt_ofNat_pos ctx.hM)), zLe_refl (zOfNat ctx.M)⟩
               (zAbsLe_iabs (n0 - k * c0))
  have b1 := zAbsLe_mul (zAbsLe_iabs (m0 - k * e0)) ctx.ht0
  have b2 := zAbsLe_mul (zAbsLe_iabs (m1 - k * e1)) ctx.ht1
  have b3 := zAbsLe_mul (zAbsLe_iabs (m2 - k * e2)) ctx.ht2
  have b4 := zAbsLe_mul (zAbsLe_iabs (m3 - k * e3)) ctx.ht3
  have bsum := zAbsLe_add b0 (zAbsLe_add b1 (zAbsLe_add b2 (zAbsLe_add b3 b4)))
  have hterm (x y : Int) (t : Z) : zEq (zMul (toZ (x - k * y)) t) (zSub (zMul (toZ x) t) (zMul (toZ k) (zMul (toZ y) t))) :=
    zEq_trans (zMul_congr (zEq_trans (toZ_sub x (k * y)) (zSub_congr (zEq_refl (toZ x)) (toZ_mul k y))) (zEq_refl t))
      (zEq_trans (zSub_mul (toZ x) (zMul (toZ k) (toZ y)) t) (zSub_congr (zEq_refl _) (zMul_assoc (toZ k) (toZ y) t)))
  have hc0 : zEq (zMul (zOfNat ctx.M) (toZ (n0 - k * c0)))
                 (zSub (zMul (zOfNat ctx.M) (toZ n0)) (zMul (toZ k) (zMul (zOfNat ctx.M) (toZ c0)))) :=
    zEq_trans (zMul_comm _ _) (zEq_trans (hterm n0 c0 (zOfNat ctx.M))
      (zSub_congr (zMul_comm _ _) (zMul_congr (zEq_refl (toZ k)) (zMul_comm _ _))))
  have swap4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zSub u1 u2) (zSub v1 v2)) (zSub (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd, zSub]
    rw [Nat.add_add_add_comm u1.1 u2.2 v1.1 v2.2, Nat.add_add_add_comm u1.2 u2.1 v1.2 v2.1]
  have hL : zEq (zAdd (zMul (zOfNat ctx.M) (toZ (n0 - k * c0)))
                  (zAdd (zMul (toZ (m0 - k * e0)) ctx.t0)
                    (zAdd (zMul (toZ (m1 - k * e1)) ctx.t1)
                      (zAdd (zMul (toZ (m2 - k * e2)) ctx.t2) (zMul (toZ (m3 - k * e3)) ctx.t3)))))
                (zSub (zAdd (zMul (zOfNat ctx.M) (toZ n0))
                        (zAdd (zMul (toZ m0) ctx.t0) (zAdd (zMul (toZ m1) ctx.t1) (zAdd (zMul (toZ m2) ctx.t2) (zMul (toZ m3) ctx.t3)))))
                      (zMul (toZ k) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, 0⟩))) := by
    refine zEq_trans (zAdd_congr hc0 (zAdd_congr (hterm m0 e0 ctx.t0) (zAdd_congr (hterm m1 e1 ctx.t1) (zAdd_congr (hterm m2 e2 ctx.t2) (hterm m3 e3 ctx.t3))))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)) ?_
    refine zEq_trans (swap4 _ _ _ _) (zSub_congr (zEq_refl _) ?_)
    dsimp [SAa.evalLin]
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))) ?_
    exact zEq_symm (zMul_add (toZ k) _ _)
  have hR : zEq (zAdd (zMul (zOfNat ctx.M) (toZ (iabs (n0 - k * c0))))
                  (zAdd (zMul (toZ (iabs (m0 - k * e0))) (zOfNat ctx.M))
                    (zAdd (zMul (toZ (iabs (m1 - k * e1))) (zOfNat ctx.M))
                      (zAdd (zMul (toZ (iabs (m2 - k * e2))) (zOfNat ctx.M)) (zMul (toZ (iabs (m3 - k * e3))) (zOfNat ctx.M))))))
                (zMul (zOfNat ctx.M)
                  (toZ (iabs (n0 - k * c0) + iabs (m0 - k * e0) + iabs (m1 - k * e1) + iabs (m2 - k * e2) + iabs (m3 - k * e3)))) := by
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zMul_comm _ _))))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _))))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _))) ?_
    exact zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _))
      (zMul_congr (zEq_refl (zOfNat ctx.M)) (zEq_symm (toZ_sum5 _ _ _ _ _)))
  exact zAbsLe_congr hL hR bsum

private theorem enc_divPos {ctx : NoiseCtx} {a : SAa} {n d : Z} (k : Int) (hk : zLt (0, 0) (toZ k))
    (ha : Enc ctx a n d) : Enc ctx (a.divPos k) n (zMul (toZ k) d) := by
  cases a with
  | mk ac0 ae0 ae1 ae2 ae3 aerr =>
    dsimp [SAa.divPos]
    let c0 := Int.tdiv ac0 k
    let e0 := Int.tdiv ae0 k; let e1 := Int.tdiv ae1 k; let e2 := Int.tdiv ae2 k; let e3 := Int.tdiv ae3 k
    let rem := iabs (ac0 - k * c0) + iabs (ae0 - k * e0) + iabs (ae1 - k * e1) +
               iabs (ae2 - k * e2) + iabs (ae3 - k * e3) + aerr
    obtain ⟨hce_nn, hce_le⟩ := safeDivCeil_spec rem k hk
    refine ⟨zMul_pos_pos hk ha.1, hce_nn, ?_⟩
    let sm := zOfNat (S_nat * ctx.M)
    have hrl := round_lin_bound ctx k ac0 ae0 ae1 ae2 ae3 c0 e0 e1 e2 e3
    have hrl_d := zAbsLe_mul ⟨zLe_trans (zLe_neg (zLe_of_zLt ha.1)) (zLe_of_zLt ha.1), zLe_refl d⟩ hrl
    have hcomb := zAbsLe_add ha.2.2 hrl_d
    have hL : zEq (zAdd (zSub (zMul sm n) (zMul d (SAa.evalLin ctx ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩)))
                        (zMul d (zSub (SAa.evalLin ctx ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩)
                                      (zMul (toZ k) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩)))))
                  (zSub (zMul sm n)
                        (zMul (zMul (toZ k) d) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩))) := by
      have hm := zMul_sub d (SAa.evalLin ctx ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩)
                   (zMul (toZ k) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩))
      have hk_d : zEq (zMul d (zMul (toZ k) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩)))
                      (zMul (zMul (toZ k) d) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩)) :=
        zEq_trans (zEq_symm (zMul_assoc d (toZ k) _)) (zMul_congr (zMul_comm d (toZ k)) (zEq_refl _))
      exact zEq_trans (zAdd_congr (zEq_refl _) hm)
        (zEq_trans (zEq_symm (zSub_eq_add_sub _ _ _)) (zSub_congr (zEq_refl _) hk_d))
    have hR_eq : zEq (zAdd (zMul d (zMul (zOfNat ctx.M) (toZ aerr)))
                           (zMul d (zMul (zOfNat ctx.M)
                             (toZ (iabs (ac0 - k * c0) + iabs (ae0 - k * e0) + iabs (ae1 - k * e1) +
                                   iabs (ae2 - k * e2) + iabs (ae3 - k * e3))))))
                     (zMul d (zMul (zOfNat ctx.M) (toZ rem))) :=
      zEq_trans (zEq_symm (zMul_add d _ _))
        (zMul_congr (zEq_refl d)
          (zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _))
            (zMul_congr (zEq_refl (zOfNat ctx.M)) (zEq_trans (zAdd_comm _ _) (zEq_symm (toZ_add _ aerr))))))
    have hbound : zAbsLe (zSub (zMul sm n)
                               (zMul (zMul (toZ k) d) (SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem k⟩)))
                         (zMul d (zMul (zOfNat ctx.M) (toZ rem))) :=
      zAbsLe_congr hL hR_eq hcomb
    have hle_final : zLe (zMul d (zMul (zOfNat ctx.M) (toZ rem)))
                         (zMul (zMul (toZ k) d) (zMul (zOfNat ctx.M) (toZ (safeDivCeil rem k)))) := by
      have h1 := zMul_le_mul_nonneg (zLe_of_zLt ha.1)
                   (zMul_le_mul_nonneg (zLe_of_zLt (zLt_ofNat_pos ctx.hM)) hce_le)
      refine zLe_congr (zEq_refl _) ?_ h1
      refine zEq_trans (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_assoc (zOfNat ctx.M) (toZ k) _))
        (zEq_trans (zMul_congr (zMul_comm (zOfNat ctx.M) (toZ k)) (zEq_refl _)) (zMul_assoc (toZ k) (zOfNat ctx.M) _)))) ?_
      exact zEq_trans (zEq_symm (zMul_assoc d (toZ k) _)) (zMul_congr (zMul_comm d (toZ k)) (zEq_refl _))
    exact zAbsLe_trans hbound hle_final

private theorem zAbsLe_of_mul_pos {k x b : Z} (hk : zLt (0, 0) k)
    (h : zAbsLe (zMul k x) (zMul k b)) : zAbsLe x b :=
  ⟨zLe_of_mul_pos hk (zLe_congr (zEq_symm (zMul_neg_r k b)) (zEq_refl _) h.1),
   zLe_of_mul_pos hk h.2⟩

private theorem zAdd_sub_cancel (a b : Z) : zEq (zAdd (zSub a b) b) a := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_assoc a.1 b.2 b.1, Nat.add_comm b.2 b.1, ← Nat.add_assoc a.1 b.1 b.2,
      Nat.add_assoc (a.1 + b.1) b.2 a.2, Nat.add_comm b.2 a.2,
      Nat.add_assoc a.1 b.1 (a.2 + b.2), Nat.add_comm b.1 (a.2 + b.2),
      Nat.add_assoc a.2 b.2 b.1, Nat.add_comm b.2 b.1, ← Nat.add_assoc a.2 b.1 b.2]

private theorem zAdd_sub_cancel_l (a b : Z) : zEq (zAdd a (zSub b a)) b :=
  zEq_trans (zAdd_comm a (zSub b a)) (zAdd_sub_cancel b a)

private theorem zSub_add_cancel_l (a b : Z) : zEq (zSub (zAdd a b) a) b := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_assoc a.1 b.1 a.2, Nat.add_comm b.1 a.2, ← Nat.add_assoc a.1 a.2 b.1,
      Nat.add_assoc (a.1 + a.2) b.1 b.2, Nat.add_comm (a.2 + b.2) a.1,
      ← Nat.add_assoc a.1 a.2 b.2, Nat.add_comm b.1 ((a.1 + a.2) + b.2),
      Nat.add_assoc (a.1 + a.2) b.2 b.1, Nat.add_comm b.2 b.1]

private theorem zLt_of_le_lt {a b c : Z} (h1 : zLe a b) (h2 : zLt b c) : zLt a c := by
  have h1' : zLe (zAdd a (1, 0)) (zAdd b (1, 0)) := zLe_add h1 (zLe_refl (1, 0))
  have h2' : zLe (zAdd b (1, 0)) c := by
    dsimp [zLe, zAdd]; rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 c.2, ← Nat.add_assoc]; exact h2
  have h3 := zLe_trans h1' h2'
  dsimp [zLe, zAdd] at h3
  rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 c.2, ← Nat.add_assoc] at h3
  exact h3

private theorem zLt_of_mul_pos {k x y : Z} (hk : zLt (0, 0) k) (h : zLt (zMul k x) (zMul k y)) :
    zLt x y := by
  have hle : zLe x y := zLe_of_mul_pos hk (zLe_of_zLt h)
  cases Nat.eq_or_lt_of_le hle with
  | inl heq =>
    have hm : zEq (zMul k x) (zMul k y) := zMul_congr_r heq
    dsimp [zLt] at h; rw [hm] at h; exact False.elim (Nat.lt_irrefl _ h)
  | inr hlt => exact hlt

private theorem zMul_sq_nonneg (x : Z) : zLe (0, 0) (zMul x x) := by
  dsimp [zLe, zMul]; rw [Nat.zero_add]
  cases Nat.le_total x.1 x.2 with
  | inl hle =>
    have hs := sub_add_eq hle
    generalize hd : x.2 - x.1 = d at hs
    have heq : x.1 * x.1 + x.2 * x.2 = d * d + (x.1 * x.2 + x.2 * x.1) := by
      rw [← hs, dist2 d x.1 (d + x.1), Nat.mul_add d d x.1, Nat.mul_add x.1 d x.1,
          dist2 d x.1 x.1, Nat.mul_comm d x.1]
      rw [Nat.add_comm (x.1 * x.1) ((d * d + x.1 * d) + (x.1 * d + x.1 * x.1)),
          Nat.add_assoc (d * d) (x.1 * d), Nat.add_assoc (d * d),
          Nat.add_assoc (x.1 * d) (x.1 * d + x.1 * x.1),
          Nat.add_assoc (x.1 * d) (x.1 * x.1),
          Nat.add_add_add_comm (x.1 * d) (x.1 * x.1) (x.1 * d) (x.1 * x.1),
          Nat.add_assoc (x.1 * d) (x.1 * d)]
    rw [heq]; exact Nat.le_add_left _ _
  | inr hge =>
    have hs := sub_add_eq hge
    generalize hd : x.1 - x.2 = d at hs
    have heq : x.1 * x.1 + x.2 * x.2 = d * d + (x.1 * x.2 + x.2 * x.1) := by
      rw [← hs, dist2 d x.2 (d + x.2), Nat.mul_add d d x.2, Nat.mul_add x.2 d x.2,
          dist2 d x.2 x.2, Nat.mul_comm d x.2]
      rw [Nat.add_assoc (d * d) (x.2 * d), Nat.add_assoc (d * d),
          Nat.add_assoc (x.2 * d) (x.2 * d + x.2 * x.2),
          Nat.add_assoc (x.2 * d) (x.2 * x.2),
          Nat.add_add_add_comm (x.2 * d) (x.2 * x.2) (x.2 * d) (x.2 * x.2),
          Nat.add_assoc (x.2 * d) (x.2 * d)]
    rw [heq]; exact Nat.le_add_left _ _

private theorem zAbsLe_of_nonneg_le_two {x b : Z} (hx0 : zLe (0, 0) x)
    (hxb : zLe x (zMul (2, 0) b)) : zAbsLe (zSub x b) b := by
  constructor
  · have h : zLe (zAdd (zNeg b) b) (zAdd (zSub x b) b) := by
      refine zLe_congr ?_ (zEq_symm (zAdd_sub_cancel x b)) hx0
      dsimp [zEq, zAdd, zNeg]; rw [Nat.zero_add, Nat.add_comm]
    exact zLe_add_cancel_r h
  · have h : zLe (zAdd (zSub x b) b) (zAdd b b) := by
      refine zLe_congr (zEq_symm (zAdd_sub_cancel x b)) ?_ hxb
      dsimp [zEq, zMul, zAdd]
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
    exact zLe_add_cancel_r h

private theorem zAbsLe_nonneg_self {x : Z} (hx : zLe (0, 0) x) : zAbsLe x x :=
  ⟨zLe_trans (zLe_neg hx) hx, zLe_refl x⟩

private theorem enc_mul {ctx : NoiseCtx} {a b : SAa} {n1 d1 n2 d2 : Z}
    (ha : Enc ctx a n1 d1) (hb : Enc ctx b n2 d2) :
    Enc ctx (a.mul b) (zMul n1 n2) (zMul d1 d2) := by
  cases a with | mk ac0 ae0 ae1 ae2 ae3 aerr =>
  cases b with | mk bc0 be0 be1 be2 be3 berr =>
  dsimp [SAa.mul]
  let rx := iabs ae0 + iabs ae1 + iabs ae2 + iabs ae3 + aerr
  let ry := iabs be0 + iabs be1 + iabs be2 + iabs be3 + berr
  let n0 := ac0 * bc0
  let m0 := ac0 * be0 + bc0 * ae0; let m1 := ac0 * be1 + bc0 * ae1
  let m2 := ac0 * be2 + bc0 * ae2; let m3 := ac0 * be3 + bc0 * ae3
  let c0 := Int.tdiv n0 S; let e0 := Int.tdiv m0 S; let e1 := Int.tdiv m1 S
  let e2 := Int.tdiv m2 S; let e3 := Int.tdiv m3 S
  let rem := iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
             iabs (m2 - S * e2) + iabs (m3 - S * e3) +
             iabs ac0 * berr + iabs bc0 * aerr + rx * ry
  have hSpos : zLt (0, 0) (toZ S) := zLt_ofNat_pos (by decide)
  obtain ⟨hce_nn, hce_le⟩ := safeDivCeil_spec rem S hSpos
  refine ⟨zMul_pos_pos ha.1 hb.1, hce_nn, ?_⟩
  let m := zOfNat ctx.M
  let sm := zOfNat (S_nat * ctx.M)
  have hm_pos : zLt (0, 0) m := zLt_ofNat_pos ctx.hM
  have hsm_pos : zLt (0, 0) sm := zLt_ofNat_pos (mul_pos2 (by decide) ctx.hM)
  have hsm_eq : zEq sm (zMul (toZ S) m) := zEq_symm (zMul_ofNat S_nat ctx.M)
  let X := zMul sm n1
  let Y := zMul sm n2
  let A := zMul d1 (SAa.evalLin ctx ⟨ac0, ae0, ae1, ae2, ae3, aerr⟩)
  let B := zMul d2 (SAa.evalLin ctx ⟨bc0, be0, be1, be2, be3, berr⟩)
  let A0 := zMul d1 (zMul m (toZ ac0))
  let B0 := zMul d2 (zMul m (toZ bc0))
  let Lres := SAa.evalLin ctx ⟨c0, e0, e1, e2, e3, safeDivCeil rem S⟩
  let Lnm  := SAa.evalLin ctx ⟨n0, m0, m1, m2, m3, 0⟩
  have hd1_nn := zLe_of_zLt ha.1
  have hd2_nn := zLe_of_zLt hb.1
  have hm_nn  := zLe_of_zLt hm_pos
  have hd12m_nn := zMul_nonneg (zMul_nonneg hd1_nn hd2_nn) hm_nn
  -- 1. Bound A0 * (Y - B)
  have hA0 : zAbsLe A0 (zMul d1 (zMul m (toZ (iabs ac0)))) :=
    zAbsLe_mul (zAbsLe_nonneg_self hd1_nn) (zAbsLe_mul (zAbsLe_nonneg_self hm_nn) (zAbsLe_iabs ac0))
  have hT1_raw := zAbsLe_mul hA0 hb.2.2
  have hT1_rhs : zEq (zMul (zMul d1 (zMul m (toZ (iabs ac0)))) (zMul d2 (zMul m (toZ berr))))
                     (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (iabs ac0 * berr)))) := by
    have h1 := zMul_congr (zEq_refl (zMul d1 d2)) (zMul_congr (zEq_refl (zMul m m)) (toZ_mul (iabs ac0) berr))
    refine zEq_trans ?_ (zEq_symm h1)
    -- Reassociate (d1*(m*a))*(d2*(m*b)) = (d1*d2)*((m*m)*(a*b))
    have sw (u1 u2 v1 v2 : Z) : zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
      zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
        (zEq_trans (zMul_congr (zEq_refl u1)
          (zEq_trans (zEq_symm (zMul_assoc u2 v1 v2))
            (zEq_trans (zMul_congr (zMul_comm u2 v1) (zEq_refl v2)) (zMul_assoc v1 u2 v2))))
          (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))
    exact zEq_trans (sw d1 (zMul m (toZ (iabs ac0))) d2 (zMul m (toZ berr)))
      (zMul_congr (zEq_refl (zMul d1 d2)) (sw m (toZ (iabs ac0)) m (toZ berr)))
  have hT1 := zAbsLe_congr (zEq_refl _) hT1_rhs hT1_raw
  -- 2. Bound B0 * (X - A)
  have hB0 : zAbsLe B0 (zMul d2 (zMul m (toZ (iabs bc0)))) :=
    zAbsLe_mul (zAbsLe_nonneg_self hd2_nn) (zAbsLe_mul (zAbsLe_nonneg_self hm_nn) (zAbsLe_iabs bc0))
  have hT2_raw := zAbsLe_mul hB0 ha.2.2
  have hT2_rhs : zEq (zMul (zMul d2 (zMul m (toZ (iabs bc0)))) (zMul d1 (zMul m (toZ aerr))))
                     (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (iabs bc0 * aerr)))) := by
    have sw (u1 u2 v1 v2 : Z) : zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
      zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
        (zEq_trans (zMul_congr (zEq_refl u1)
          (zEq_trans (zEq_symm (zMul_assoc u2 v1 v2))
            (zEq_trans (zMul_congr (zMul_comm u2 v1) (zEq_refl v2)) (zMul_assoc v1 u2 v2))))
          (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))
    exact zEq_trans (sw d2 (zMul m (toZ (iabs bc0))) d1 (zMul m (toZ aerr)))
      (zMul_congr (zMul_comm d2 d1)
        (zEq_trans (sw m (toZ (iabs bc0)) m (toZ aerr))
          (zMul_congr (zEq_refl (zMul m m)) (zEq_symm (toZ_mul (iabs bc0) aerr)))))
  have hT2 := zAbsLe_congr (zEq_refl _) hT2_rhs hT2_raw
  -- 3. Bound (X - A0) * (Y - B0)
  have hT3_raw := zAbsLe_mul (enc_rad_bound ha) (enc_rad_bound hb)
  have hT3_rhs : zEq (zMul (zMul d1 (zMul m (toZ rx))) (zMul d2 (zMul m (toZ ry))))
                     (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (rx * ry)))) := by
    have sw (u1 u2 v1 v2 : Z) : zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
      zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
        (zEq_trans (zMul_congr (zEq_refl u1)
          (zEq_trans (zEq_symm (zMul_assoc u2 v1 v2))
            (zEq_trans (zMul_congr (zMul_comm u2 v1) (zEq_refl v2)) (zMul_assoc v1 u2 v2))))
          (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))
    exact zEq_trans (sw d1 (zMul m (toZ rx)) d2 (zMul m (toZ ry)))
      (zMul_congr (zEq_refl (zMul d1 d2))
        (zEq_trans (sw m (toZ rx) m (toZ ry)) (zMul_congr (zEq_refl (zMul m m)) (zEq_symm (toZ_mul rx ry)))))
  have hT3 := zAbsLe_congr (zEq_refl _) hT3_rhs hT3_raw
  -- 4. Rounding bound: (d1*d2)*m * (Lnm - S*Lres)
  have hrl := round_lin_bound ctx S n0 m0 m1 m2 m3 c0 e0 e1 e2 e3
  have hT4_raw := zAbsLe_mul (zAbsLe_nonneg_self hd12m_nn) hrl
  have hT4_rhs : zEq (zMul (zMul (zMul d1 d2) m)
                       (zMul m (toZ (iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
                                     iabs (m2 - S * e2) + iabs (m3 - S * e3)))))
                     (zMul (zMul d1 d2) (zMul (zMul m m)
                       (toZ (iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
                             iabs (m2 - S * e2) + iabs (m3 - S * e3))))) :=
    zEq_trans (zMul_assoc (zMul d1 d2) m _) (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc m m _)))
  have hT4 := zAbsLe_congr (zEq_refl _) hT4_rhs hT4_raw
  -- 5. Exact polynomial identity: (d1*d2)*m*Lnm = A0*B0 + A0*(B-B0) + B0*(A-A0)
  have hLnm_id : zEq (zMul (zMul (zMul d1 d2) m) Lnm)
                     (zAdd (zMul A0 B0) (zAdd (zMul A0 (zSub B B0)) (zMul B0 (zSub A A0)))) := by
    have hd_sub (u : Z) (u0 e0' e1' e2' e3' : Int) :
        zEq (zSub (zMul u (SAa.evalLin ctx ⟨u0, e0', e1', e2', e3', 0⟩)) (zMul u (zMul m (toZ u0))))
            (zMul u (zAdd (zMul (toZ e0') ctx.t0) (zAdd (zMul (toZ e1') ctx.t1) (zAdd (zMul (toZ e2') ctx.t2) (zMul (toZ e3') ctx.t3))))) := by
      refine zEq_trans (zEq_symm (zMul_sub u _ _)) (zMul_congr (zEq_refl u) ?_)
      exact zSub_add_cancel_l (zMul m (toZ u0)) _
    have hBsub : zEq (zSub B B0) (zMul d2 (zAdd (zMul (toZ be0) ctx.t0) (zAdd (zMul (toZ be1) ctx.t1) (zAdd (zMul (toZ be2) ctx.t2) (zMul (toZ be3) ctx.t3))))) :=
      hd_sub d2 bc0 be0 be1 be2 be3
    have hAsub : zEq (zSub A A0) (zMul d1 (zAdd (zMul (toZ ae0) ctx.t0) (zAdd (zMul (toZ ae1) ctx.t1) (zAdd (zMul (toZ ae2) ctx.t2) (zMul (toZ ae3) ctx.t3))))) :=
      hd_sub d1 ac0 ae0 ae1 ae2 ae3
    have sw (u1 u2 v1 v2 : Z) : zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
      zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
        (zEq_trans (zMul_congr (zEq_refl u1)
          (zEq_trans (zEq_symm (zMul_assoc u2 v1 v2))
            (zEq_trans (zMul_congr (zMul_comm u2 v1) (zEq_refl v2)) (zMul_assoc v1 u2 v2))))
          (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))
    have hAB0 : zEq (zMul A0 B0) (zMul (zMul (zMul d1 d2) m) (zMul m (toZ n0))) := by
      refine zEq_trans (sw d1 (zMul m (toZ ac0)) d2 (zMul m (toZ bc0))) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2)) (sw m (toZ ac0) m (toZ bc0))) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2))
        (zEq_trans (zMul_assoc m m (zMul (toZ ac0) (toZ bc0)))
          (zMul_congr (zEq_refl m) (zMul_congr (zEq_refl m) (zEq_symm (toZ_mul ac0 bc0)))))) ?_
      exact zEq_symm (zMul_assoc (zMul d1 d2) m (zMul m (toZ n0)))
    let K := zMul (zMul d1 d2) m
    have hA0B : zEq (zMul A0 (zSub B B0))
                    (zMul K (zAdd (zMul (zMul (toZ ac0) (toZ be0)) ctx.t0)
                              (zAdd (zMul (zMul (toZ ac0) (toZ be1)) ctx.t1)
                                (zAdd (zMul (zMul (toZ ac0) (toZ be2)) ctx.t2)
                                      (zMul (zMul (toZ ac0) (toZ be3)) ctx.t3))))) := by
      refine zEq_trans (zMul_congr (zEq_refl A0) hBsub) ?_
      refine zEq_trans (sw d1 (zMul m (toZ ac0)) d2 _) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2)) (zMul_assoc m (toZ ac0) _)) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (zMul d1 d2) m _)) (zMul_congr (zEq_refl K) ?_)
      have hm4 (x y : Int) (t : Z) : zEq (zMul (toZ x) (zMul (toZ y) t)) (zMul (zMul (toZ x) (toZ y)) t) :=
        zEq_symm (zMul_assoc (toZ x) (toZ y) t)
      exact zEq_trans (zMul_add (toZ ac0) _ _)
        (zAdd_congr (hm4 ac0 be0 ctx.t0)
          (zEq_trans (zMul_add (toZ ac0) _ _)
            (zAdd_congr (hm4 ac0 be1 ctx.t1)
              (zEq_trans (zMul_add (toZ ac0) _ _) (zAdd_congr (hm4 ac0 be2 ctx.t2) (hm4 ac0 be3 ctx.t3))))))
    have hB0A : zEq (zMul B0 (zSub A A0))
                    (zMul K (zAdd (zMul (zMul (toZ bc0) (toZ ae0)) ctx.t0)
                              (zAdd (zMul (zMul (toZ bc0) (toZ ae1)) ctx.t1)
                                (zAdd (zMul (zMul (toZ bc0) (toZ ae2)) ctx.t2)
                                      (zMul (zMul (toZ bc0) (toZ ae3)) ctx.t3))))) := by
      refine zEq_trans (zMul_congr (zEq_refl B0) hAsub) ?_
      refine zEq_trans (sw d2 (zMul m (toZ bc0)) d1 _) ?_
      refine zEq_trans (zMul_congr (zMul_comm d2 d1) (zMul_assoc m (toZ bc0) _)) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (zMul d1 d2) m _)) (zMul_congr (zEq_refl K) ?_)
      have hm4 (x y : Int) (t : Z) : zEq (zMul (toZ x) (zMul (toZ y) t)) (zMul (zMul (toZ x) (toZ y)) t) :=
        zEq_symm (zMul_assoc (toZ x) (toZ y) t)
      exact zEq_trans (zMul_add (toZ bc0) _ _)
        (zAdd_congr (hm4 bc0 ae0 ctx.t0)
          (zEq_trans (zMul_add (toZ bc0) _ _)
            (zAdd_congr (hm4 bc0 ae1 ctx.t1)
              (zEq_trans (zMul_add (toZ bc0) _ _) (zAdd_congr (hm4 bc0 ae2 ctx.t2) (hm4 bc0 ae3 ctx.t3))))))
    have hmk (u1 v1 u2 v2 : Int) (t : Z) :
        zEq (zMul (toZ (u1 * v1 + u2 * v2)) t)
            (zAdd (zMul (zMul (toZ u1) (toZ v1)) t) (zMul (zMul (toZ u2) (toZ v2)) t)) :=
      zEq_trans (zMul_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul u1 v1) (toZ_mul u2 v2))) (zEq_refl t))
        (zAdd_mul _ _ t)
    have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
      dsimp [zEq, zAdd]
      rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
    have hLnm_eq : zEq Lnm
                       (zAdd (zMul m (toZ n0))
                         (zAdd (zAdd (zMul (zMul (toZ ac0) (toZ be0)) ctx.t0)
                                 (zAdd (zMul (zMul (toZ ac0) (toZ be1)) ctx.t1)
                                   (zAdd (zMul (zMul (toZ ac0) (toZ be2)) ctx.t2)
                                         (zMul (zMul (toZ ac0) (toZ be3)) ctx.t3))))
                               (zAdd (zMul (zMul (toZ bc0) (toZ ae0)) ctx.t0)
                                 (zAdd (zMul (zMul (toZ bc0) (toZ ae1)) ctx.t1)
                                   (zAdd (zMul (zMul (toZ bc0) (toZ ae2)) ctx.t2)
                                         (zMul (zMul (toZ bc0) (toZ ae3)) ctx.t3)))))) := by
      dsimp [Lnm, SAa.evalLin]
      refine zAdd_congr (zEq_refl _) ?_
      refine zEq_trans (zAdd_congr (hmk ac0 be0 bc0 ae0 ctx.t0)
        (zAdd_congr (hmk ac0 be1 bc0 ae1 ctx.t1)
          (zAdd_congr (hmk ac0 be2 bc0 ae2 ctx.t2) (hmk ac0 be3 bc0 ae3 ctx.t3)))) ?_
      refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _))) ?_
      refine zEq_trans (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _)) (hsw4 _ _ _ _)
    exact zEq_trans (zMul_congr (zEq_refl K) hLnm_eq)
      (zEq_trans (zMul_add K _ _)
        (zAdd_congr (zEq_symm hAB0)
          (zEq_trans (zMul_add K _ _) (zAdd_congr (zEq_symm hA0B) (zEq_symm hB0A)))))
  -- 6. Exact product identity: X*Y - (d1*d2)*m*Lnm = A0*(Y-B) + B0*(X-A) + (X-A0)*(Y-B0)
  have hXY_id : zEq (zAdd (zMul A0 (zSub Y B)) (zAdd (zMul B0 (zSub X A)) (zMul (zSub X A0) (zSub Y B0))))
                    (zSub (zMul X Y) (zMul (zMul (zMul d1 d2) m) Lnm)) := by
    -- Direct expansion: A0*(Y-B) + B0*(X-A) + (X-A0)*(Y-B0) + (A0*B0 + A0*(B-B0) + B0*(A-A0)) = X*Y
    have hlin1 : zEq (zAdd (zMul A0 (zSub Y B)) (zMul A0 (zSub B B0))) (zMul A0 (zSub Y B0)) :=
      zEq_trans (zEq_symm (zMul_add A0 (zSub Y B) (zSub B B0)))
        (zMul_congr (zEq_refl A0) (zEq_symm (zSub_eq_add_sub Y B B0)))
    have hlin2 : zEq (zAdd (zMul B0 (zSub X A)) (zMul B0 (zSub A A0))) (zMul B0 (zSub X A0)) :=
      zEq_trans (zEq_symm (zMul_add B0 (zSub X A) (zSub A A0)))
        (zMul_congr (zEq_refl B0) (zEq_symm (zSub_eq_add_sub X A A0)))
    have hquad : zEq (zAdd (zAdd (zMul A0 B0) (zMul A0 (zSub Y B0))) (zAdd (zMul B0 (zSub X A0)) (zMul (zSub X A0) (zSub Y B0))))
                     (zMul X Y) := by
      have f1 : zEq (zAdd (zMul A0 B0) (zMul A0 (zSub Y B0))) (zMul A0 Y) :=
        zEq_trans (zEq_symm (zMul_add A0 B0 (zSub Y B0))) (zMul_congr (zEq_refl A0) (zAdd_sub_cancel_l B0 Y))
      have f2 : zEq (zAdd (zMul B0 (zSub X A0)) (zMul (zSub X A0) (zSub Y B0))) (zMul (zSub X A0) Y) :=
        zEq_trans (zAdd_congr (zMul_comm B0 (zSub X A0)) (zEq_refl _))
          (zEq_trans (zEq_symm (zMul_add (zSub X A0) B0 (zSub Y B0)))
            (zMul_congr (zEq_refl (zSub X A0)) (zAdd_sub_cancel_l B0 Y)))
      have f3 : zEq (zAdd (zMul A0 Y) (zMul (zSub X A0) Y)) (zMul X Y) :=
        zEq_trans (zEq_symm (zAdd_mul A0 (zSub X A0) Y))
          (zMul_congr (zAdd_sub_cancel_l A0 X) (zEq_refl Y))
      exact zEq_trans (zAdd_congr f1 f2) f3
    have hsum_eq : zEq (zAdd (zAdd (zMul A0 (zSub Y B)) (zAdd (zMul B0 (zSub X A)) (zMul (zSub X A0) (zSub Y B0))))
                             (zMul (zMul (zMul d1 d2) m) Lnm))
                       (zMul X Y) := by
      refine zEq_trans (zAdd_congr (zEq_refl _) hLnm_id) ?_
      -- Rearrange (p1 + (p2 + q)) + (ab + (r1 + r2)) = (ab + (p1 + r1)) + ((p2 + r2) + q)
      have rearr (p1 p2 q ab r1 r2 : Z) :
          zEq (zAdd (zAdd p1 (zAdd p2 q)) (zAdd ab (zAdd r1 r2)))
              (zAdd (zAdd ab (zAdd p1 r1)) (zAdd (zAdd p2 r2) q)) := by
        have h1 : zEq (zAdd (zAdd p1 (zAdd p2 q)) (zAdd ab (zAdd r1 r2)))
                      (zAdd (zAdd p1 ab) (zAdd (zAdd p2 q) (zAdd r1 r2))) := by
          dsimp [zEq, zAdd]
          rw [Nat.add_add_add_comm p1.1 _ ab.1 _, Nat.add_add_add_comm p1.2 _ ab.2 _]
        have h2 : zEq (zAdd (zAdd p2 q) (zAdd r1 r2)) (zAdd r1 (zAdd (zAdd p2 r2) q)) := by
          dsimp [zEq, zAdd]
          rw [Nat.add_comm p2.1 q.1, Nat.add_add_add_comm q.1 p2.1 r1.1 r2.1,
              Nat.add_comm (q.1 + r1.1) (p2.1 + r2.1), Nat.add_comm q.1 r1.1,
              ← Nat.add_assoc (p2.1 + r2.1) r1.1 q.1, Nat.add_comm (p2.1 + r2.1) r1.1,
              Nat.add_assoc r1.1 (p2.1 + r2.1) q.1,
              Nat.add_comm p2.2 q.2, Nat.add_add_add_comm q.2 p2.2 r1.2 r2.2,
              Nat.add_comm (q.2 + r1.2) (p2.2 + r2.2), Nat.add_comm q.2 r1.2,
              ← Nat.add_assoc (p2.2 + r2.2) r1.2 q.2, Nat.add_comm (p2.2 + r2.2) r1.2,
              Nat.add_assoc r1.2 (p2.2 + r2.2) q.2]
        refine zEq_trans h1 (zEq_trans (zAdd_congr (zAdd_comm p1 ab) h2) ?_)
        exact zEq_trans (zEq_symm (zAdd_assoc (zAdd ab p1) r1 _))
          (zAdd_congr (zAdd_assoc ab p1 r1) (zEq_refl _))
      exact zEq_trans (rearr _ _ _ _ _ _)
        (zEq_trans (zAdd_congr (zAdd_congr (zEq_refl _) hlin1) (zAdd_congr hlin2 (zEq_refl _))) hquad)
    have hsub_of_add {u v w : Z} (h : zEq (zAdd u v) w) : zEq u (zSub w v) := by
      dsimp [zEq, zAdd, zSub] at h ⊢
      rw [Nat.add_comm w.2 v.1, ← Nat.add_assoc u.1 v.1 w.2, h, Nat.add_comm u.2 v.2, ← Nat.add_assoc w.1 v.2 u.2]
    exact hsub_of_add hsum_eq
  -- 7. Combine hT1 + hT2 + hT3 + hT4 and cancel sm > 0
  have h1234 := zAbsLe_add (zAbsLe_add hT1 (zAbsLe_add hT2 hT3)) hT4
  have hL_final : zEq (zAdd (zAdd (zMul A0 (zSub Y B)) (zAdd (zMul B0 (zSub X A)) (zMul (zSub X A0) (zSub Y B0))))
                            (zMul (zMul (zMul d1 d2) m) (zSub Lnm (zMul (toZ S) Lres))))
                      (zMul sm (zSub (zMul sm (zMul n1 n2)) (zMul (zMul d1 d2) Lres))) := by
    have hL1 : zEq (zAdd (zSub (zMul X Y) (zMul (zMul (zMul d1 d2) m) Lnm))
                         (zSub (zMul (zMul (zMul d1 d2) m) Lnm) (zMul (zMul (zMul d1 d2) m) (zMul (toZ S) Lres))))
                   (zSub (zMul X Y) (zMul (zMul (zMul d1 d2) m) (zMul (toZ S) Lres))) :=
      zEq_symm (zSub_eq_add_sub _ _ _)
    have hXY_sm : zEq (zMul X Y) (zMul sm (zMul sm (zMul n1 n2))) :=
      zEq_trans (zMul_assoc sm n1 (zMul sm n2))
        (zMul_congr (zEq_refl sm)
          (zEq_trans (zEq_symm (zMul_assoc n1 sm n2))
            (zEq_trans (zMul_congr (zMul_comm n1 sm) (zEq_refl n2)) (zMul_assoc sm n1 n2))))
    have hSL_sm : zEq (zMul (zMul (zMul d1 d2) m) (zMul (toZ S) Lres))
                      (zMul sm (zMul (zMul d1 d2) Lres)) := by
      refine zEq_trans (zMul_assoc (zMul d1 d2) m (zMul (toZ S) Lres)) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2))
        (zEq_trans (zEq_symm (zMul_assoc m (toZ S) Lres))
          (zMul_congr (zEq_trans (zMul_comm m (toZ S)) (zEq_symm hsm_eq)) (zEq_refl Lres)))) ?_
      exact zEq_trans (zEq_symm (zMul_assoc (zMul d1 d2) sm Lres))
        (zEq_trans (zMul_congr (zMul_comm (zMul d1 d2) sm) (zEq_refl Lres)) (zMul_assoc sm (zMul d1 d2) Lres))
    exact zEq_trans (zAdd_congr hXY_id (zMul_sub _ _ _))
      (zEq_trans hL1 (zEq_trans (zSub_congr hXY_sm hSL_sm) (zEq_symm (zMul_sub sm _ _))))
  have hR_sum : zEq (zAdd (zAdd (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (iabs ac0 * berr))))
                            (zAdd (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (iabs bc0 * aerr))))
                                  (zMul (zMul d1 d2) (zMul (zMul m m) (toZ (rx * ry))))))
                          (zMul (zMul d1 d2) (zMul (zMul m m)
                            (toZ (iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
                                  iabs (m2 - S * e2) + iabs (m3 - S * e3))))))
                    (zMul (zMul d1 d2) (zMul (zMul m m) (toZ rem))) := by
    let P := zMul d1 d2
    let MM := zMul m m
    have fac (u v : Z) : zEq (zAdd (zMul P (zMul MM u)) (zMul P (zMul MM v))) (zMul P (zMul MM (zAdd u v))) :=
      zEq_trans (zEq_symm (zMul_add P _ _)) (zMul_congr (zEq_refl P) (zEq_symm (zMul_add MM u v)))
    refine zEq_trans (zAdd_congr (zEq_trans (zAdd_congr (zEq_refl _) (fac _ _)) (fac _ _)) (zEq_refl _)) ?_
    refine zEq_trans (fac _ _) (zMul_congr (zEq_refl P) (zMul_congr (zEq_refl MM) ?_))
    have hrem : zEq (toZ rem)
                    (zAdd (zAdd (zAdd (toZ (iabs (n0 - S * c0) + iabs (m0 - S * e0) + iabs (m1 - S * e1) +
                                            iabs (m2 - S * e2) + iabs (m3 - S * e3)))
                                      (toZ (iabs ac0 * berr)))
                                (toZ (iabs bc0 * aerr)))
                          (toZ (rx * ry))) :=
      zEq_trans (toZ_add _ (rx * ry))
        (zAdd_congr (zEq_trans (toZ_add _ (iabs bc0 * aerr)) (zAdd_congr (toZ_add _ (iabs ac0 * berr)) (zEq_refl _))) (zEq_refl _))
    refine zEq_trans ?_ (zEq_symm hrem)
    -- Reorder (a + (b + c)) + d = ((d + a) + b) + c
    have hre (a b c d : Z) : zEq (zAdd (zAdd a (zAdd b c)) d) (zAdd (zAdd (zAdd d a) b) c) :=
      zEq_trans (zAdd_comm (zAdd a (zAdd b c)) d)
        (zEq_trans (zEq_symm (zAdd_assoc d a (zAdd b c))) (zEq_symm (zAdd_assoc (zAdd d a) b c)))
    exact hre _ _ _ _
  have hbound := zAbsLe_congr hL_final hR_sum h1234
  have hR_le : zLe (zMul (zMul d1 d2) (zMul (zMul m m) (toZ rem)))
                   (zMul sm (zMul (zMul d1 d2) (zMul m (toZ (safeDivCeil rem S))))) := by
    have h1 := zMul_le_mul_nonneg (zMul_nonneg hd1_nn hd2_nn)
                 (zMul_le_mul_nonneg (zMul_nonneg hm_nn hm_nn) hce_le)
    refine zLe_congr (zEq_refl _) ?_ h1
    refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2))
      (zEq_trans (zMul_assoc m m (zMul (toZ S) (toZ (safeDivCeil rem S))))
        (zMul_congr (zEq_refl m)
          (zEq_trans (zEq_symm (zMul_assoc m (toZ S) _))
            (zMul_congr (zEq_trans (zMul_comm m (toZ S)) (zEq_symm hsm_eq)) (zEq_refl _)))))) ?_
    refine zEq_trans (zMul_congr (zEq_refl (zMul d1 d2))
      (zEq_trans (zEq_symm (zMul_assoc m sm _))
        (zEq_trans (zMul_congr (zMul_comm m sm) (zEq_refl _)) (zMul_assoc sm m _)))) ?_
    exact zEq_trans (zEq_symm (zMul_assoc (zMul d1 d2) sm _))
      (zEq_trans (zMul_congr (zMul_comm (zMul d1 d2) sm) (zEq_refl _)) (zMul_assoc sm (zMul d1 d2) _))
  exact zAbsLe_of_mul_pos hsm_pos (zAbsLe_trans hbound hR_le)

private theorem enc_invPos {ctx : NoiseCtx} {a : SAa} {n d : Z}
    (ha : Enc ctx a n d) (hok : (a.invPos).1 = true) :
    zLt (0, 0) n ∧ Enc ctx (a.invPos).2 d n := by
  cases a with | mk d0 ae0 ae1 ae2 ae3 aerr =>
  dsimp [SAa.invPos] at hok ⊢
  let r := iabs ae0 + iabs ae1 + iabs ae2 + iabs ae3 + aerr
  cases hle : iLe d0 r with
  | true => rw [hle] at hok; exact Bool.noConfusion hok
  | false =>
    let dmin := d0 - r; let d0sq := d0 * d0; let ssq : Int := 1509949440000
    let remMax := safeDivCeil (ssq * r * r) (d0sq * dmin)
    let remMid := safeDivCeil remMax 2
    let q0 := Int.tdiv ssq d0
    let n0 := -(ssq * ae0); let n1 := -(ssq * ae1); let n2 := -(ssq * ae2); let n3 := -(ssq * ae3)
    let e0 := Int.tdiv n0 d0sq; let e1 := Int.tdiv n1 d0sq; let e2 := Int.tdiv n2 d0sq; let e3 := Int.tdiv n3 d0sq
    let linRem := d0 * iabs (ssq - d0 * q0) + iabs (n0 - d0sq * e0) + iabs (n1 - d0sq * e1) +
                  iabs (n2 - d0sq * e2) + iabs (n3 - d0sq * e3) + ssq * aerr
    -- Positivity facts
    have hr_lt : zLt (toZ r) (toZ d0) := zLt_of_iLe_false d0 r hle
    have hr_nn : zLe (0, 0) (toZ r) := by
      have h1 := zLe_add (iabs_nonneg ae0) (zLe_add (iabs_nonneg ae1) (zLe_add (iabs_nonneg ae2) (iabs_nonneg ae3)))
      have h2 := zLe_add h1 ha.2.1
      have heq : zEq (toZ r) (zAdd (zAdd (toZ (iabs ae0)) (zAdd (toZ (iabs ae1)) (zAdd (toZ (iabs ae2)) (toZ (iabs ae3))))) (toZ aerr)) :=
        zEq_trans (toZ_add _ aerr) (zAdd_congr (toZ_sum4 _ _ _ _) (zEq_refl _))
      exact zLe_congr (zEq_refl _) (zEq_symm heq) h2
    have hd0_pos : zLt (0, 0) (toZ d0) := zLt_of_le_lt hr_nn hr_lt
    have hdmin_pos : zLt (0, 0) (toZ dmin) := by
      have hsub : zLt (0, 0) (zSub (toZ d0) (toZ r)) := by
        dsimp [zLt, zSub]; rw [Nat.zero_add, Nat.add_comm (toZ d0).2 (toZ r).1]; exact hr_lt
      exact zLt_congr (zEq_refl _) (zEq_symm (toZ_sub d0 r)) hsub
    have hd0sq_eq : zEq (toZ d0sq) (zMul (toZ d0) (toZ d0)) := toZ_mul d0 d0
    have hd0sq_pos : zLt (0, 0) (toZ d0sq) :=
      zLt_congr (zEq_refl _) (zEq_symm hd0sq_eq) (zMul_pos_pos hd0_pos hd0_pos)
    have hden_pos : zLt (0, 0) (toZ (d0sq * dmin)) :=
      zLt_congr (zEq_refl _) (zEq_symm (toZ_mul d0sq dmin)) (zMul_pos_pos hd0sq_pos hdmin_pos)
    have h2_pos : zLt (0, 0) (toZ 2) := by dsimp [zLt, toZ]; exact Nat.zero_lt_succ 1
    have hssq_eq : zEq (toZ ssq) (zMul (zOfNat S_nat) (zOfNat S_nat)) := rfl
    have hssq_nn : zLe (0, 0) (toZ ssq) := by dsimp [zLe, toZ]; exact Nat.zero_le _
    let m := zOfNat ctx.M
    let sm := zOfNat (S_nat * ctx.M)
    have hm_pos : zLt (0, 0) m := zLt_ofNat_pos ctx.hM
    have hsm_pos : zLt (0, 0) sm := zLt_ofNat_pos (mul_pos2 (by decide) ctx.hM)
    let X := zMul sm n
    let A := zMul d (SAa.evalLin ctx ⟨d0, ae0, ae1, ae2, ae3, aerr⟩)
    let A0 := zMul d (zMul m (toZ d0))
    let Δ := zSub X A0
    have hrad := enc_rad_bound ha
    -- Lower bound: d * m * dmin ≤ X, hence 0 < n
    have hX_lb : zLe (zMul d (zMul m (toZ dmin))) X := by
      have hlo := hrad.1
      have hadd := zLe_add hlo (zLe_refl A0)
      have hL : zEq (zAdd (zNeg (zMul d (zMul m (toZ r)))) A0) (zMul d (zMul m (toZ dmin))) :=
        zEq_trans (zAdd_comm _ A0)
          (zEq_trans (zEq_symm (zMul_sub d (zMul m (toZ d0)) (zMul m (toZ r))))
            (zMul_congr (zEq_refl d)
              (zEq_trans (zEq_symm (zMul_sub m (toZ d0) (toZ r))) (zMul_congr (zEq_refl m) (zEq_symm (toZ_sub d0 r))))))
      exact zLe_congr hL (zAdd_sub_cancel X A0) hadd
    have hdm_dmin_pos : zLt (0, 0) (zMul d (zMul m (toZ dmin))) :=
      zMul_pos_pos ha.1 (zMul_pos_pos hm_pos hdmin_pos)
    have hX_pos : zLt (0, 0) X := by
      have h1 : zLe (1, 0) (zMul d (zMul m (toZ dmin))) := by
        dsimp [zLt] at hdm_dmin_pos; dsimp [zLe]; rw [Nat.zero_add] at hdm_dmin_pos; rw [Nat.add_comm]; exact hdm_dmin_pos
      have h2 := zLe_trans h1 hX_lb
      dsimp [zLe] at h2; dsimp [zLt]; rw [Nat.zero_add]; rw [Nat.add_comm] at h2; exact h2
    have hn_pos : zLt (0, 0) n :=
      zLt_of_mul_pos hsm_pos (zLt_congr (by dsimp [zEq, zMul, zOfNat]) (zEq_refl X) hX_pos)
    refine ⟨hn_pos, hn_pos, ?_, ?_⟩
    · obtain ⟨hrm_nn, _⟩ := safeDivCeil_spec (ssq * r * r) (d0sq * dmin) hden_pos
      obtain ⟨hmid_nn, _⟩ := safeDivCeil_spec remMax 2 h2_pos
      obtain ⟨hlin_nn, _⟩ := safeDivCeil_spec linRem d0sq hd0sq_pos
      exact zLe_congr (zEq_refl _) (zEq_symm (toZ_add _ _)) (zLe_add hlin_nn hmid_nn)
    · -- Main enclosure proof for invPos
      obtain ⟨hrm_nn, hrm_le⟩ := safeDivCeil_spec (ssq * r * r) (d0sq * dmin) hden_pos
      obtain ⟨hmid_nn, hmid_le⟩ := safeDivCeil_spec remMax 2 h2_pos
      obtain ⟨hlin_nn, hlin_le⟩ := safeDivCeil_spec linRem d0sq hd0sq_pos
      have hd_nn := zLe_of_zLt ha.1
      have hm_nn := zLe_of_zLt hm_pos
      have hX_nn := zLe_of_zLt hX_pos
      have hd0sq_nn := zLe_of_zLt hd0sq_pos
      have sw (u1 u2 v1 v2 : Z) : zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
        zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
          (zEq_trans (zMul_congr (zEq_refl u1)
            (zEq_trans (zEq_symm (zMul_assoc u2 v1 v2))
              (zEq_trans (zMul_congr (zMul_comm u2 v1) (zEq_refl v2)) (zMul_assoc v1 u2 v2))))
            (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))
      -- Step A: Quadratic term bound |ssq * Δ^2 - d * d0sq * X * m * remMid| ≤ d * d0sq * X * m * remMid
      let Bmid := zMul d (zMul (toZ d0sq) (zMul X (zMul m (toZ remMid))))
      have hQ_nn : zLe (0, 0) (zMul (toZ ssq) (zMul Δ Δ)) := zMul_nonneg hssq_nn (zMul_sq_nonneg Δ)
      have hQ_ub : zLe (zMul (toZ ssq) (zMul Δ Δ)) (zMul (2, 0) Bmid) := by
        have hΔ2 := (zAbsLe_mul hrad hrad).2
        have h1 := zMul_le_mul_nonneg hssq_nn hΔ2
        have heq1 : zEq (zMul (toZ ssq) (zMul (zMul d (zMul m (toZ r))) (zMul d (zMul m (toZ r)))))
                        (zMul (zMul d (zMul d (zMul m m))) (toZ (ssq * r * r))) := by
          have hrr : zEq (toZ (ssq * r * r)) (zMul (toZ ssq) (zMul (toZ r) (toZ r))) :=
            zEq_trans (toZ_mul (ssq * r) r) (zEq_trans (zMul_congr (toZ_mul ssq r) (zEq_refl (toZ r))) (zMul_assoc (toZ ssq) (toZ r) (toZ r)))
          refine zEq_trans (zMul_congr (zEq_refl (toZ ssq))
            (zEq_trans (sw d (zMul m (toZ r)) d (zMul m (toZ r)))
              (zMul_congr (zEq_refl (zMul d d)) (sw m (toZ r) m (toZ r))))) ?_
          refine zEq_trans (zEq_symm (zMul_assoc (toZ ssq) (zMul d d) _)) ?_
          refine zEq_trans (zMul_congr (zMul_comm (toZ ssq) (zMul d d)) (zEq_refl _)) ?_
          refine zEq_trans (zMul_assoc (zMul d d) (toZ ssq) _) ?_
          refine zEq_trans (zMul_congr (zEq_refl (zMul d d))
            (zEq_trans (zEq_symm (zMul_assoc (toZ ssq) (zMul m m) _))
              (zEq_trans (zMul_congr (zMul_comm (toZ ssq) (zMul m m)) (zEq_refl _))
                (zMul_assoc (zMul m m) (toZ ssq) _)))) ?_
          refine zEq_trans (zEq_symm (zMul_assoc (zMul d d) (zMul m m) _)) ?_
          exact zMul_congr (zMul_assoc d d (zMul m m)) (zEq_symm hrr)
        have h2 := zMul_le_mul_nonneg (zMul_nonneg hd_nn (zMul_nonneg hd_nn (zMul_nonneg hm_nn hm_nn))) hrm_le
        have heq2 : zEq (zMul (zMul d (zMul d (zMul m m))) (zMul (toZ (d0sq * dmin)) (toZ remMax)))
                        (zMul (zMul d (zMul (toZ d0sq) (zMul m (toZ remMax)))) (zMul d (zMul m (toZ dmin)))) := by
          refine zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (toZ_mul d0sq dmin) (zEq_refl _))) ?_
          -- Both sides are products of d, d, m, m, d0sq, dmin, remMax
          have hA : zEq (zMul (zMul d (zMul d (zMul m m))) (zMul (zMul (toZ d0sq) (toZ dmin)) (toZ remMax)))
                        (zMul (zMul d (zMul m (zMul (toZ d0sq) (toZ remMax)))) (zMul d (zMul m (toZ dmin)))) := by
            have eL : zEq (zMul d (zMul d (zMul m m))) (zMul (zMul d m) (zMul d m)) :=
              zEq_trans (zEq_symm (zMul_assoc d d (zMul m m))) (sw d d m m)
            have eR : zEq (zMul (zMul (toZ d0sq) (toZ dmin)) (toZ remMax))
                          (zMul (zMul (toZ d0sq) (toZ remMax)) (toZ dmin)) :=
              zEq_trans (zMul_assoc (toZ d0sq) (toZ dmin) (toZ remMax))
                (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (toZ dmin) (toZ remMax)))
                  (zEq_symm (zMul_assoc (toZ d0sq) (toZ remMax) (toZ dmin))))
            refine zEq_trans (zMul_congr eL eR) ?_
            refine zEq_trans (sw (zMul d m) (zMul d m) (zMul (toZ d0sq) (toZ remMax)) (toZ dmin)) ?_
            exact zMul_congr (zMul_assoc d m (zMul (toZ d0sq) (toZ remMax))) (zMul_assoc d m (toZ dmin))
          refine zEq_trans hA (zMul_congr ?_ (zEq_refl _))
          exact zMul_congr (zEq_refl d)
            (zEq_trans (zEq_symm (zMul_assoc m (toZ d0sq) (toZ remMax)))
              (zEq_trans (zMul_congr (zMul_comm m (toZ d0sq)) (zEq_refl _)) (zMul_assoc (toZ d0sq) m (toZ remMax))))
        have h3 := zMul_le_mul_nonneg (zMul_nonneg hd_nn (zMul_nonneg hd0sq_nn (zMul_nonneg hm_nn hrm_nn))) hX_lb
        have h4 := zMul_le_mul_nonneg (zMul_nonneg hd_nn (zMul_nonneg hd0sq_nn (zMul_nonneg hX_nn hm_nn))) hmid_le
        have heq3 : zEq (zMul (zMul d (zMul (toZ d0sq) (zMul m (toZ remMax)))) X)
                        (zMul (zMul d (zMul (toZ d0sq) (zMul X m))) (toZ remMax)) := by
          refine zEq_trans (zMul_assoc d _ X) ?_
          refine zEq_trans (zMul_congr (zEq_refl d)
            (zEq_trans (zMul_assoc (toZ d0sq) _ X)
              (zMul_congr (zEq_refl (toZ d0sq))
                (zEq_trans (zMul_assoc m (toZ remMax) X)
                  (zEq_trans (zMul_congr (zEq_refl m) (zMul_comm (toZ remMax) X))
                    (zEq_trans (zEq_symm (zMul_assoc m X (toZ remMax))) (zMul_congr (zMul_comm m X) (zEq_refl _)))))))) ?_
          exact zEq_trans (zMul_congr (zEq_refl d) (zEq_symm (zMul_assoc (toZ d0sq) (zMul X m) (toZ remMax))))
            (zEq_symm (zMul_assoc d (zMul (toZ d0sq) (zMul X m)) (toZ remMax)))
        have heq4 : zEq (zMul (zMul d (zMul (toZ d0sq) (zMul X m))) (zMul (toZ 2) (toZ remMid)))
                        (zMul (2, 0) Bmid) := by
          refine zEq_trans (zEq_symm (zMul_assoc _ (toZ 2) (toZ remMid))) ?_
          refine zEq_trans (zMul_congr (zMul_comm _ (toZ 2)) (zEq_refl _)) ?_
          refine zEq_trans (zMul_assoc (toZ 2) _ (toZ remMid)) (zMul_congr (zEq_refl (2, 0)) ?_)
          exact zEq_trans (zMul_assoc d _ (toZ remMid))
            (zMul_congr (zEq_refl d) (zEq_trans (zMul_assoc (toZ d0sq) _ (toZ remMid))
              (zMul_congr (zEq_refl (toZ d0sq)) (zMul_assoc X m (toZ remMid)))))
        exact zLe_trans (zLe_congr (zEq_refl _) heq1 h1)
          (zLe_trans (zLe_congr (zEq_refl _) heq2 h2)
            (zLe_trans (zLe_congr (zEq_refl _) heq3 h3) (zLe_congr (zEq_refl _) heq4 h4)))
      have hQuad := zAbsLe_of_nonneg_le_two hQ_nn hQ_ub
      -- Step B: Linear rounding + aerr bound
      let Lq := SAa.evalLin ctx ⟨q0, e0, e1, e2, e3, 0⟩
      let Ln := SAa.evalLin ctx ⟨d0 * ssq, n0, n1, n2, n3, 0⟩
      have hLn_sub : zAbsLe (zSub Ln (zMul (toZ d0sq) Lq))
                            (zMul m (toZ (d0 * iabs (ssq - d0 * q0) + iabs (n0 - d0sq * e0) +
                                          iabs (n1 - d0sq * e1) + iabs (n2 - d0sq * e2) + iabs (n3 - d0sq * e3)))) := by
        -- Direct 5-term bound (using d0 * (ssq - d0 * q0) = d0 * ssq - d0sq * q0)
        have b0_raw := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hd0_pos)) (zAbsLe_iabs (ssq - d0 * q0))
        have b0 := zAbsLe_mul (zAbsLe_nonneg_self hm_nn) b0_raw
        have b1 := zAbsLe_mul (zAbsLe_iabs (n0 - d0sq * e0)) ctx.ht0
        have b2 := zAbsLe_mul (zAbsLe_iabs (n1 - d0sq * e1)) ctx.ht1
        have b3 := zAbsLe_mul (zAbsLe_iabs (n2 - d0sq * e2)) ctx.ht2
        have b4 := zAbsLe_mul (zAbsLe_iabs (n3 - d0sq * e3)) ctx.ht3
        have bsum := zAbsLe_add b0 (zAbsLe_add b1 (zAbsLe_add b2 (zAbsLe_add b3 b4)))
        have hterm (x y : Int) (t : Z) : zEq (zMul (toZ (x - d0sq * y)) t) (zSub (zMul (toZ x) t) (zMul (toZ d0sq) (zMul (toZ y) t))) :=
          zEq_trans (zMul_congr (zEq_trans (toZ_sub x (d0sq * y)) (zSub_congr (zEq_refl (toZ x)) (toZ_mul d0sq y))) (zEq_refl t))
            (zEq_trans (zSub_mul (toZ x) (zMul (toZ d0sq) (toZ y)) t) (zSub_congr (zEq_refl _) (zMul_assoc (toZ d0sq) (toZ y) t)))
        have hc0 : zEq (zMul m (zMul (toZ d0) (toZ (ssq - d0 * q0))))
                       (zSub (zMul m (toZ (d0 * ssq))) (zMul (toZ d0sq) (zMul m (toZ q0)))) := by
          have h1 : zEq (zMul (toZ d0) (toZ (ssq - d0 * q0)))
                        (zSub (toZ (d0 * ssq)) (zMul (toZ d0sq) (toZ q0))) :=
            zEq_trans (zMul_congr (zEq_refl (toZ d0)) (zEq_trans (toZ_sub ssq (d0 * q0)) (zSub_congr (zEq_refl _) (toZ_mul d0 q0))))
              (zEq_trans (zMul_sub (toZ d0) (toZ ssq) (zMul (toZ d0) (toZ q0)))
                (zSub_congr (zEq_symm (toZ_mul d0 ssq))
                  (zEq_trans (zEq_symm (zMul_assoc (toZ d0) (toZ d0) (toZ q0))) (zMul_congr (zEq_symm hd0sq_eq) (zEq_refl (toZ q0))))))
          exact zEq_trans (zMul_congr (zEq_refl m) h1)
            (zEq_trans (zMul_sub m _ _)
              (zSub_congr (zEq_refl _)
                (zEq_trans (zEq_symm (zMul_assoc m (toZ d0sq) (toZ q0)))
                  (zEq_trans (zMul_congr (zMul_comm m (toZ d0sq)) (zEq_refl _)) (zMul_assoc (toZ d0sq) m (toZ q0))))))
        have swap4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zSub u1 u2) (zSub v1 v2)) (zSub (zAdd u1 v1) (zAdd u2 v2)) := by
          dsimp [zEq, zAdd, zSub]
          rw [Nat.add_add_add_comm u1.1 u2.2 v1.1 v2.2, Nat.add_add_add_comm u1.2 u2.1 v1.2 v2.1]
        have hL : zEq (zAdd (zMul m (zMul (toZ d0) (toZ (ssq - d0 * q0))))
                        (zAdd (zMul (toZ (n0 - d0sq * e0)) ctx.t0)
                          (zAdd (zMul (toZ (n1 - d0sq * e1)) ctx.t1)
                            (zAdd (zMul (toZ (n2 - d0sq * e2)) ctx.t2) (zMul (toZ (n3 - d0sq * e3)) ctx.t3)))))
                      (zSub Ln (zMul (toZ d0sq) Lq)) := by
          refine zEq_trans (zAdd_congr hc0 (zAdd_congr (hterm n0 e0 ctx.t0) (zAdd_congr (hterm n1 e1 ctx.t1) (zAdd_congr (hterm n2 e2 ctx.t2) (hterm n3 e3 ctx.t3))))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (swap4 _ _ _ _))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (swap4 _ _ _ _)) ?_
          refine zEq_trans (swap4 _ _ _ _) (zSub_congr (zEq_refl Ln) ?_)
          dsimp [Lq, SAa.evalLin]
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ d0sq) _ _))))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ d0sq) _ _)))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ d0sq) _ _))) ?_
          exact zEq_symm (zMul_add (toZ d0sq) _ _)
        have hR : zEq (zAdd (zMul m (zMul (toZ d0) (toZ (iabs (ssq - d0 * q0)))))
                        (zAdd (zMul (toZ (iabs (n0 - d0sq * e0))) m)
                          (zAdd (zMul (toZ (iabs (n1 - d0sq * e1))) m)
                            (zAdd (zMul (toZ (iabs (n2 - d0sq * e2))) m) (zMul (toZ (iabs (n3 - d0sq * e3))) m)))))
                      (zMul m (toZ (d0 * iabs (ssq - d0 * q0) + iabs (n0 - d0sq * e0) +
                                    iabs (n1 - d0sq * e1) + iabs (n2 - d0sq * e2) + iabs (n3 - d0sq * e3)))) := by
          refine zEq_trans (zAdd_congr (zMul_congr (zEq_refl m) (zEq_symm (toZ_mul d0 _)))
            (zAdd_congr (zMul_comm _ m) (zAdd_congr (zMul_comm _ m) (zAdd_congr (zMul_comm _ m) (zMul_comm _ m))))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _))))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _)))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _))) ?_
          exact zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_sum5 _ _ _ _ _)))
        exact zAbsLe_congr hL hR bsum
      have hB1 := zAbsLe_mul (zAbsLe_nonneg_self (zMul_nonneg hd_nn hX_nn)) hLn_sub
      have hB2_raw := zAbsLe_mul (zAbsLe_nonneg_self (zMul_nonneg hX_nn hssq_nn)) (zAbsLe_neg ha.2.2)
      have hB2_rhs : zEq (zMul (zMul X (toZ ssq)) (zMul d (zMul m (toZ aerr))))
                         (zMul (zMul d X) (zMul m (toZ (ssq * aerr)))) := by
        refine zEq_trans (sw X (toZ ssq) d (zMul m (toZ aerr))) ?_
        refine zEq_trans (zMul_congr (zMul_comm X d)
          (zEq_trans (zEq_symm (zMul_assoc (toZ ssq) m (toZ aerr)))
            (zEq_trans (zMul_congr (zMul_comm (toZ ssq) m) (zEq_refl _))
              (zEq_trans (zMul_assoc m (toZ ssq) (toZ aerr)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_mul ssq aerr))))))) (zEq_refl _)
      have hB2 := zAbsLe_congr (zEq_refl _) hB2_rhs hB2_raw
      have hLin_raw := zAbsLe_add hB1 hB2
      have hLin_rhs : zEq (zAdd (zMul (zMul d X) (zMul m (toZ (d0 * iabs (ssq - d0 * q0) + iabs (n0 - d0sq * e0) +
                                                                iabs (n1 - d0sq * e1) + iabs (n2 - d0sq * e2) + iabs (n3 - d0sq * e3)))))
                                (zMul (zMul d X) (zMul m (toZ (ssq * aerr)))))
                          (zMul (zMul d X) (zMul m (toZ linRem))) :=
        zEq_trans (zEq_symm (zMul_add (zMul d X) _ _))
          (zMul_congr (zEq_refl (zMul d X))
            (zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_add _ (ssq * aerr))))))
      have hLin_le : zLe (zMul (zMul d X) (zMul m (toZ linRem)))
                         (zMul d (zMul (toZ d0sq) (zMul X (zMul m (toZ (safeDivCeil linRem d0sq)))))) := by
        have h1 := zMul_le_mul_nonneg (zMul_nonneg hd_nn hX_nn) (zMul_le_mul_nonneg hm_nn hlin_le)
        refine zLe_congr (zEq_refl _) ?_ h1
        refine zEq_trans (zMul_assoc d X _) (zMul_congr (zEq_refl d) ?_)
        refine zEq_trans (zMul_congr (zEq_refl X)
          (zEq_trans (zEq_symm (zMul_assoc m (toZ d0sq) _))
            (zEq_trans (zMul_congr (zMul_comm m (toZ d0sq)) (zEq_refl _)) (zMul_assoc (toZ d0sq) m _)))) ?_
        exact zEq_trans (zEq_symm (zMul_assoc X (toZ d0sq) _))
          (zEq_trans (zMul_congr (zMul_comm X (toZ d0sq)) (zEq_refl _)) (zMul_assoc (toZ d0sq) X _))
      have hLin := zAbsLe_trans (zAbsLe_congr (zEq_refl _) hLin_rhs hLin_raw) hLin_le
      -- Step C: Exact algebraic identity combining hQuad + hLin
      have hLn_eq : zEq (zMul d Ln) (zSub (zMul (toZ ssq) A0) (zMul (toZ ssq) (zSub A A0))) := by
        -- d * Ln = d * (m*(d0*ssq) - ssq*(evalLin a - m*d0)) = ssq*A0 - ssq*(A - A0)
        have hneg (e : Int) (t : Z) : zEq (zMul (toZ (-(ssq * e))) t) (zNeg (zMul (toZ ssq) (zMul (toZ e) t))) :=
          zEq_trans (zMul_congr (zEq_trans (toZ_neg _) (zNeg_congr (toZ_mul ssq e))) (zEq_refl t))
            (zEq_trans (zMul_neg_l _ t) (zNeg_congr (zMul_assoc (toZ ssq) (toZ e) t)))
        have hAsub : zEq (zSub A A0) (zMul d (zAdd (zMul (toZ ae0) ctx.t0) (zAdd (zMul (toZ ae1) ctx.t1) (zAdd (zMul (toZ ae2) ctx.t2) (zMul (toZ ae3) ctx.t3))))) :=
          zEq_trans (zEq_symm (zMul_sub d _ _)) (zMul_congr (zEq_refl d) (zSub_add_cancel_l (zMul m (toZ d0)) _))
        have hneg_add (u v : Z) : zEq (zAdd (zNeg u) (zNeg v)) (zNeg (zAdd u v)) := rfl
        have hLn_in : zEq Ln (zSub (zMul (toZ ssq) (zMul m (toZ d0)))
                                   (zMul (toZ ssq) (zAdd (zMul (toZ ae0) ctx.t0) (zAdd (zMul (toZ ae1) ctx.t1) (zAdd (zMul (toZ ae2) ctx.t2) (zMul (toZ ae3) ctx.t3)))))) := by
          dsimp [Ln, SAa.evalLin]
          have hc : zEq (zMul m (toZ (d0 * ssq))) (zMul (toZ ssq) (zMul m (toZ d0))) :=
            zEq_trans (zMul_congr (zEq_refl m) (zEq_trans (toZ_mul d0 ssq) (zMul_comm (toZ d0) (toZ ssq))))
              (zEq_trans (zEq_symm (zMul_assoc m (toZ ssq) (toZ d0)))
                (zEq_trans (zMul_congr (zMul_comm m (toZ ssq)) (zEq_refl (toZ d0))) (zMul_assoc (toZ ssq) m (toZ d0))))
          have ht : zEq (zAdd (zMul (toZ n0) ctx.t0) (zAdd (zMul (toZ n1) ctx.t1) (zAdd (zMul (toZ n2) ctx.t2) (zMul (toZ n3) ctx.t3))))
                        (zNeg (zMul (toZ ssq) (zAdd (zMul (toZ ae0) ctx.t0) (zAdd (zMul (toZ ae1) ctx.t1) (zAdd (zMul (toZ ae2) ctx.t2) (zMul (toZ ae3) ctx.t3)))))) := by
            refine zEq_trans (zAdd_congr (hneg ae0 ctx.t0) (zAdd_congr (hneg ae1 ctx.t1) (zAdd_congr (hneg ae2 ctx.t2) (hneg ae3 ctx.t3)))) ?_
            refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (hneg_add _ _))) ?_
            refine zEq_trans (zAdd_congr (zEq_refl _) (hneg_add _ _)) (zEq_trans (hneg_add _ _) (zNeg_congr ?_))
            refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ ssq) _ _)))) ?_
            refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ ssq) _ _))) (zEq_symm (zMul_add (toZ ssq) _ _))
          exact zAdd_congr hc ht
        refine zEq_trans (zMul_congr (zEq_refl d) hLn_in) (zEq_trans (zMul_sub d _ _) ?_)
        have hf (u : Z) : zEq (zMul d (zMul (toZ ssq) u)) (zMul (toZ ssq) (zMul d u)) :=
          zEq_trans (zEq_symm (zMul_assoc d (toZ ssq) u))
            (zEq_trans (zMul_congr (zMul_comm d (toZ ssq)) (zEq_refl u)) (zMul_assoc (toZ ssq) d u))
        exact zSub_congr (hf (zMul m (toZ d0))) (zEq_trans (hf _) (zMul_congr (zEq_refl (toZ ssq)) (zEq_symm hAsub)))
      -- Combine: (ssq*Δ^2 - Bmid) + ((d*X)*(Ln - d0sq*Lq) + (X*ssq)*(-(X-A)))
      -- = (d*d0sq*sm) * (sm*d - n*evalLin(res))
      have hTot := zAbsLe_add hQuad hLin
      let Lres := SAa.evalLin ctx ⟨q0 + remMid, e0, e1, e2, e3, safeDivCeil linRem d0sq + remMid⟩
      have hLres_eq : zEq Lres (zAdd Lq (zMul m (toZ remMid))) := by
        dsimp [Lres, Lq, SAa.evalLin]
        refine zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl m) (toZ_add q0 remMid)) (zMul_add m (toZ q0) (toZ remMid))) (zEq_refl _)) ?_
        exact zEq_trans (zAdd_assoc (zMul m (toZ q0)) (zMul m (toZ remMid)) _)
          (zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm (zMul m (toZ remMid)) _)) (zEq_symm (zAdd_assoc _ _ _)))
      have hL_id : zEq (zAdd (zSub (zMul (toZ ssq) (zMul Δ Δ)) Bmid)
                             (zAdd (zMul (zMul d X) (zSub Ln (zMul (toZ d0sq) Lq)))
                                   (zMul (zMul X (toZ ssq)) (zNeg (zSub X A)))))
                       (zMul (zMul d (zMul (toZ d0sq) sm)) (zSub (zMul sm d) (zMul n Lres))) := by
        -- Step 1: d*X*Ln - X*ssq*(X-A) = X * (ssq*A0 - ssq*Δ)
        have hstep1 : zEq (zAdd (zMul (zMul d X) Ln) (zMul (zMul X (toZ ssq)) (zNeg (zSub X A))))
                          (zMul X (zSub (zMul (toZ ssq) A0) (zMul (toZ ssq) Δ))) := by
          have e1 : zEq (zMul (zMul d X) Ln) (zMul X (zSub (zMul (toZ ssq) A0) (zMul (toZ ssq) (zSub A A0)))) :=
            zEq_trans (zMul_congr (zMul_comm d X) (zEq_refl Ln))
              (zEq_trans (zMul_assoc X d Ln) (zMul_congr (zEq_refl X) hLn_eq))
          have e2 : zEq (zMul (zMul X (toZ ssq)) (zNeg (zSub X A))) (zMul X (zNeg (zMul (toZ ssq) (zSub X A)))) :=
            zEq_trans (zMul_assoc X (toZ ssq) (zNeg (zSub X A))) (zMul_congr (zEq_refl X) (zMul_neg_r (toZ ssq) (zSub X A)))
          refine zEq_trans (zAdd_congr e1 e2) (zEq_trans (zEq_symm (zMul_add X _ _)) (zMul_congr (zEq_refl X) ?_))
          -- (s*A0 - s*(A-A0)) + -(s*(X-A)) = s*A0 - s*(X-A0)
          have hsub_add (u v w : Z) : zEq (zAdd (zSub u v) (zNeg w)) (zSub u (zAdd v w)) := by
            dsimp [zEq, zAdd, zSub, zNeg]
            rw [Nat.add_assoc u.1 v.2 w.2, Nat.add_assoc u.2 v.1 w.1]
          exact zEq_trans (hsub_add _ _ _)
            (zSub_congr (zEq_refl _)
              (zEq_trans (zEq_symm (zMul_add (toZ ssq) (zSub A A0) (zSub X A)))
                (zMul_congr (zEq_refl (toZ ssq)) (zEq_trans (zAdd_comm (zSub A A0) (zSub X A)) (zEq_symm (zSub_eq_add_sub X A A0))))))
        -- Step 2: ssq*Δ^2 + X*(ssq*A0 - ssq*Δ) = ssq * A0^2
        have hstep2 : zEq (zAdd (zMul (toZ ssq) (zMul Δ Δ)) (zMul X (zSub (zMul (toZ ssq) A0) (zMul (toZ ssq) Δ))))
                          (zMul (toZ ssq) (zMul A0 A0)) := by
          have eX : zEq X (zAdd A0 Δ) := zEq_symm (zAdd_sub_cancel_l A0 X)
          have eF : zEq (zMul X (zSub (zMul (toZ ssq) A0) (zMul (toZ ssq) Δ)))
                        (zMul (toZ ssq) (zSub (zMul A0 A0) (zMul Δ Δ))) := by
            refine zEq_trans (zMul_congr eX (zEq_symm (zMul_sub (toZ ssq) A0 Δ))) ?_
            refine zEq_trans (zEq_symm (zMul_assoc (zAdd A0 Δ) (toZ ssq) (zSub A0 Δ))) ?_
            refine zEq_trans (zMul_congr (zMul_comm (zAdd A0 Δ) (toZ ssq)) (zEq_refl _)) ?_
            refine zEq_trans (zMul_assoc (toZ ssq) (zAdd A0 Δ) (zSub A0 Δ)) (zMul_congr (zEq_refl (toZ ssq)) ?_)
            -- (A0 + Δ)(A0 - Δ) = A0*A0 - Δ*Δ
            refine zEq_trans (zAdd_mul A0 Δ (zSub A0 Δ)) ?_
            refine zEq_trans (zAdd_congr (zMul_sub A0 A0 Δ) (zMul_sub Δ A0 Δ)) ?_
            have hcancel (u v w : Z) : zEq (zAdd (zSub u v) (zSub v w)) (zSub u w) := zEq_symm (zSub_eq_add_sub u v w)
            exact zEq_trans (zAdd_congr (zEq_refl _) (zSub_congr (zMul_comm Δ A0) (zEq_refl _))) (hcancel _ _ _)
          exact zEq_trans (zAdd_congr (zEq_refl _) eF)
            (zEq_trans (zEq_symm (zMul_add (toZ ssq) (zMul Δ Δ) (zSub (zMul A0 A0) (zMul Δ Δ))))
              (zMul_congr (zEq_refl (toZ ssq)) (zAdd_sub_cancel_l (zMul Δ Δ) (zMul A0 A0))))
        -- Step 3: ssq*A0^2 = (d*d0sq*sm)*(sm*d)
        have hstep3 : zEq (zMul (toZ ssq) (zMul A0 A0)) (zMul (zMul d (zMul (toZ d0sq) sm)) (zMul sm d)) := by
          have hsm_eq : zEq sm (zMul (zOfNat S_nat) m) := zEq_symm (zMul_ofNat S_nat ctx.M)
          have hssqm2 : zEq (zMul (toZ ssq) (zMul m m)) (zMul sm sm) :=
            zEq_trans (zMul_congr hssq_eq (zEq_refl _))
              (zEq_trans (sw (zOfNat S_nat) (zOfNat S_nat) m m) (zMul_congr (zEq_symm hsm_eq) (zEq_symm hsm_eq)))
          refine zEq_trans (zMul_congr (zEq_refl (toZ ssq))
            (zEq_trans (sw d (zMul m (toZ d0)) d (zMul m (toZ d0)))
              (zMul_congr (zEq_refl (zMul d d)) (sw m (toZ d0) m (toZ d0))))) ?_
          refine zEq_trans (zMul_congr (zEq_refl (toZ ssq)) (zMul_congr (zEq_refl (zMul d d)) (zMul_congr (zEq_refl (zMul m m)) (zEq_symm hd0sq_eq)))) ?_
          refine zEq_trans (zEq_symm (zMul_assoc (toZ ssq) (zMul d d) _)) ?_
          refine zEq_trans (zMul_congr (zMul_comm (toZ ssq) (zMul d d)) (zEq_refl _)) ?_
          refine zEq_trans (zMul_assoc (zMul d d) (toZ ssq) _) ?_
          refine zEq_trans (zMul_congr (zEq_refl (zMul d d)) (zEq_trans (zEq_symm (zMul_assoc (toZ ssq) (zMul m m) (toZ d0sq))) (zMul_congr hssqm2 (zEq_refl _)))) ?_
          refine zEq_trans (zMul_congr (zEq_refl (zMul d d)) (zMul_comm (zMul sm sm) (toZ d0sq))) ?_
          refine zEq_trans (zMul_assoc d d (zMul (toZ d0sq) (zMul sm sm))) ?_
          have hmid : zEq (zMul d (zMul (toZ d0sq) (zMul sm sm))) (zMul (zMul (toZ d0sq) sm) (zMul sm d)) :=
            zEq_trans (zEq_symm (zMul_assoc d (toZ d0sq) (zMul sm sm)))
              (zEq_trans (zMul_congr (zMul_comm d (toZ d0sq)) (zEq_refl _))
                (zEq_trans (zMul_assoc (toZ d0sq) d (zMul sm sm))
                  (zEq_trans (zMul_congr (zEq_refl (toZ d0sq)) (zEq_trans (zMul_comm d (zMul sm sm)) (zMul_assoc sm sm d)))
                    (zEq_symm (zMul_assoc (toZ d0sq) sm (zMul sm d))))))
          exact zEq_trans (zMul_congr (zEq_refl d) hmid) (zEq_symm (zMul_assoc d (zMul (toZ d0sq) sm) (zMul sm d)))
        -- Step 4: Bmid + (d*X)*(d0sq*Lq) = (d*d0sq*sm)*(n*Lres)
        have hstep4 : zEq (zAdd Bmid (zMul (zMul d X) (zMul (toZ d0sq) Lq)))
                          (zMul (zMul d (zMul (toZ d0sq) sm)) (zMul n Lres)) := by
          have e1 : zEq Bmid (zMul (zMul d (zMul (toZ d0sq) X)) (zMul m (toZ remMid))) :=
            zEq_trans (zMul_congr (zEq_refl d) (zEq_symm (zMul_assoc (toZ d0sq) X _)))
              (zEq_symm (zMul_assoc d (zMul (toZ d0sq) X) _))
          have e2 : zEq (zMul (zMul d X) (zMul (toZ d0sq) Lq)) (zMul (zMul d (zMul (toZ d0sq) X)) Lq) :=
            zEq_trans (zMul_assoc d X (zMul (toZ d0sq) Lq))
              (zEq_trans (zMul_congr (zEq_refl d)
                (zEq_trans (zEq_symm (zMul_assoc X (toZ d0sq) Lq))
                  (zMul_congr (zMul_comm X (toZ d0sq)) (zEq_refl Lq))))
                (zEq_symm (zMul_assoc d (zMul (toZ d0sq) X) Lq)))
          refine zEq_trans (zAdd_congr e1 e2) ?_
          refine zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zMul_add (zMul d (zMul (toZ d0sq) X)) Lq _)) ?_)
          refine zEq_trans (zMul_congr (zEq_refl _) (zEq_symm hLres_eq)) ?_
          exact zEq_trans (zMul_assoc d (zMul (toZ d0sq) X) Lres)
            (zEq_trans (zMul_congr (zEq_refl d)
              (zEq_trans (zMul_assoc (toZ d0sq) X Lres)
                (zMul_congr (zEq_refl (toZ d0sq)) (zMul_assoc sm n Lres))))
              (zEq_trans (zMul_congr (zEq_refl d) (zEq_symm (zMul_assoc (toZ d0sq) sm (zMul n Lres))))
                (zEq_symm (zMul_assoc d (zMul (toZ d0sq) sm) (zMul n Lres)))))
        -- Combine steps 1..4: (Q - B) + ((U - V) + W) = (Q + (U + W)) - (B + V)
        have hcomb (Q B U V W : Z) :
            zEq (zAdd (zSub Q B) (zAdd (zSub U V) W)) (zSub (zAdd Q (zAdd U W)) (zAdd B V)) := by
          dsimp [zEq, zAdd, zSub]
          have h1 : (Q.1 + B.2) + ((U.1 + V.2) + W.1) = (Q.1 + (U.1 + W.1)) + (B.2 + V.2) := by
            rw [Nat.add_assoc U.1 V.2 W.1, Nat.add_comm V.2 W.1, ← Nat.add_assoc U.1 W.1 V.2,
                Nat.add_add_add_comm Q.1 B.2 (U.1 + W.1) V.2]
          have h2 : (Q.2 + B.1) + ((U.2 + V.1) + W.2) = (Q.2 + (U.2 + W.2)) + (B.1 + V.1) := by
            rw [Nat.add_assoc U.2 V.1 W.2, Nat.add_comm V.1 W.2, ← Nat.add_assoc U.2 W.2 V.1,
                Nat.add_add_add_comm Q.2 B.1 (U.2 + W.2) V.1]
          rw [h1, h2, Nat.add_assoc (Q.1 + (U.1 + W.1)) (B.2 + V.2),
              Nat.add_comm (B.2 + V.2) ((Q.2 + (U.2 + W.2)) + (B.1 + V.1)),
              ← Nat.add_assoc (Q.1 + (U.1 + W.1))]
        refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zMul_sub (zMul d X) Ln (zMul (toZ d0sq) Lq)) (zEq_refl _))) ?_
        refine zEq_trans (hcomb _ _ _ _ _) ?_
        refine zEq_trans (zSub_congr (zEq_trans (zAdd_congr (zEq_refl _) hstep1) (zEq_trans hstep2 hstep3)) hstep4) ?_
        exact zEq_symm (zMul_sub (zMul d (zMul (toZ d0sq) sm)) (zMul sm d) (zMul n Lres))
      have hR_id : zEq (zAdd Bmid (zMul d (zMul (toZ d0sq) (zMul X (zMul m (toZ (safeDivCeil linRem d0sq)))))))
                       (zMul d (zMul (toZ d0sq) (zMul sm (zMul n (zMul m (toZ (safeDivCeil linRem d0sq + remMid))))))) := by
        refine zEq_trans (zAdd_comm _ _) ?_
        refine zEq_trans (zEq_symm (zMul_add d _ _)) (zMul_congr (zEq_refl d) ?_)
        refine zEq_trans (zEq_symm (zMul_add (toZ d0sq) _ _)) (zMul_congr (zEq_refl (toZ d0sq)) ?_)
        refine zEq_trans (zEq_symm (zMul_add X _ _)) ?_
        refine zEq_trans (zMul_congr (zEq_refl X)
          (zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_add _ _))))) ?_
        exact zMul_assoc sm n _
      have hR_id2 : zEq (zMul d (zMul (toZ d0sq) (zMul sm (zMul n (zMul m (toZ (safeDivCeil linRem d0sq + remMid)))))))
                        (zMul (zMul d (zMul (toZ d0sq) sm)) (zMul n (zMul m (toZ (safeDivCeil linRem d0sq + remMid))))) :=
        zEq_trans (zMul_congr (zEq_refl d) (zEq_symm (zMul_assoc (toZ d0sq) sm _)))
          (zEq_symm (zMul_assoc d (zMul (toZ d0sq) sm) _))
      have hK_pos : zLt (0, 0) (zMul d (zMul (toZ d0sq) sm)) :=
        zMul_pos_pos ha.1 (zMul_pos_pos hd0sq_pos hsm_pos)
      exact zAbsLe_of_mul_pos hK_pos (zAbsLe_congr hL_id (zEq_trans hR_id hR_id2) hTot)

/-! ### Box Enclosure & Variable Constructors -/

def Box4.valid (b : Box4) : Prop :=
  zLe (0, 0) (toZ b.r0) ∧ zLe (0, 0) (toZ b.r1) ∧
  zLe (0, 0) (toZ b.r2) ∧ zLe (0, 0) (toZ b.r3)

def Box4.inBox (b : Box4) (d : JointDist) : Prop :=
  zAbsLe (zSub (zOfNat (S_nat * d.p1Num false false)) (zMul (toZ b.c0) (zOfNat d.D))) (zMul (toZ b.r0) (zOfNat d.D)) ∧
  zAbsLe (zSub (zOfNat (S_nat * d.p1Num false true))  (zMul (toZ b.c1) (zOfNat d.D))) (zMul (toZ b.r1) (zOfNat d.D)) ∧
  zAbsLe (zSub (zOfNat (S_nat * d.p1Num true  false)) (zMul (toZ b.c2) (zOfNat d.D))) (zMul (toZ b.r2) (zOfNat d.D)) ∧
  zAbsLe (zSub (zOfNat (S_nat * d.p1Num true  true))  (zMul (toZ b.c3) (zOfNat d.D))) (zMul (toZ b.r3) (zOfNat d.D))

private def rPos : Int → Nat
  | Int.ofNat n   => match n with | 0 => 1 | k + 1 => k + 1
  | Int.negSucc _ => 1

private theorem rPos_pos (r : Int) : 0 < rPos r := by
  cases r with
  | ofNat n => cases n <;> exact Nat.zero_lt_succ _
  | negSucc _ => exact Nat.zero_lt_one

private def mkNoiseVar (r : Int) (other : Nat) (diff : Z) : Z :=
  match r with
  | Int.ofNat n   => match n with | 0 => (0, 0) | _ + 1 => zMul (zOfNat other) diff
  | Int.negSucc _ => (0, 0)

private theorem mkNoiseVar_spec (r : Int) (hr : zLe (0, 0) (toZ r)) (other D : Nat) (diff : Z)
    (hdiff : zAbsLe diff (zMul (toZ r) (zOfNat D))) :
    zAbsLe (mkNoiseVar r other diff) (zOfNat (rPos r * other * D)) ∧
    zEq (zMul (toZ r) (mkNoiseVar r other diff)) (zMul (zOfNat (rPos r * other)) diff) := by
  cases r with
  | negSucc n =>
    dsimp [zLe, toZ] at hr; rw [Nat.zero_add] at hr; exact False.elim (Nat.not_lt_zero n hr)
  | ofNat n =>
    cases n with
    | zero =>
      dsimp [mkNoiseVar, rPos]
      have h0 : zEq (zMul (toZ (Int.ofNat 0)) (zOfNat D)) (0, 0) := by
        dsimp [zEq, zMul, toZ, zOfNat]; rw [Nat.zero_mul]
      have hdiff0 : zEq diff (0, 0) := by
        have h := zAbsLe_congr (zEq_refl diff) h0 hdiff
        have h1 : diff.1 ≤ diff.2 := by have := h.2; dsimp [zLe] at this; rw [Nat.zero_add] at this; exact this
        have h2 : diff.2 ≤ diff.1 := by have := h.1; dsimp [zLe, zNeg] at this; rw [Nat.zero_add] at this; exact this
        dsimp [zEq]; rw [Nat.zero_add]; exact Nat.le_antisymm h1 h2
      constructor
      · refine ⟨?_, ?_⟩ <;> dsimp [zLe, zNeg, zOfNat] <;> exact Nat.zero_le _
      · have hL0 : zEq (zMul (toZ (Int.ofNat 0)) (0, 0)) (0, 0) := rfl
        have hR0 : zEq (zMul (zOfNat (1 * other)) (0, 0)) (0, 0) := rfl
        exact zEq_trans hL0 (zEq_trans (zEq_symm hR0) (zMul_congr (zEq_refl _) (zEq_symm hdiff0)))
    | succ k =>
      dsimp [mkNoiseVar, rPos]
      constructor
      · have hm := zAbsLe_mul (zAbsLe_nonneg_self (by dsimp [zLe, zOfNat]; exact Nat.zero_le _ : zLe (0, 0) (zOfNat other))) hdiff
        refine zAbsLe_congr (zEq_refl _) ?_ hm
        refine zEq_trans (zMul_congr (zEq_refl (zOfNat other)) (zMul_ofNat (k + 1) D)) (zEq_trans (zMul_ofNat other ((k + 1) * D)) ?_)
        have h : other * ((k + 1) * D) = (k + 1) * other * D := by
          rw [Nat.mul_comm other ((k + 1) * D), assoc2 (k + 1) D other, Nat.mul_comm D other, ← assoc2 (k + 1) other D]
        rw [h]; exact zEq_refl _
      · exact zEq_trans (zEq_symm (zMul_assoc (zOfNat (k + 1)) (zOfNat other) diff))
          (zMul_congr (zMul_ofNat (k + 1) other) (zEq_refl diff))

private def Box4.toCtx (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d) : NoiseCtx :=
  let R0 := rPos b.r0; let R1 := rPos b.r1; let R2 := rPos b.r2; let R3 := rPos b.r3
  let M  := R0 * R1 * R2 * R3 * d.D
  have hM : 0 < M := mul_pos2 (mul_pos2 (mul_pos2 (mul_pos2 (rPos_pos _) (rPos_pos _)) (rPos_pos _)) (rPos_pos _)) hv.1
  let d0 := zSub (zOfNat (S_nat * d.p1Num false false)) (zMul (toZ b.c0) (zOfNat d.D))
  let d1 := zSub (zOfNat (S_nat * d.p1Num false true))  (zMul (toZ b.c1) (zOfNat d.D))
  let d2 := zSub (zOfNat (S_nat * d.p1Num true  false)) (zMul (toZ b.c2) (zOfNat d.D))
  let d3 := zSub (zOfNat (S_nat * d.p1Num true  true))  (zMul (toZ b.c3) (zOfNat d.D))
  let t0 := mkNoiseVar b.r0 (R1 * R2 * R3) d0
  let t1 := mkNoiseVar b.r1 (R0 * R2 * R3) d1
  let t2 := mkNoiseVar b.r2 (R0 * R1 * R3) d2
  let t3 := mkNoiseVar b.r3 (R0 * R1 * R2) d3
  have e0 : R0 * (R1 * R2 * R3) * d.D = M := by
    dsimp [M]; rw [← assoc2 R0 (R1 * R2) R3, ← assoc2 R0 R1 R2]
  have e1 : R1 * (R0 * R2 * R3) * d.D = M := by
    dsimp [M]; rw [← assoc2 R1 (R0 * R2) R3, ← assoc2 R1 R0 R2, Nat.mul_comm R1 R0]
  have e2 : R2 * (R0 * R1 * R3) * d.D = M := by
    dsimp [M]; rw [← assoc2 R2 (R0 * R1) R3, Nat.mul_comm R2 (R0 * R1)]
  have e3 : R3 * (R0 * R1 * R2) * d.D = M := by
    dsimp [M]; rw [Nat.mul_comm R3 (R0 * R1 * R2)]
  { M := M, hM := hM, t0 := t0, t1 := t1, t2 := t2, t3 := t3,
    ht0 := by rw [← e0]; exact (mkNoiseVar_spec b.r0 hbv.1 _ d.D d0 hin.1).1,
    ht1 := by rw [← e1]; exact (mkNoiseVar_spec b.r1 hbv.2.1 _ d.D d1 hin.2.1).1,
    ht2 := by rw [← e2]; exact (mkNoiseVar_spec b.r2 hbv.2.2.1 _ d.D d2 hin.2.2.1).1,
    ht3 := by rw [← e3]; exact (mkNoiseVar_spec b.r3 hbv.2.2.2 _ d.D d3 hin.2.2.2).1 }

private theorem enc_p_var (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d) :
    let ctx := b.toCtx d hv hbv hin
    Enc ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩ (zOfNat (d.p1Num false false)) (zOfNat d.D) ∧
    Enc ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩ (zOfNat (d.p1Num false true))  (zOfNat d.D) ∧
    Enc ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩ (zOfNat (d.p1Num true  false)) (zOfNat d.D) ∧
    Enc ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩ (zOfNat (d.p1Num true  true))  (zOfNat d.D) := by
  dsimp only
  let ctx := b.toCtx d hv hbv hin
  let R0 := rPos b.r0; let R1 := rPos b.r1; let R2 := rPos b.r2; let R3 := rPos b.r3
  let K := R0 * R1 * R2 * R3
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have h0_zero (t : Z) : zEq (zMul (toZ 0) t) (0, 0) := by dsimp [zEq, zMul, toZ]; rw [Nat.zero_mul, Nat.zero_mul]
  have hM_eq : ctx.M = K * d.D := rfl
  have finish (a : SAa) (p : Nat) (c : Int)
      (hlin : zEq (a.evalLin ctx) (zAdd (zMul (zOfNat ctx.M) (toZ c)) (zMul (zOfNat K) (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))))))
      (herr : a.err = 0) : Enc ctx a (zOfNat p) (zOfNat d.D) := by
    refine ⟨hDpos, by rw [herr]; exact zLe_refl (0, 0), ?_⟩
    have hsub : zEq (zSub (zMul (zOfNat (S_nat * ctx.M)) (zOfNat p)) (zMul (zOfNat d.D) (a.evalLin ctx))) (0, 0) := by
      have h1 : zEq (zMul (zOfNat d.D) (a.evalLin ctx))
                    (zAdd (zMul (zOfNat d.D) (zMul (zOfNat ctx.M) (toZ c)))
                          (zSub (zMul (zOfNat ctx.M) (zOfNat (S_nat * p)))
                                (zMul (zOfNat d.D) (zMul (zOfNat ctx.M) (toZ c))))) := by
        refine zEq_trans (zMul_congr (zEq_refl _) hlin) (zEq_trans (zMul_add (zOfNat d.D) _ _) (zAdd_congr (zEq_refl _) ?_))
        have hDK : zEq (zMul (zOfNat d.D) (zOfNat K)) (zOfNat ctx.M) := by
          rw [hM_eq]; dsimp [zEq, zMul, zOfNat]; rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm]
        refine zEq_trans (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat K) _))
          (zEq_trans (zMul_congr hDK (zEq_refl _)) (zEq_trans (zMul_sub (zOfNat ctx.M) _ _) (zSub_congr (zEq_refl _) ?_)))
        exact zEq_trans (zMul_comm (zOfNat ctx.M) (zMul (toZ c) (zOfNat d.D)))
          (zEq_trans (zMul_assoc (toZ c) (zOfNat d.D) (zOfNat ctx.M))
            (zEq_trans (zMul_comm (toZ c) (zMul (zOfNat d.D) (zOfNat ctx.M)))
              (zEq_trans (zMul_assoc (zOfNat d.D) (zOfNat ctx.M) (toZ c)) (zEq_refl _))))
      have h2 : zEq (zMul (zOfNat d.D) (a.evalLin ctx)) (zMul (zOfNat (S_nat * ctx.M)) (zOfNat p)) :=
        zEq_trans h1 (zEq_trans (zAdd_sub_cancel_l _ _) (by
          dsimp [zEq, zMul, zOfNat]
          rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
              ← assoc2 ctx.M S_nat p, Nat.mul_comm ctx.M S_nat]))
      exact zEq_trans (zSub_congr (zEq_refl _) h2) (zSub_self _)
    have hR0 : zEq (0, 0) (zMul (zOfNat d.D) (zMul (zOfNat ctx.M) (toZ a.err))) := by
      rw [herr]; dsimp [zEq, zMul, toZ, zOfNat]
    exact zAbsLe_congr (zEq_symm hsub) hR0 ⟨zLe_refl _, zLe_refl _⟩
  refine ⟨finish _ _ b.c0 ?_ rfl, finish _ _ b.c1 ?_ rfl, finish _ _ b.c2 ?_ rfl, finish _ _ b.c3 ?_ rfl⟩
  · dsimp [SAa.evalLin]
    have hspec := (mkNoiseVar_spec b.r0 hbv.1 (R1 * R2 * R3) d.D _ hin.1).2
    have hK : R0 * (R1 * R2 * R3) = K := by dsimp [K]; rw [← assoc2 R0 (R1 * R2) R3, ← assoc2 R0 R1 R2]
    rw [hK] at hspec
    refine zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr hspec
      (zEq_trans (zAdd_congr (h0_zero _) (zEq_trans (zAdd_congr (h0_zero _) (h0_zero _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))
  · dsimp [SAa.evalLin]
    have hspec := (mkNoiseVar_spec b.r1 hbv.2.1 (R0 * R2 * R3) d.D _ hin.2.1).2
    have hK : R1 * (R0 * R2 * R3) = K := by dsimp [K]; rw [← assoc2 R1 (R0 * R2) R3, ← assoc2 R1 R0 R2, Nat.mul_comm R1 R0]
    rw [hK] at hspec
    refine zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0_zero _)
      (zEq_trans (zAdd_congr hspec (zEq_trans (zAdd_congr (h0_zero _) (h0_zero _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_l _))
  · dsimp [SAa.evalLin]
    have hspec := (mkNoiseVar_spec b.r2 hbv.2.2.1 (R0 * R1 * R3) d.D _ hin.2.2.1).2
    have hK : R2 * (R0 * R1 * R3) = K := by dsimp [K]; rw [← assoc2 R2 (R0 * R1) R3, Nat.mul_comm R2 (R0 * R1)]
    rw [hK] at hspec
    refine zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0_zero _)
      (zEq_trans (zAdd_congr (h0_zero _) (zEq_trans (zAdd_congr hspec (h0_zero _)) (zAdd_zero_r _))) (zAdd_zero_l _))) (zAdd_zero_l _))
  · dsimp [SAa.evalLin]
    have hspec := (mkNoiseVar_spec b.r3 hbv.2.2.2 (R0 * R1 * R2) d.D _ hin.2.2.2).2
    have hK : R3 * (R0 * R1 * R2) = K := by dsimp [K]; rw [Nat.mul_comm R3 (R0 * R1 * R2)]
    rw [hK] at hspec
    refine zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0_zero _)
      (zEq_trans (zAdd_congr (h0_zero _) (zEq_trans (zAdd_congr (h0_zero _) hspec) (zAdd_zero_l _))) (zAdd_zero_l _))) (zAdd_zero_l _))

/-! ## Section 4: `check20` Lagrangian Dual & Exact 6-Cycle Soundness -/

def check20Aux (Sv : Int) (b : Box4) (kS s0S s1S : Int) (a0 a1 : SAa) (m0 m1 m2 m3 tgt : Int) : Bool :=
  let mc := m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3
  let mr0 := m0 * b.r0; let mr1 := m1 * b.r1; let mr2 := m2 * b.r2; let mr3 := m3 * b.r3
  let k := kS * Sv; let s0 := s0S * Sv; let s1 := s1S * Sv
  let ms0 := m0 * Sv; let ms1 := m1 * Sv; let ms2 := m2 * Sv; let ms3 := m3 * Sv
  let rhs := tgt * Sv
  let radP (d0 d1 : Int) : Int :=
    iabs (mr0 + (a0.e0 * d0 + a1.e0 * d1) * Sv) + iabs (mr1 + (a0.e1 * d0 + a1.e1 * d1) * Sv) +
    iabs (mr2 + (a0.e2 * d0 + a1.e2 * d1) * Sv) + iabs (mr3 + (a0.e3 * d0 + a1.e3 * d1) * Sv) +
    (a0.err * iabs d0 + a1.err * iabs d1) * Sv
  let muPen := imax0 ms0 + imax0 ms1 + imax0 ms2 + imax0 ms3
  let r00 := radP 0 0
  let base := k + mc
  if !iLe rhs (base - muPen - r00) then false
  else if !iLe rhs (base + s0 + s1 - muPen - r00) then false
  else
    let rmm := radP (-1) (-1); let rm0 := radP (-1) 0; let rmp := radP (-1) 1
    let r0m := radP 0 (-1);                            let r0p := radP 0 1
    let rpm := radP 1 (-1);    let rp0 := radP 1 0;    let rpp := radP 1 1
    let a0c := a0.c0 * Sv; let a1c := a1.c0 * Sv
    let x0m := s0 - a0c - ms0; let x00 := imin 0 (s0 - ms0 - ms2); let x0p := a0c - ms2
    let x1m := s1 - a1c - ms1; let x10 := imin 0 (s1 - ms1 - ms3); let x1p := a1c - ms3
    if !(iLe rhs (base + x0m + x1m - rmm) && iLe rhs (base + x0m + x10 - rm0) && iLe rhs (base + x0m + x1p - rmp) &&
         iLe rhs (base + x00 + x1m - r0m) && iLe rhs (base + x00 + x10 - r00) && iLe rhs (base + x00 + x1p - r0p) &&
         iLe rhs (base + x0p + x1m - rpm) && iLe rhs (base + x0p + x10 - rp0) && iLe rhs (base + x0p + x1p - rpp))
    then false
    else
      let y0m := s0 - a0c - ms2; let y00 := imin s0 (-ms0 - ms2); let y0p := a0c - ms0
      let y1m := s1 - a1c - ms3; let y10 := imin s1 (-ms1 - ms3); let y1p := a1c - ms1
      iLe rhs (base + y0m + y1m - rmm) && iLe rhs (base + y0m + y10 - rm0) && iLe rhs (base + y0m + y1p - rmp) &&
      iLe rhs (base + y00 + y1m - r0m) && iLe rhs (base + y00 + y10 - r00) && iLe rhs (base + y00 + y1p - r0p) &&
      iLe rhs (base + y0p + y1m - rpm) && iLe rhs (base + y0p + y10 - rp0) && iLe rhs (base + y0p + y1p - rpp)

def check20 (b : Box4) (kS s0S s1S : Int) (a0 a1 : SAa) (m0 m1 m2 m3 tgt : Int) : Bool :=
  check20Aux S b kS s0S s1S a0 a1 m0 m1 m2 m3 tgt

private def boolZ (b : Bool) : Z := if b then (1, 0) else (0, 0)
private def boolInt : Bool → Int
  | true  => 1
  | false => 0

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

private theorem not_bool_eq_false {a : Bool} (h : (!a) = false) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

private theorem zLe_sub_of_le_add {a b c : Z} (h : zLe a (zSub b c)) : zLe (zAdd a c) b :=
  zLe_congr (zEq_refl _) (zAdd_sub_cancel b c) (zLe_add h (zLe_refl c))

private theorem zLe_of_add_neg_le {a b c : Z} (h : zLe (zSub a b) c) : zLe a (zAdd b c) :=
  zLe_congr (zAdd_sub_cancel_l b a) (zEq_refl _) (zLe_add (zLe_refl b) h)

private theorem zSub_le_of_le_add {a b c : Z} (h : zLe a (zAdd b c)) : zLe (zSub a c) b :=
  zLe_add_cancel_r (c := c) (zLe_congr (zEq_symm (zAdd_sub_cancel a c)) (zEq_refl _) h)

private theorem check20_rad_bound (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d)
    (a0 a1 : SAa) (A0n A1n Ad : Z)
    (ha0 : Enc (b.toCtx d hv hbv hin) a0 A0n Ad)
    (ha1 : Enc (b.toCtx d hv hbv hin) a1 A1n Ad)
    (m0 m1 m2 m3 d0 d1 : Int) :
    let mc := m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3
    let rad :=
      iabs (m0 * b.r0 + (a0.e0 * d0 + a1.e0 * d1) * S) +
      iabs (m1 * b.r1 + (a0.e1 * d0 + a1.e1 * d1) * S) +
      iabs (m2 * b.r2 + (a0.e2 * d0 + a1.e2 * d1) * S) +
      iabs (m3 * b.r3 + (a0.e3 * d0 + a1.e3 * d1) * S) +
      (a0.err * iabs d0 + a1.err * iabs d1) * S
    zLe (zMul Ad (zMul (zOfNat d.D) (toZ (mc + (a0.c0 * d0 + a1.c0 * d1) * S - rad))))
        (zAdd (zMul Ad (zMul (zOfNat S_nat)
                (zAdd (zMul (toZ m0) (zOfNat (d.p1Num false false)))
                  (zAdd (zMul (toZ m1) (zOfNat (d.p1Num false true)))
                    (zAdd (zMul (toZ m2) (zOfNat (d.p1Num true  false)))
                          (zMul (toZ m3) (zOfNat (d.p1Num true  true))))))))
              (zMul (zOfNat (S_nat * S_nat)) (zMul (zOfNat d.D)
                (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n))))) := by
  dsimp only
  let ctx := b.toCtx d hv hbv hin
  let m := zOfNat ctx.M
  let sm := zOfNat (S_nat * ctx.M)
  let sZ := zOfNat S_nat
  let dZ := zOfNat d.D
  have hMpos : zLt (0, 0) m := zLt_ofNat_pos ctx.hM
  have hDpos : zLt (0, 0) dZ := zLt_ofNat_pos hv.1
  have hSpos : zLt (0, 0) sZ := zLt_ofNat_pos (by decide)
  have hAd_nn := zLe_of_zLt ha0.1
  have hD_nn  := zLe_of_zLt hDpos
  have hS_nn  := zLe_of_zLt hSpos
  -- From enc_p_var: D * evalLin(p_k) = S * M * p_k
  obtain ⟨hp0, hp1, hp2, hp3⟩ := enc_p_var b d hv hbv hin
  have hp_eq (a : SAa) (p : Nat) (hp : Enc ctx a (zOfNat p) dZ) (herr : a.err = 0) :
      zEq (zMul dZ (a.evalLin ctx)) (zMul sm (zOfNat p)) := by
    have h0 : zEq (zMul dZ (zMul m (toZ a.err))) (0, 0) := by rw [herr]; dsimp [zEq, zMul, toZ, m, dZ]
    have hz := zAbsLe_congr (zEq_refl _) h0 hp.2.2
    have h1 : (zSub (zMul sm (zOfNat p)) (zMul dZ (a.evalLin ctx))).1 ≤
              (zSub (zMul sm (zOfNat p)) (zMul dZ (a.evalLin ctx))).2 := by
      have := hz.2; dsimp [zLe] at this; rw [Nat.zero_add] at this; exact this
    have h2 : (zSub (zMul sm (zOfNat p)) (zMul dZ (a.evalLin ctx))).2 ≤
              (zSub (zMul sm (zOfNat p)) (zMul dZ (a.evalLin ctx))).1 := by
      have := hz.1; dsimp [zLe, zNeg] at this; rw [Nat.zero_add] at this; exact this
    have heq := Nat.le_antisymm h1 h2
    dsimp [zSub] at heq; dsimp [zEq]; rw [Nat.add_comm]; exact heq.symm
  have ep0 := hp_eq _ _ hp0 rfl
  have ep1 := hp_eq _ _ hp1 rfl
  have ep2 := hp_eq _ _ hp2 rfl
  have ep3 := hp_eq _ _ hp3 rfl
  -- Linear noise deviation bound for the combined form
  let c0 := m0 * b.r0 + (a0.e0 * d0 + a1.e0 * d1) * S
  let c1 := m1 * b.r1 + (a0.e1 * d0 + a1.e1 * d1) * S
  let c2 := m2 * b.r2 + (a0.e2 * d0 + a1.e2 * d1) * S
  let c3 := m3 * b.r3 + (a0.e3 * d0 + a1.e3 * d1) * S
  have hc_lin : zAbsLe
      (zAdd (zMul (toZ c0) ctx.t0) (zAdd (zMul (toZ c1) ctx.t1) (zAdd (zMul (toZ c2) ctx.t2) (zMul (toZ c3) ctx.t3))))
      (zMul m (toZ (iabs c0 + iabs c1 + iabs c2 + iabs c3))) := by
    have b0 := zAbsLe_mul (zAbsLe_iabs c0) ctx.ht0
    have b1 := zAbsLe_mul (zAbsLe_iabs c1) ctx.ht1
    have b2 := zAbsLe_mul (zAbsLe_iabs c2) ctx.ht2
    have b3 := zAbsLe_mul (zAbsLe_iabs c3) ctx.ht3
    have bsum := zAbsLe_add b0 (zAbsLe_add b1 (zAbsLe_add b2 b3))
    refine zAbsLe_congr (zEq_refl _) ?_ bsum
    refine zEq_trans (zAdd_congr (zMul_comm _ m) (zAdd_congr (zMul_comm _ m) (zAdd_congr (zMul_comm _ m) (zMul_comm _ m)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _)))) ?_
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _))) ?_
    exact zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_sum4 _ _ _ _)))
  -- Error bounds from ha0 and ha1 scaled by S * d0 and S * d1
  have he0_raw := zAbsLe_mul (zAbsLe_mul (zAbsLe_nonneg_self hS_nn) (zAbsLe_iabs d0)) ha0.2.2
  have he1_raw := zAbsLe_mul (zAbsLe_mul (zAbsLe_nonneg_self hS_nn) (zAbsLe_iabs d1)) ha1.2.2
  have he01_raw := zAbsLe_add he0_raw he1_raw
  have he_rhs : zEq (zAdd (zMul (zMul sZ (toZ (iabs d0))) (zMul Ad (zMul m (toZ a0.err))))
                          (zMul (zMul sZ (toZ (iabs d1))) (zMul Ad (zMul m (toZ a1.err)))))
                    (zMul Ad (zMul m (toZ ((a0.err * iabs d0 + a1.err * iabs d1) * S)))) := by
    have h1 (ea da : Int) : zEq (zMul (zMul sZ (toZ (iabs da))) (zMul Ad (zMul m (toZ ea))))
                                (zMul Ad (zMul m (zMul (toZ (ea * iabs da)) sZ))) := by
      refine zEq_trans (zMul_comm _ _) (zEq_trans (zMul_assoc Ad (zMul m (toZ ea)) _) (zMul_congr (zEq_refl Ad) ?_))
      refine zEq_trans (zMul_assoc m (toZ ea) _) (zMul_congr (zEq_refl m) ?_)
      exact zEq_trans (zMul_congr (zEq_refl (toZ ea)) (zMul_comm sZ (toZ (iabs da))))
        (zEq_trans (zEq_symm (zMul_assoc (toZ ea) (toZ (iabs da)) sZ)) (zMul_congr (zEq_symm (toZ_mul ea (iabs da))) (zEq_refl sZ)))
    refine zEq_trans (zAdd_congr (h1 a0.err d0) (h1 a1.err d1)) ?_
    refine zEq_trans (zEq_symm (zMul_add Ad _ _)) (zMul_congr (zEq_refl Ad) ?_)
    refine zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) ?_)
    exact zEq_trans (zEq_symm (zAdd_mul _ _ sZ))
      (zEq_trans (zMul_congr (zEq_symm (toZ_add _ _)) (zEq_refl sZ)) (zEq_symm (toZ_mul _ S)))
  have he01 := zAbsLe_congr (zEq_refl _) he_rhs he01_raw
  -- Combine hc_lin (scaled by Ad) + he01!
  have hc_lin_Ad := zAbsLe_mul (zAbsLe_nonneg_self hAd_nn) hc_lin
  have hcomb := zAbsLe_add hc_lin_Ad he01
  -- Extract lower bound: -(Ad*m*rad) ≤ Ad*(c0*t0+..+c3*t3) + S*d0*(sm*A0n - Ad*L0) + S*d1*(sm*A1n - Ad*L1)
  have hrad_eq : zEq (zAdd (zMul Ad (zMul m (toZ (iabs c0 + iabs c1 + iabs c2 + iabs c3))))
                           (zMul Ad (zMul m (toZ ((a0.err * iabs d0 + a1.err * iabs d1) * S)))))
                     (zMul Ad (zMul m (toZ (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S)))) :=
    zEq_trans (zEq_symm (zMul_add Ad _ _))
      (zMul_congr (zEq_refl Ad) (zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_add _ _)))))
  have hlo_M : zLe (zMul Ad (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S -
                     (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S)))))
                   (zAdd (zMul Ad (zAdd (zMul (toZ m0) (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩))
                                    (zAdd (zMul (toZ m1) (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩))
                                      (zAdd (zMul (toZ m2) (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩))
                                            (zMul (toZ m3) (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩))))))
                         (zMul (zMul sZ sm) (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n)))) := by
    let baseC := zMul Ad (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S)))
    have hstep := zLe_add (zLe_refl baseC) (zAbsLe_congr (zEq_refl _) hrad_eq hcomb).1
    have hL : zEq (zAdd baseC (zNeg (zMul Ad (zMul m (toZ (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S))))))
                  (zMul Ad (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S -
                    (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S))))) :=
      zEq_trans (zEq_symm (zMul_sub Ad _ _))
        (zMul_congr (zEq_refl Ad) (zEq_trans (zEq_symm (zMul_sub m _ _)) (zMul_congr (zEq_refl m) (zEq_symm (toZ_sub _ _)))))
    -- Now prove the exact RHS identity:
    -- baseC + Ad*(c0*t0+..+c3*t3) + S*d0*(sm*A0n - Ad*L0) + S*d1*(sm*A1n - Ad*L1)
    -- = Ad*(m0*Lp0 + m1*Lp1 + m2*Lp2 + m3*Lp3) + S*sm*(d0*A0n + d1*A1n)
    have hR : zEq (zAdd baseC
                    (zAdd (zMul Ad (zAdd (zMul (toZ c0) ctx.t0) (zAdd (zMul (toZ c1) ctx.t1) (zAdd (zMul (toZ c2) ctx.t2) (zMul (toZ c3) ctx.t3)))))
                          (zAdd (zMul (zMul sZ (toZ d0)) (zSub (zMul sm A0n) (zMul Ad (a0.evalLin ctx))))
                                (zMul (zMul sZ (toZ d1)) (zSub (zMul sm A1n) (zMul Ad (a1.evalLin ctx)))))))
                  (zAdd (zMul Ad (zAdd (zMul (toZ m0) (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩))
                                   (zAdd (zMul (toZ m1) (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩))
                                     (zAdd (zMul (toZ m2) (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩))
                                           (zMul (toZ m3) (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩))))))
                        (zMul (zMul sZ sm) (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n)))) := by
      -- Key linear decomposition:
      -- m*(mc + (a0.c0*d0 + a1.c0*d1)*S) + (c0*t0 + c1*t1 + c2*t2 + c3*t3)
      -- = (m0*Lp0 + m1*Lp1 + m2*Lp2 + m3*Lp3) + S*d0*L0 + S*d1*L1
      have h0z (t : Z) : zEq (zMul (toZ 0) t) (0, 0) := by dsimp [zEq, zMul, toZ]; rw [Nat.zero_mul, Nat.zero_mul]
      have hLp0 : zEq (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩) (zAdd (zMul m (toZ b.c0)) (zMul (toZ b.r0) ctx.t0)) := by
        dsimp [SAa.evalLin]
        exact zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (h0z _) (h0z _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))
      have hLp1 : zEq (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩) (zAdd (zMul m (toZ b.c1)) (zMul (toZ b.r1) ctx.t1)) := by
        dsimp [SAa.evalLin]
        exact zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0z _) (h0z _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_l _))
      have hLp2 : zEq (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩) (zAdd (zMul m (toZ b.c2)) (zMul (toZ b.r2) ctx.t2)) := by
        dsimp [SAa.evalLin]
        exact zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (zEq_refl _) (h0z _)) (zAdd_zero_r _))) (zAdd_zero_l _))) (zAdd_zero_l _))
      have hLp3 : zEq (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩) (zAdd (zMul m (toZ b.c3)) (zMul (toZ b.r3) ctx.t3)) := by
        dsimp [SAa.evalLin]
        exact zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (h0z _) (zEq_trans (zAdd_congr (h0z _) (zEq_refl _)) (zAdd_zero_l _))) (zAdd_zero_l _))) (zAdd_zero_l _))
      have hck (mk rk e0k e1k : Int) (tk : Z) :
          zEq (zMul (toZ (mk * rk + (e0k * d0 + e1k * d1) * S)) tk)
              (zAdd (zMul (toZ mk) (zMul (toZ rk) tk))
                (zAdd (zMul (zMul sZ (toZ d0)) (zMul (toZ e0k) tk))
                      (zMul (zMul sZ (toZ d1)) (zMul (toZ e1k) tk)))) := by
        have h1 : zEq (toZ (mk * rk + (e0k * d0 + e1k * d1) * S))
                      (zAdd (zMul (toZ mk) (toZ rk))
                        (zAdd (zMul (zMul sZ (toZ d0)) (toZ e0k)) (zMul (zMul sZ (toZ d1)) (toZ e1k)))) := by
          refine zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul mk rk) ?_)
          refine zEq_trans (toZ_mul _ S) (zEq_trans (zMul_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul e0k d0) (toZ_mul e1k d1))) (zEq_refl sZ)) ?_)
          refine zEq_trans (zAdd_mul _ _ sZ) (zAdd_congr ?_ ?_)
          · exact zEq_trans (zMul_comm _ sZ) (zEq_trans (zEq_symm (zMul_assoc sZ (toZ e0k) (toZ d0)))
              (zEq_trans (zMul_assoc sZ (toZ e0k) (toZ d0))
                (zEq_trans (zMul_congr (zEq_refl sZ) (zMul_comm (toZ e0k) (toZ d0))) (zEq_symm (zMul_assoc sZ (toZ d0) (toZ e0k))))))
          · exact zEq_trans (zMul_comm _ sZ) (zEq_trans (zMul_congr (zEq_refl sZ) (zMul_comm (toZ e1k) (toZ d1))) (zEq_symm (zMul_assoc sZ (toZ d1) (toZ e1k))))
        exact zEq_trans (zMul_congr h1 (zEq_refl tk))
          (zEq_trans (zAdd_mul _ _ tk) (zAdd_congr (zMul_assoc _ _ tk)
            (zEq_trans (zAdd_mul _ _ tk) (zAdd_congr (zMul_assoc _ _ tk) (zMul_assoc _ _ tk)))))
      have hconst : zEq (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S)))
                        (zAdd (zAdd (zMul (toZ m0) (zMul m (toZ b.c0)))
                                (zAdd (zMul (toZ m1) (zMul m (toZ b.c1)))
                                  (zAdd (zMul (toZ m2) (zMul m (toZ b.c2)))
                                        (zMul (toZ m3) (zMul m (toZ b.c3))))))
                              (zAdd (zMul (zMul sZ (toZ d0)) (zMul m (toZ a0.c0)))
                                    (zMul (zMul sZ (toZ d1)) (zMul m (toZ a1.c0))))) := by
        have h1 : zEq (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3))
                      (zAdd (zMul (toZ m0) (toZ b.c0))
                        (zAdd (zMul (toZ m1) (toZ b.c1))
                          (zAdd (zMul (toZ m2) (toZ b.c2)) (zMul (toZ m3) (toZ b.c3))))) :=
          zEq_trans (toZ_sum4 _ _ _ _) (zAdd_congr (toZ_mul m0 b.c0) (zAdd_congr (toZ_mul m1 b.c1) (zAdd_congr (toZ_mul m2 b.c2) (toZ_mul m3 b.c3))))
        have hm_c (x y : Z) : zEq (zMul m (zMul x y)) (zMul x (zMul m y)) :=
          zEq_trans (zEq_symm (zMul_assoc m x y)) (zEq_trans (zMul_congr (zMul_comm m x) (zEq_refl y)) (zMul_assoc x m y))
        refine zEq_trans (zMul_congr (zEq_refl m) (toZ_add _ _)) (zEq_trans (zMul_add m _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (zMul_congr (zEq_refl m) h1) ?_
          exact zEq_trans (zMul_add m _ _) (zAdd_congr (hm_c _ _)
            (zEq_trans (zMul_add m _ _) (zAdd_congr (hm_c _ _)
              (zEq_trans (zMul_add m _ _) (zAdd_congr (hm_c _ _) (hm_c _ _))))))
        · refine zEq_trans (zMul_congr (zEq_refl m) (zEq_trans (toZ_mul _ S)
            (zEq_trans (zMul_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul a0.c0 d0) (toZ_mul a1.c0 d1))) (zEq_refl sZ))
              (zAdd_mul _ _ sZ)))) ?_
          refine zEq_trans (zMul_add m _ _) (zAdd_congr ?_ ?_)
          · exact zEq_trans (zMul_congr (zEq_refl m) (zEq_trans (zMul_comm _ sZ)
              (zEq_trans (zMul_congr (zEq_refl sZ) (zMul_comm (toZ a0.c0) (toZ d0))) (zEq_symm (zMul_assoc sZ (toZ d0) (toZ a0.c0)))))) (hm_c _ _)
          · exact zEq_trans (zMul_congr (zEq_refl m) (zEq_trans (zMul_comm _ sZ)
              (zEq_trans (zMul_congr (zEq_refl sZ) (zMul_comm (toZ a1.c0) (toZ d1))) (zEq_symm (zMul_assoc sZ (toZ d1) (toZ a1.c0)))))) (hm_c _ _)
      have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
        dsimp [zEq, zAdd]
        rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
      have hinner : zEq (zAdd (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S)))
                              (zAdd (zMul (toZ c0) ctx.t0) (zAdd (zMul (toZ c1) ctx.t1) (zAdd (zMul (toZ c2) ctx.t2) (zMul (toZ c3) ctx.t3)))))
                        (zAdd (zAdd (zMul (toZ m0) (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩))
                                (zAdd (zMul (toZ m1) (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩))
                                  (zAdd (zMul (toZ m2) (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩))
                                        (zMul (toZ m3) (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩)))))
                              (zAdd (zMul (zMul sZ (toZ d0)) (a0.evalLin ctx))
                                    (zMul (zMul sZ (toZ d1)) (a1.evalLin ctx)))) := by
        -- Group the 4 noise terms into (m_k*r_k*t_k) + (S*d0*a0_e + S*d1*a1_e)
        have hnoise : zEq (zAdd (zMul (toZ c0) ctx.t0) (zAdd (zMul (toZ c1) ctx.t1) (zAdd (zMul (toZ c2) ctx.t2) (zMul (toZ c3) ctx.t3))))
                          (zAdd (zAdd (zMul (toZ m0) (zMul (toZ b.r0) ctx.t0))
                                  (zAdd (zMul (toZ m1) (zMul (toZ b.r1) ctx.t1))
                                    (zAdd (zMul (toZ m2) (zMul (toZ b.r2) ctx.t2))
                                          (zMul (toZ m3) (zMul (toZ b.r3) ctx.t3)))))
                                (zAdd (zMul (zMul sZ (toZ d0)) (zAdd (zMul (toZ a0.e0) ctx.t0) (zAdd (zMul (toZ a0.e1) ctx.t1) (zAdd (zMul (toZ a0.e2) ctx.t2) (zMul (toZ a0.e3) ctx.t3)))))
                                      (zMul (zMul sZ (toZ d1)) (zAdd (zMul (toZ a1.e0) ctx.t0) (zAdd (zMul (toZ a1.e1) ctx.t1) (zAdd (zMul (toZ a1.e2) ctx.t2) (zMul (toZ a1.e3) ctx.t3))))))) := by
          refine zEq_trans (zAdd_congr (hck m0 b.r0 a0.e0 a1.e0 ctx.t0)
            (zAdd_congr (hck m1 b.r1 a0.e1 a1.e1 ctx.t1)
              (zAdd_congr (hck m2 b.r2 a0.e2 a1.e2 ctx.t2) (hck m3 b.r3 a0.e3 a1.e3 ctx.t3)))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _)) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr (zEq_refl _) ?_))
          refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (hsw4 _ _ _ _)) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
          · refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add _ _ _)))) ?_
            exact zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add _ _ _))) (zEq_symm (zMul_add _ _ _))
          · refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add _ _ _)))) ?_
            exact zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add _ _ _))) (zEq_symm (zMul_add _ _ _))
        refine zEq_trans (zAdd_congr hconst hnoise) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (hsw4 _ _ _ _) (zAdd_congr (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm hLp0))) ?_)
          refine zEq_trans (hsw4 _ _ _ _) (zAdd_congr (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm hLp1))) ?_)
          exact zEq_trans (hsw4 _ _ _ _) (zAdd_congr
            (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm hLp2)))
            (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm hLp3))))
        · exact zEq_trans (hsw4 _ _ _ _) (zAdd_congr (zEq_symm (zMul_add _ _ _)) (zEq_symm (zMul_add _ _ _)))
      -- Now multiply hinner by Ad and cancel Ad * (S*d0*L0 + S*d1*L1)!
      have hAd_in := zEq_trans (zEq_symm (zMul_add Ad _ _)) (zEq_trans (zMul_congr (zEq_refl Ad) hinner) (zMul_add Ad _ _))
      have htail : zEq (zAdd (zMul Ad (zAdd (zMul (zMul sZ (toZ d0)) (a0.evalLin ctx)) (zMul (zMul sZ (toZ d1)) (a1.evalLin ctx))))
                             (zAdd (zMul (zMul sZ (toZ d0)) (zSub (zMul sm A0n) (zMul Ad (a0.evalLin ctx))))
                                   (zMul (zMul sZ (toZ d1)) (zSub (zMul sm A1n) (zMul Ad (a1.evalLin ctx))))))
                       (zMul (zMul sZ sm) (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n))) := by
        have h1 (dk : Int) (Lk An : Z) :
            zEq (zAdd (zMul Ad (zMul (zMul sZ (toZ dk)) Lk)) (zMul (zMul sZ (toZ dk)) (zSub (zMul sm An) (zMul Ad Lk))))
                (zMul (zMul sZ sm) (zMul (toZ dk) An)) := by
          have e1 : zEq (zMul Ad (zMul (zMul sZ (toZ dk)) Lk)) (zMul (zMul sZ (toZ dk)) (zMul Ad Lk)) :=
            zEq_trans (zEq_symm (zMul_assoc Ad _ Lk)) (zEq_trans (zMul_congr (zMul_comm Ad _) (zEq_refl Lk)) (zMul_assoc _ Ad Lk))
          refine zEq_trans (zAdd_congr e1 (zEq_refl _)) (zEq_trans (zEq_symm (zMul_add _ _ _)) ?_)
          refine zEq_trans (zMul_congr (zEq_refl _) (zAdd_sub_cancel_l (zMul Ad Lk) (zMul sm An))) ?_
          exact zEq_trans (zMul_assoc sZ (toZ dk) (zMul sm An))
            (zEq_trans (zMul_congr (zEq_refl sZ)
              (zEq_trans (zEq_symm (zMul_assoc (toZ dk) sm An))
                (zEq_trans (zMul_congr (zMul_comm (toZ dk) sm) (zEq_refl An)) (zMul_assoc sm (toZ dk) An))))
              (zEq_symm (zMul_assoc sZ sm (zMul (toZ dk) An))))
        refine zEq_trans (zAdd_congr (zMul_add Ad _ _) (zEq_refl _)) ?_
        exact zEq_trans (hsw4 _ _ _ _) (zEq_trans (zAdd_congr (h1 d0 (a0.evalLin ctx) A0n) (h1 d1 (a1.evalLin ctx) A1n)) (zEq_symm (zMul_add _ _ _)))
      exact zEq_trans (zEq_symm (zAdd_assoc baseC _ _))
        (zEq_trans (zAdd_congr hAd_in (zEq_refl _)) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) htail)))
    exact zLe_congr hL hR hstep
  -- Multiply hlo_M by D > 0, substitute ep0..ep3, and cancel M > 0!
  have hD_lo := zMul_le_mul_nonneg hD_nn hlo_M
  have hL_D : zEq (zMul dZ (zMul Ad (zMul m (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S -
                    (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S))))))
                  (zMul m (zMul Ad (zMul dZ (toZ (m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3 + (a0.c0 * d0 + a1.c0 * d1) * S -
                    (iabs c0 + iabs c1 + iabs c2 + iabs c3 + (a0.err * iabs d0 + a1.err * iabs d1) * S)))))) := by
    refine zEq_trans (zEq_symm (zMul_assoc dZ Ad _)) (zEq_trans (zMul_congr (zMul_comm dZ Ad) (zEq_refl _)) ?_)
    refine zEq_trans (zMul_assoc Ad dZ _) (zEq_trans (zMul_congr (zEq_refl Ad)
      (zEq_trans (zEq_symm (zMul_assoc dZ m _)) (zEq_trans (zMul_congr (zMul_comm dZ m) (zEq_refl _)) (zMul_assoc m dZ _)))) ?_)
    exact zEq_trans (zEq_symm (zMul_assoc Ad m _)) (zEq_trans (zMul_congr (zMul_comm Ad m) (zEq_refl _)) (zMul_assoc m Ad _))
  have hR_D : zEq (zMul dZ (zAdd (zMul Ad (zAdd (zMul (toZ m0) (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩))
                                            (zAdd (zMul (toZ m1) (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩))
                                              (zAdd (zMul (toZ m2) (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩))
                                                    (zMul (toZ m3) (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩))))))
                                 (zMul (zMul sZ sm) (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n)))))
                  (zMul m (zAdd (zMul Ad (zMul sZ (zAdd (zMul (toZ m0) (zOfNat (d.p1Num false false)))
                                                    (zAdd (zMul (toZ m1) (zOfNat (d.p1Num false true)))
                                                      (zAdd (zMul (toZ m2) (zOfNat (d.p1Num true false)))
                                                            (zMul (toZ m3) (zOfNat (d.p1Num true true))))))))
                                (zMul (zOfNat (S_nat * S_nat)) (zMul dZ (zAdd (zMul (toZ d0) A0n) (zMul (toZ d1) A1n)))))) := by
    have hsm_eq : zEq sm (zMul m sZ) := zEq_trans (zEq_symm (zMul_ofNat S_nat ctx.M)) (zMul_comm sZ m)
    have hp_sub (mk : Int) (ak : SAa) (pk : Nat) (ep : zEq (zMul dZ (ak.evalLin ctx)) (zMul sm (zOfNat pk))) :
        zEq (zMul dZ (zMul (toZ mk) (ak.evalLin ctx))) (zMul m (zMul sZ (zMul (toZ mk) (zOfNat pk)))) := by
      refine zEq_trans (zEq_symm (zMul_assoc dZ (toZ mk) _))
        (zEq_trans (zMul_congr (zMul_comm dZ (toZ mk)) (zEq_refl _))
          (zEq_trans (zMul_assoc (toZ mk) dZ _) (zEq_trans (zMul_congr (zEq_refl (toZ mk)) ep) ?_)))
      refine zEq_trans (zEq_symm (zMul_assoc (toZ mk) sm _))
        (zEq_trans (zMul_congr (zMul_comm (toZ mk) sm) (zEq_refl _))
          (zEq_trans (zMul_assoc sm (toZ mk) _) (zEq_trans (zMul_congr hsm_eq (zEq_refl _)) (zMul_assoc m sZ _))))
    refine zEq_trans (zMul_add dZ _ _) (zEq_trans (zAdd_congr ?_ ?_) (zEq_symm (zMul_add m _ _)))
    · refine zEq_trans (zEq_symm (zMul_assoc dZ Ad _)) (zEq_trans (zMul_congr (zMul_comm dZ Ad) (zEq_refl _)) (zEq_trans (zMul_assoc Ad dZ _) ?_))
      have hsum : zEq (zMul dZ (zAdd (zMul (toZ m0) (SAa.evalLin ctx ⟨b.c0, b.r0, 0, 0, 0, 0⟩))
                                 (zAdd (zMul (toZ m1) (SAa.evalLin ctx ⟨b.c1, 0, b.r1, 0, 0, 0⟩))
                                   (zAdd (zMul (toZ m2) (SAa.evalLin ctx ⟨b.c2, 0, 0, b.r2, 0, 0⟩))
                                         (zMul (toZ m3) (SAa.evalLin ctx ⟨b.c3, 0, 0, 0, b.r3, 0⟩))))))
                      (zMul m (zMul sZ (zAdd (zMul (toZ m0) (zOfNat (d.p1Num false false)))
                                         (zAdd (zMul (toZ m1) (zOfNat (d.p1Num false true)))
                                           (zAdd (zMul (toZ m2) (zOfNat (d.p1Num true false)))
                                                 (zMul (toZ m3) (zOfNat (d.p1Num true true)))))))) := by
        refine zEq_trans (zMul_add dZ _ _) (zAdd_congr (hp_sub m0 _ _ ep0)
          (zEq_trans (zMul_add dZ _ _) (zAdd_congr (hp_sub m1 _ _ ep1)
            (zEq_trans (zMul_add dZ _ _) (zAdd_congr (hp_sub m2 _ _ ep2) (hp_sub m3 _ _ ep3)))))) |> fun h =>
            zEq_trans h (zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _))))
              (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add m _ _)))
                (zEq_trans (zEq_symm (zMul_add m _ _)) (zMul_congr (zEq_refl m)
                  (zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add sZ _ _))))
                    (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add sZ _ _))) (zEq_symm (zMul_add sZ _ _))))))))
      exact zEq_trans (zMul_congr (zEq_refl Ad) hsum)
        (zEq_trans (zEq_symm (zMul_assoc Ad m _)) (zEq_trans (zMul_congr (zMul_comm Ad m) (zEq_refl _)) (zMul_assoc m Ad _)))
    · have hss : zEq (zMul sZ sm) (zMul m (zOfNat (S_nat * S_nat))) :=
        zEq_trans (zMul_congr (zEq_refl sZ) hsm_eq)
          (zEq_trans (zEq_symm (zMul_assoc sZ m sZ))
            (zEq_trans (zMul_congr (zMul_comm sZ m) (zEq_refl sZ))
              (zEq_trans (zMul_assoc m sZ sZ) (zMul_congr (zEq_refl m) (zMul_ofNat S_nat S_nat)))))
      exact zEq_trans (zMul_congr (zEq_refl dZ) (zMul_congr hss (zEq_refl _)))
        (zEq_trans (zEq_symm (zMul_assoc dZ (zMul m (zOfNat (S_nat * S_nat))) _))
          (zEq_trans (zMul_congr (zMul_comm dZ (zMul m (zOfNat (S_nat * S_nat)))) (zEq_refl _))
            (zEq_trans (zMul_congr (zMul_assoc m (zOfNat (S_nat * S_nat)) dZ) (zEq_refl _))
              (zEq_trans (zMul_assoc m (zMul (zOfNat (S_nat * S_nat)) dZ) _)
                (zMul_congr (zEq_refl m) (zMul_assoc (zOfNat (S_nat * S_nat)) dZ _))))))
  exact zLe_of_mul_pos hMpos (zLe_congr hL_D hR_D hD_lo)

private theorem check20Aux_table_int (Sv : Int) (b : Box4) (kS s0S s1S : Int) (a0 a1 : SAa) (m0 m1 m2 m3 tgt : Int)
    (hchk : check20Aux Sv b kS s0S s1S a0 a1 m0 m1 m2 m3 tgt = true) (t : PureMooreTable) :
    let u00 := boolInt (t.upd false false); let u01 := boolInt (t.upd false true)
    let u10 := boolInt (t.upd true  false); let u11 := boolInt (t.upd true  true)
    let z00 := boolInt (routeIsZero (t.read (t.upd false false)))
    let z01 := boolInt (routeIsZero (t.read (t.upd false true)))
    let z10 := boolInt (routeIsZero (t.read (t.upd true  false)))
    let z11 := boolInt (routeIsZero (t.read (t.upd true  true)))
    let d0 := z10 - z00; let d1 := z11 - z01
    let mc := m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3
    let rad :=
      iabs (m0 * b.r0 + (a0.e0 * d0 + a1.e0 * d1) * Sv) +
      iabs (m1 * b.r1 + (a0.e1 * d0 + a1.e1 * d1) * Sv) +
      iabs (m2 * b.r2 + (a0.e2 * d0 + a1.e2 * d1) * Sv) +
      iabs (m3 * b.r3 + (a0.e3 * d0 + a1.e3 * d1) * Sv) +
      (a0.err * iabs d0 + a1.err * iabs d1) * Sv
    zLe (toZ (tgt * Sv))
        (zAdd (toZ (kS * Sv + s0S * Sv * z00 + s1S * Sv * z01 -
                    m0 * Sv * u00 - m1 * Sv * u01 - m2 * Sv * u10 - m3 * Sv * u11))
              (toZ (mc + (a0.c0 * d0 + a1.c0 * d1) * Sv - rad))) := by
  cases t with | mk b00 b01 b10 b11 r0 r1 =>
  dsimp [PureMooreTable.upd]
  dsimp [check20Aux] at hchk
  let mc := m0 * b.c0 + m1 * b.c1 + m2 * b.c2 + m3 * b.c3
  let mr0 := m0 * b.r0; let mr1 := m1 * b.r1; let mr2 := m2 * b.r2; let mr3 := m3 * b.r3
  let k := kS * Sv; let s0 := s0S * Sv; let s1 := s1S * Sv
  let ms0 := m0 * Sv; let ms1 := m1 * Sv; let ms2 := m2 * Sv; let ms3 := m3 * Sv
  let rhs := tgt * Sv
  let radP (d0 d1 : Int) : Int :=
    iabs (mr0 + (a0.e0 * d0 + a1.e0 * d1) * Sv) + iabs (mr1 + (a0.e1 * d0 + a1.e1 * d1) * Sv) +
    iabs (mr2 + (a0.e2 * d0 + a1.e2 * d1) * Sv) + iabs (mr3 + (a0.e3 * d0 + a1.e3 * d1) * Sv) +
    (a0.err * iabs d0 + a1.err * iabs d1) * Sv
  let muPen := imax0 ms0 + imax0 ms1 + imax0 ms2 + imax0 ms3
  let r00 := radP 0 0
  let base := k + mc
  cases h1 : iLe rhs (base - muPen - r00) with
  | false => rw [h1] at hchk; exact Bool.noConfusion hchk
  | true =>
    rw [h1] at hchk
    cases h2 : iLe rhs (base + s0 + s1 - muPen - r00) with
    | false => rw [h2] at hchk; exact Bool.noConfusion hchk
    | true =>
      rw [h2] at hchk
      let rmm := radP (-1) (-1); let rm0 := radP (-1) 0; let rmp := radP (-1) 1
      let r0m := radP 0 (-1);                            let r0p := radP 0 1
      let rpm := radP 1 (-1);    let rp0 := radP 1 0;    let rpp := radP 1 1
      let a0c := a0.c0 * Sv; let a1c := a1.c0 * Sv
      let x0m := s0 - a0c - ms0; let x00 := imin 0 (s0 - ms0 - ms2); let x0p := a0c - ms2
      let x1m := s1 - a1c - ms1; let x10 := imin 0 (s1 - ms1 - ms3); let x1p := a1c - ms3
      let y0m := s0 - a0c - ms2; let y00 := imin s0 (-ms0 - ms2); let y0p := a0c - ms0
      let y1m := s1 - a1c - ms3; let y10 := imin s1 (-ms1 - ms3); let y1p := a1c - ms1
      cases hx : (iLe rhs (base + x0m + x1m - rmm) && iLe rhs (base + x0m + x10 - rm0) && iLe rhs (base + x0m + x1p - rmp) &&
                  iLe rhs (base + x00 + x1m - r0m) && iLe rhs (base + x00 + x10 - r00) && iLe rhs (base + x00 + x1p - r0p) &&
                  iLe rhs (base + x0p + x1m - rpm) && iLe rhs (base + x0p + x10 - rp0) && iLe rhs (base + x0p + x1p - rpp)) with
      | false => rw [hx] at hchk; exact Bool.noConfusion hchk
      | true =>
        cases hy : (iLe rhs (base + y0m + y1m - rmm) && iLe rhs (base + y0m + y10 - rm0) && iLe rhs (base + y0m + y1p - rmp) &&
                    iLe rhs (base + y00 + y1m - r0m) && iLe rhs (base + y00 + y10 - r00) && iLe rhs (base + y00 + y1p - r0p) &&
                    iLe rhs (base + y0p + y1m - rpm) && iLe rhs (base + y0p + y10 - rp0) && iLe rhs (base + y0p + y1p - rpp)) with
        | false => rw [hx, hy] at hchk; exact Bool.noConfusion hchk
        | true =>
        have h1z := zLe_of_iLe _ _ h1
        have h2z := zLe_of_iLe _ _ h2
        -- Unpack the 9 x-checks and 9 y-checks
        obtain ⟨hx1, hx_pp⟩ := bool_and_elim hx
        obtain ⟨hx2, hx_p0⟩ := bool_and_elim hx1
        obtain ⟨hx3, hx_pm⟩ := bool_and_elim hx2
        obtain ⟨hx4, hx_0p⟩ := bool_and_elim hx3
        obtain ⟨hx5, hx_00⟩ := bool_and_elim hx4
        obtain ⟨hx6, hx_0m⟩ := bool_and_elim hx5
        obtain ⟨hx7, hx_mp⟩ := bool_and_elim hx6
        obtain ⟨hx8, hx_m0⟩ := bool_and_elim hx7
        have hx_mm := hx8
        obtain ⟨hy1, hy_pp⟩ := bool_and_elim hy
        obtain ⟨hy2, hy_p0⟩ := bool_and_elim hy1
        obtain ⟨hy3, hy_pm⟩ := bool_and_elim hy2
        obtain ⟨hy4, hy_0p⟩ := bool_and_elim hy3
        obtain ⟨hy5, hy_00⟩ := bool_and_elim hy4
        obtain ⟨hy6, hy_0m⟩ := bool_and_elim hy5
        obtain ⟨hy7, hy_mp⟩ := bool_and_elim hy6
        obtain ⟨hy8, hy_m0⟩ := bool_and_elim hy7
        have hy_mm := hy8
        clear hchk hx hy h1 h2 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8
        -- Helper: for any bool b and Int v, v * boolInt b ≤ imax0 v
        have hmax_b (v : Int) (bf : Bool) : zLe (toZ (v * boolInt bf)) (toZ (imax0 v)) := by
          cases bf with
          | false =>
            have h0 : zEq (toZ (v * 0)) (0, 0) := zEq_trans (toZ_mul v 0) (by dsimp [zEq, zMul, toZ])
            exact zLe_congr (zEq_symm h0) (zEq_refl _) (imax0_ge_0 v)
          | true =>
            have h1' : zEq (toZ (v * 1)) (toZ v) := zEq_trans (toZ_mul v 1) (by dsimp [zEq, zMul, toZ]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
            exact zLe_congr (zEq_symm h1') (zEq_refl _) (imax0_ge_self v)
        -- Helper: lift Int-term sum comparison into the exact goal shape
        have goal_of_parts (z00 z01 d0 d1 : Int) (u00 u01 u10 u11 : Int) (p0 p1 : Int)
            (hmain : zLe (toZ rhs) (toZ (base + p0 + p1 - radP d0 d1)))
            (hp0 : zLe (toZ p0) (zSub (zAdd (toZ (s0 * z00)) (toZ (a0c * d0))) (zAdd (toZ (ms0 * u00)) (toZ (ms2 * u10)))))
            (hp1 : zLe (toZ p1) (zSub (zAdd (toZ (s1 * z01)) (toZ (a1c * d1))) (zAdd (toZ (ms1 * u01)) (toZ (ms3 * u11))))) :
            zLe (toZ rhs)
                (zAdd (toZ (k + s0 * z00 + s1 * z01 - ms0 * u00 - ms1 * u01 - ms2 * u10 - ms3 * u11))
                      (toZ (mc + (a0.c0 * d0 + a1.c0 * d1) * Sv - radP d0 d1))) := by
          refine zLe_trans hmain ?_
          have hL : zEq (toZ (base + p0 + p1 - radP d0 d1))
                        (zSub (zAdd (zAdd (toZ k) (toZ mc)) (zAdd (toZ p0) (toZ p1))) (toZ (radP d0 d1))) := by
            refine zEq_trans (toZ_sub _ _) (zSub_congr ?_ (zEq_refl _))
            refine zEq_trans (toZ_add _ p1) (zEq_trans (zAdd_congr (zEq_trans (toZ_add base p0) (zAdd_congr (toZ_add k mc) (zEq_refl _))) (zEq_refl _)) ?_)
            exact zAdd_assoc (zAdd (toZ k) (toZ mc)) (toZ p0) (toZ p1)
          have hp01 := zLe_add hp0 hp1
          have hstep := zLe_add (zLe_refl (zSub (zAdd (toZ k) (toZ mc)) (toZ (radP d0 d1)))) hp01
          have hL2 : zEq (zAdd (zSub (zAdd (toZ k) (toZ mc)) (toZ (radP d0 d1))) (zAdd (toZ p0) (toZ p1)))
                         (zSub (zAdd (zAdd (toZ k) (toZ mc)) (zAdd (toZ p0) (toZ p1))) (toZ (radP d0 d1))) := by
            dsimp [zEq, zAdd, zSub]
            rw [Nat.add_assoc ((toZ k).1 + (toZ mc).1) (toZ (radP d0 d1)).2 ((toZ p0).1 + (toZ p1).1),
                Nat.add_comm (toZ (radP d0 d1)).2 ((toZ p0).1 + (toZ p1).1),
                ← Nat.add_assoc ((toZ k).1 + (toZ mc).1),
                Nat.add_assoc ((toZ k).2 + (toZ mc).2) (toZ (radP d0 d1)).1 ((toZ p0).2 + (toZ p1).2),
                Nat.add_comm (toZ (radP d0 d1)).1 ((toZ p0).2 + (toZ p1).2),
                Nat.add_assoc ((toZ k).2 + (toZ mc).2) ((toZ p0).2 + (toZ p1).2) (toZ (radP d0 d1)).1]
          -- Equate RHS with goal RHS
          have hR_eq : zEq (zAdd (zSub (zAdd (toZ k) (toZ mc)) (toZ (radP d0 d1)))
                                 (zAdd (zSub (zAdd (toZ (s0 * z00)) (toZ (a0c * d0))) (zAdd (toZ (ms0 * u00)) (toZ (ms2 * u10))))
                                       (zSub (zAdd (toZ (s1 * z01)) (toZ (a1c * d1))) (zAdd (toZ (ms1 * u01)) (toZ (ms3 * u11))))))
                           (zAdd (toZ (k + s0 * z00 + s1 * z01 - ms0 * u00 - ms1 * u01 - ms2 * u10 - ms3 * u11))
                                 (toZ (mc + (a0.c0 * d0 + a1.c0 * d1) * Sv - radP d0 d1))) := by
            have ha01 : zEq (toZ ((a0.c0 * d0 + a1.c0 * d1) * Sv)) (zAdd (toZ (a0c * d0)) (toZ (a1c * d1))) := by
              refine zEq_trans (toZ_mul _ Sv) (zEq_trans (zMul_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul a0.c0 d0) (toZ_mul a1.c0 d1))) (zEq_refl (toZ Sv))) ?_)
              refine zEq_trans (zAdd_mul _ _ (toZ Sv)) (zAdd_congr ?_ ?_)
              · exact zEq_trans (zMul_assoc (toZ a0.c0) (toZ d0) (toZ Sv))
                  (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (toZ d0) (toZ Sv)))
                    (zEq_trans (zEq_symm (zMul_assoc (toZ a0.c0) (toZ Sv) (toZ d0)))
                      (zEq_trans (zMul_congr (zEq_symm (toZ_mul a0.c0 Sv)) (zEq_refl _)) (zEq_symm (toZ_mul a0c d0)))))
              · exact zEq_trans (zMul_assoc (toZ a1.c0) (toZ d1) (toZ Sv))
                  (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (toZ d1) (toZ Sv)))
                    (zEq_trans (zEq_symm (zMul_assoc (toZ a1.c0) (toZ Sv) (toZ d1)))
                      (zEq_trans (zMul_congr (zEq_symm (toZ_mul a1.c0 Sv)) (zEq_refl _)) (zEq_symm (toZ_mul a1c d1)))))
            have hT1 : zEq (toZ (k + s0 * z00 + s1 * z01 - ms0 * u00 - ms1 * u01 - ms2 * u10 - ms3 * u11))
                           (zSub (zSub (zSub (zSub (zAdd (zAdd (toZ k) (toZ (s0 * z00))) (toZ (s1 * z01)))
                             (toZ (ms0 * u00))) (toZ (ms1 * u01))) (toZ (ms2 * u10))) (toZ (ms3 * u11))) :=
              zEq_trans (toZ_sub _ _) (zSub_congr
                (zEq_trans (toZ_sub _ _) (zSub_congr
                  (zEq_trans (toZ_sub _ _) (zSub_congr
                    (zEq_trans (toZ_sub _ _) (zSub_congr
                      (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_add _ _) (zEq_refl _))) (zEq_refl _))) (zEq_refl _))) (zEq_refl _))) (zEq_refl _))
            have hT2 : zEq (toZ (mc + (a0.c0 * d0 + a1.c0 * d1) * Sv - radP d0 d1))
                           (zSub (zAdd (toZ mc) (zAdd (toZ (a0c * d0)) (toZ (a1c * d1)))) (toZ (radP d0 d1))) :=
              zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_refl _) ha01)) (zEq_refl _))
            refine zEq_trans ?_ (zAdd_congr (zEq_symm hT1) (zEq_symm hT2))
            -- Pure abelian group identity in Z for 11 variables!
            have h11 (K M R S0 A0 U0 U2 S1 A1 U1 U3 : Z) :
                zEq (zAdd (zSub (zAdd K M) R) (zAdd (zSub (zAdd S0 A0) (zAdd U0 U2)) (zSub (zAdd S1 A1) (zAdd U1 U3))))
                    (zAdd (zSub (zSub (zSub (zSub (zAdd (zAdd K S0) S1) U0) U1) U2) U3) (zSub (zAdd M (zAdd A0 A1)) R)) := by
              have sub_add (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zSub (zAdd a c) (zAdd b d)) := by
                dsimp [zEq, zAdd, zSub]
                rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_add_add_comm a.2 b.1 c.2 d.1]
              have sub_sub (a b c : Z) : zEq (zSub (zSub a b) c) (zSub a (zAdd b c)) := by
                dsimp [zEq, zAdd, zSub]
                rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_assoc a.2 b.1 c.1]
              have lhs_c : zEq (zAdd (zSub (zAdd K M) R) (zAdd (zSub (zAdd S0 A0) (zAdd U0 U2)) (zSub (zAdd S1 A1) (zAdd U1 U3))))
                               (zSub (zAdd (zAdd K M) (zAdd (zAdd S0 A0) (zAdd S1 A1))) (zAdd R (zAdd (zAdd U0 U2) (zAdd U1 U3)))) :=
                zEq_trans (zAdd_congr (zEq_refl _) (sub_add _ _ _ _)) (sub_add _ _ _ _)
              have rhs_c : zEq (zAdd (zSub (zSub (zSub (zSub (zAdd (zAdd K S0) S1) U0) U1) U2) U3) (zSub (zAdd M (zAdd A0 A1)) R))
                               (zSub (zAdd (zAdd (zAdd K S0) S1) (zAdd M (zAdd A0 A1))) (zAdd (zAdd (zAdd (zAdd U0 U1) U2) U3) R)) :=
                zEq_trans (zAdd_congr (zEq_trans (zSub_congr (zEq_trans (zSub_congr (sub_sub _ _ _) (zEq_refl _)) (sub_sub _ _ _)) (zEq_refl _)) (sub_sub _ _ _)) (zEq_refl _))
                  (sub_add _ _ _ _)
              refine zEq_trans lhs_c (zEq_trans (zSub_congr ?_ ?_) (zEq_symm rhs_c))
              · have sw4 (a b c d : Z) : zEq (zAdd (zAdd a b) (zAdd c d)) (zAdd (zAdd a c) (zAdd b d)) := by
                  dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm a.1 b.1 c.1 d.1, Nat.add_add_add_comm a.2 b.2 c.2 d.2]
                refine zEq_trans (zAdd_congr (zEq_refl _) (sw4 S0 A0 S1 A1)) ?_
                refine zEq_trans (sw4 K M (zAdd S0 S1) (zAdd A0 A1)) ?_
                exact zAdd_congr (zEq_symm (zAdd_assoc K S0 S1)) (zEq_refl _)
              · have sw4 (a b c d : Z) : zEq (zAdd (zAdd a b) (zAdd c d)) (zAdd (zAdd a c) (zAdd b d)) := by
                  dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm a.1 b.1 c.1 d.1, Nat.add_add_add_comm a.2 b.2 c.2 d.2]
                refine zEq_trans (zAdd_comm R _) (zAdd_congr ?_ (zEq_refl R))
                exact zEq_trans (sw4 U0 U2 U1 U3) (zEq_symm (zAdd_assoc (zAdd U0 U1) U2 U3))
            exact h11 _ _ _ _ _ _ _ _ _ _ _
          exact zLe_congr (zEq_trans hL2 (zEq_symm hL)) hR_eq hstep
        -- Helper: int_sub0/mul0/mul1 simplification helpers
        have hmul0 (v : Int) : zEq (toZ (v * 0)) (0, 0) :=
          zEq_trans (toZ_mul v 0) (by dsimp [zEq, zMul, toZ])
        have hmul1 (v : Int) : zEq (toZ (v * 1)) (toZ v) :=
          zEq_trans (toZ_mul v 1) (by dsimp [zEq, zMul, toZ]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
        have hmulm1 (v : Int) : zEq (toZ (v * (-1))) (zNeg (toZ v)) := by
          have hneg1 : toZ (-1) = (0, 1) := rfl
          refine zEq_trans (toZ_mul v (-1)) ?_
          rw [hneg1]; dsimp [zEq, zMul, zNeg]
          rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
        have hs11 : ((1 : Int) - 1) = 0 := rfl
        have hs01 : ((0 : Int) - 1) = -1 := rfl
        have hs10 : ((1 : Int) - 0) = 1 := rfl
        have hs00 : ((0 : Int) - 0) = 0 := rfl
        -- Split on (r0, r1): 4 cases!
        cases r0 <;> cases r1
        · -- r0 = zero, r1 = zero: all z = 1, d0 = 0, d1 = 0
          have hz (bf : Bool) : PureMooreTable.read ⟨b00, b01, b10, b11, .zero, .zero⟩ bf = .zero := by
            cases bf <;> rfl
          have hgoal := goal_of_parts 1 1 0 0 (boolInt b00) (boolInt b01) (boolInt b10) (boolInt b11)
            (s0 - imax0 ms0 - imax0 ms2) (s1 - imax0 ms1 - imax0 ms3)
          have hmain : zLe (toZ rhs) (toZ (base + (s0 - imax0 ms0 - imax0 ms2) + (s1 - imax0 ms1 - imax0 ms3) - r00)) := by
            refine zLe_congr (zEq_refl _) ?_ h2z
            have h1' : zEq (toZ (base + s0 + s1 - muPen - r00))
                           (zSub (zSub (zAdd (zAdd (toZ base) (toZ s0)) (toZ s1)) (zAdd (toZ (imax0 ms0)) (zAdd (toZ (imax0 ms1)) (zAdd (toZ (imax0 ms2)) (toZ (imax0 ms3)))))) (toZ r00)) :=
              zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_add _ _) (zEq_refl _))) (toZ_sum4 _ _ _ _))) (zEq_refl _))
            have h2' : zEq (toZ (base + (s0 - imax0 ms0 - imax0 ms2) + (s1 - imax0 ms1 - imax0 ms3) - r00))
                           (zSub (zAdd (zAdd (toZ base) (zSub (zSub (toZ s0) (toZ (imax0 ms0))) (toZ (imax0 ms2))))
                                       (zSub (zSub (toZ s1) (toZ (imax0 ms1))) (toZ (imax0 ms3)))) (toZ r00)) :=
              zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_refl _) (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))))) (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))))) (zEq_refl _))
            refine zEq_trans h1' (zEq_trans (zSub_congr ?_ (zEq_refl _)) (zEq_symm h2'))
            have h7 (B S0 S1 M0 M1 M2 M3 : Z) :
                zEq (zSub (zAdd (zAdd B S0) S1) (zAdd M0 (zAdd M1 (zAdd M2 M3))))
                    (zAdd (zAdd B (zSub (zSub S0 M0) M2)) (zSub (zSub S1 M1) M3)) := by
              have sub_sub (a b c : Z) : zEq (zSub (zSub a b) c) (zSub a (zAdd b c)) := by
                dsimp [zEq, zAdd, zSub]; rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_assoc a.2 b.1 c.1]
              have add_sub (a b c : Z) : zEq (zAdd a (zSub b c)) (zSub (zAdd a b) c) := by
                dsimp [zEq, zAdd, zSub]; rw [Nat.add_assoc a.1 b.1 c.2, Nat.add_assoc a.2 b.2 c.1]
              have sub_add (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zSub (zAdd a c) (zAdd b d)) := by
                dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_add_add_comm a.2 b.1 c.2 d.1]
              refine zEq_trans (zSub_congr (zEq_refl _) ?_) (zEq_symm (zEq_trans (zAdd_congr (zEq_trans (zAdd_congr (zEq_refl B) (sub_sub S0 M0 M2)) (add_sub B S0 (zAdd M0 M2))) (sub_sub S1 M1 M3)) (sub_add (zAdd B S0) (zAdd M0 M2) S1 (zAdd M1 M3))))
              dsimp [zEq, zAdd]
              rw [Nat.add_add_add_comm M0.1 M2.1 M1.1 M3.1, Nat.add_add_add_comm M0.2 M2.2 M1.2 M3.2,
                  Nat.add_assoc M0.1 M1.1 (M2.1 + M3.1), Nat.add_assoc M0.2 M1.2 (M2.2 + M3.2)]
            exact h7 _ _ _ _ _ _ _
          have hp0' : zLe (toZ (s0 - imax0 ms0 - imax0 ms2))
                          (zSub (zAdd (toZ (s0 * 1)) (toZ (a0c * 0))) (zAdd (toZ (ms0 * boolInt b00)) (toZ (ms2 * boolInt b10)))) := by
            have hle := zLe_add (zLe_refl (toZ s0)) (zLe_neg (zLe_add (hmax_b ms0 b00) (hmax_b ms2 b10)))
            refine zLe_congr ?_ ?_ hle
            · refine zEq_trans (by dsimp [zEq, zAdd, zSub, zNeg]; rw [← Nat.add_assoc (toZ s0).1, ← Nat.add_assoc (toZ s0).2]) (zEq_symm (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))))
            · exact zSub_congr (zEq_symm (zEq_trans (zAdd_congr (hmul1 s0) (hmul0 a0c)) (zAdd_zero_r _))) (zEq_refl _)
          have hp1' : zLe (toZ (s1 - imax0 ms1 - imax0 ms3))
                          (zSub (zAdd (toZ (s1 * 1)) (toZ (a1c * 0))) (zAdd (toZ (ms1 * boolInt b01)) (toZ (ms3 * boolInt b11)))) := by
            have hle := zLe_add (zLe_refl (toZ s1)) (zLe_neg (zLe_add (hmax_b ms1 b01) (hmax_b ms3 b11)))
            refine zLe_congr ?_ ?_ hle
            · refine zEq_trans (by dsimp [zEq, zAdd, zSub, zNeg]; rw [← Nat.add_assoc (toZ s1).1, ← Nat.add_assoc (toZ s1).2]) (zEq_symm (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))))
            · exact zSub_congr (zEq_symm (zEq_trans (zAdd_congr (hmul1 s1) (hmul0 a1c)) (zAdd_zero_r _))) (zEq_refl _)
          rw [hz b00, hz b01, hz b10, hz b11]; dsimp only [routeIsZero, boolInt]; rw [hs11]
          exact hgoal hmain hp0' hp1'
        · -- r0 = zero, r1 = one: z = !u, uses y0*/y1*
          have hy_ax (sc ac ma mb : Int) (ua ub : Bool)
              (q_m q_0 q_p : Int)
              (hqm : q_m = sc - ac - mb) (hq0 : q_0 = imin sc (-ma - mb)) (hqp : q_p = ac - ma) :
              let za := boolInt (!ua); let zb := boolInt (!ub); let dk := zb - za
              let pk := match ua with | false => (match ub with | false => q_0 | true => q_m) | true => (match ub with | false => q_p | true => q_0)
              zLe (toZ pk) (zSub (zAdd (toZ (sc * za)) (toZ (ac * dk))) (zAdd (toZ (ma * boolInt ua)) (toZ (mb * boolInt ub)))) := by
            subst hqm hq0 hqp
            cases ua <;> cases ub
            · dsimp [boolInt]
              refine zLe_trans (imin_le_l sc (-ma - mb)) (zLe_of_zEq ?_)
              refine zEq_symm (zEq_trans (zSub_congr (zEq_trans (zAdd_congr (hmul1 sc) (hmul0 ac)) (zAdd_zero_r _))
                (zEq_trans (zAdd_congr (hmul0 ma) (hmul0 mb)) (zAdd_zero_r _))) (zAdd_zero_r _))
            · dsimp [boolInt]
              refine zLe_of_zEq ?_
              have h1' : zEq (toZ (sc - ac - mb)) (zSub (zSub (toZ sc) (toZ ac)) (toZ mb)) :=
                zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))
              refine zEq_trans h1' (zEq_symm (zEq_trans (zSub_congr (zAdd_congr (hmul1 sc) (hmulm1 ac)) (zEq_trans (zAdd_congr (hmul0 ma) (hmul1 mb)) (zAdd_zero_l _))) (zEq_refl _)))
            · dsimp [boolInt]
              refine zLe_of_zEq ?_
              refine zEq_trans (toZ_sub ac ma) (zEq_symm (zSub_congr (zEq_trans (zAdd_congr (hmul0 sc) (hmul1 ac)) (zAdd_zero_l _))
                (zEq_trans (zAdd_congr (hmul1 ma) (hmul0 mb)) (zAdd_zero_r _))))
            · dsimp [boolInt]
              refine zLe_trans (imin_le_r sc (-ma - mb)) (zLe_of_zEq ?_)
              have h1' : zEq (toZ (-ma - mb)) (zSub (0, 0) (zAdd (toZ ma) (toZ mb))) := by
                refine zEq_trans (toZ_sub _ _) (zEq_trans (zSub_congr (toZ_neg ma) (zEq_refl _)) ?_)
                dsimp [zEq, zAdd, zSub, zNeg]; rw [Nat.zero_add, Nat.zero_add]
              refine zEq_trans h1' (zEq_symm (zSub_congr (zEq_trans (zAdd_congr (hmul0 sc) (hmul0 ac)) (zAdd_zero_r _))
                (zAdd_congr (hmul1 ma) (hmul1 mb))))
          have hp0 := hy_ax s0 a0c ms0 ms2 b00 b10 y0m y00 y0p rfl rfl rfl
          have hp1 := hy_ax s1 a1c ms1 ms3 b01 b11 y1m y10 y1p rfl rfl rfl
          have hz_not (bf : Bool) : routeIsZero (PureMooreTable.read ⟨b00, b01, b10, b11, .zero, .one⟩ bf) = !bf := by
            cases bf <;> rfl
          rw [hz_not b00, hz_not b01, hz_not b10, hz_not b11]
          cases b00 <;> cases b10 <;> cases b01 <;> cases b11
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 hp1 ⊢
            exact goal_of_parts 1 1 0 0 0 0 0 0 y00 y10 (zLe_of_iLe _ _ hy_00) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 1 1 0 (-1) 0 0 0 1 y00 y1m (zLe_of_iLe _ _ hy_0m) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 1 0 0 1 0 1 0 0 y00 y1p (zLe_of_iLe _ _ hy_0p) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 1 0 0 0 0 1 0 1 y00 y10 (zLe_of_iLe _ _ hy_00) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 1 1 (-1) 0 0 0 1 0 y0m y10 (zLe_of_iLe _ _ hy_m0) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 hp1 ⊢
            exact goal_of_parts 1 1 (-1) (-1) 0 0 1 1 y0m y1m (zLe_of_iLe _ _ hy_mm) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 1 0 (-1) 1 0 1 1 0 y0m y1p (zLe_of_iLe _ _ hy_mp) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 1 0 (-1) 0 0 1 1 1 y0m y10 (zLe_of_iLe _ _ hy_m0) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 0 1 1 0 1 0 0 0 y0p y10 (zLe_of_iLe _ _ hy_p0) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 0 1 1 (-1) 1 0 0 1 y0p y1m (zLe_of_iLe _ _ hy_pm) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 hp1 ⊢
            exact goal_of_parts 0 0 1 1 1 1 0 0 y0p y1p (zLe_of_iLe _ _ hy_pp) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 0 0 1 0 1 1 0 1 y0p y10 (zLe_of_iLe _ _ hy_p0) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 0 1 0 0 1 0 1 0 y00 y10 (zLe_of_iLe _ _ hy_00) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 0 1 0 (-1) 1 0 1 1 y00 y1m (zLe_of_iLe _ _ hy_0m) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 0 0 0 1 1 1 1 0 y00 y1p (zLe_of_iLe _ _ hy_0p) hp0 hp1
          · dsimp only [Bool.not, routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 hp1 ⊢
            exact goal_of_parts 0 0 0 0 1 1 1 1 y00 y10 (zLe_of_iLe _ _ hy_00) hp0 hp1
        · -- r0 = one, r1 = zero: z = u, uses x0*/x1*
          have hx_ax (sc ac ma mb : Int) (ua ub : Bool)
              (q_m q_0 q_p : Int)
              (hqm : q_m = sc - ac - ma) (hq0 : q_0 = imin 0 (sc - ma - mb)) (hqp : q_p = ac - mb) :
              let za := boolInt ua; let zb := boolInt ub; let dk := zb - za
              let pk := match ua with | false => (match ub with | false => q_0 | true => q_p) | true => (match ub with | false => q_m | true => q_0)
              zLe (toZ pk) (zSub (zAdd (toZ (sc * za)) (toZ (ac * dk))) (zAdd (toZ (ma * boolInt ua)) (toZ (mb * boolInt ub)))) := by
            subst hqm hq0 hqp
            cases ua <;> cases ub
            · dsimp [boolInt]
              refine zLe_trans (imin_le_l 0 (sc - ma - mb)) (zLe_of_zEq ?_)
              refine zEq_symm (zEq_trans (zSub_congr (zEq_trans (zAdd_congr (hmul0 sc) (hmul0 ac)) (zAdd_zero_r _))
                (zEq_trans (zAdd_congr (hmul0 ma) (hmul0 mb)) (zAdd_zero_r _))) (zAdd_zero_r _))
            · dsimp [boolInt]
              refine zLe_of_zEq ?_
              refine zEq_trans (toZ_sub ac mb) (zEq_symm (zSub_congr (zEq_trans (zAdd_congr (hmul0 sc) (hmul1 ac)) (zAdd_zero_l _))
                (zEq_trans (zAdd_congr (hmul0 ma) (hmul1 mb)) (zAdd_zero_l _))))
            · dsimp [boolInt]
              refine zLe_of_zEq ?_
              have h1' : zEq (toZ (sc - ac - ma)) (zSub (zSub (toZ sc) (toZ ac)) (toZ ma)) :=
                zEq_trans (toZ_sub _ _) (zSub_congr (toZ_sub _ _) (zEq_refl _))
              refine zEq_trans h1' (zEq_symm (zSub_congr (zAdd_congr (hmul1 sc) (hmulm1 ac)) (zEq_trans (zAdd_congr (hmul1 ma) (hmul0 mb)) (zAdd_zero_r _))))
            · dsimp [boolInt]
              refine zLe_trans (imin_le_r 0 (sc - ma - mb)) (zLe_of_zEq ?_)
              have h1' : zEq (toZ (sc - ma - mb)) (zSub (toZ sc) (zAdd (toZ ma) (toZ mb))) := by
                refine zEq_trans (toZ_sub _ _) (zEq_trans (zSub_congr (toZ_sub _ _) (zEq_refl _)) ?_)
                dsimp [zEq, zAdd, zSub]; rw [Nat.add_assoc (toZ sc).1 _ _, Nat.add_assoc (toZ sc).2 _ _]
              refine zEq_trans h1' (zEq_symm (zSub_congr (zEq_trans (zAdd_congr (hmul1 sc) (hmul0 ac)) (zAdd_zero_r _))
                (zAdd_congr (hmul1 ma) (hmul1 mb))))
          have hp0 := hx_ax s0 a0c ms0 ms2 b00 b10 x0m x00 x0p rfl rfl rfl
          have hp1 := hx_ax s1 a1c ms1 ms3 b01 b11 x1m x10 x1p rfl rfl rfl
          have hz_id (bf : Bool) : routeIsZero (PureMooreTable.read ⟨b00, b01, b10, b11, .one, .zero⟩ bf) = bf := by
            cases bf <;> rfl
          rw [hz_id b00, hz_id b01, hz_id b10, hz_id b11]
          cases b00 <;> cases b10 <;> cases b01 <;> cases b11
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 hp1 ⊢
            exact goal_of_parts 0 0 0 0 0 0 0 0 x00 x10 (zLe_of_iLe _ _ hx_00) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 0 0 0 1 0 0 0 1 x00 x1p (zLe_of_iLe _ _ hx_0p) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 0 1 0 (-1) 0 1 0 0 x00 x1m (zLe_of_iLe _ _ hx_0m) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs00] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 0 1 0 0 0 1 0 1 x00 x10 (zLe_of_iLe _ _ hx_00) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 0 0 1 0 0 0 1 0 x0p x10 (zLe_of_iLe _ _ hx_p0) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 hp1 ⊢
            exact goal_of_parts 0 0 1 1 0 0 1 1 x0p x1p (zLe_of_iLe _ _ hx_pp) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 0 1 1 (-1) 0 1 1 0 x0p x1m (zLe_of_iLe _ _ hx_pm) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs10] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 0 1 1 0 0 1 1 1 x0p x10 (zLe_of_iLe _ _ hx_p0) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 1 0 (-1) 0 1 0 0 0 x0m x10 (zLe_of_iLe _ _ hx_m0) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 1 0 (-1) 1 1 0 0 1 x0m x1p (zLe_of_iLe _ _ hx_mp) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 hp1 ⊢
            exact goal_of_parts 1 1 (-1) (-1) 1 1 0 0 x0m x1m (zLe_of_iLe _ _ hx_mm) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs01] at hp0 ⊢; rw [hs11] at hp1 ⊢
            exact goal_of_parts 1 1 (-1) 0 1 1 0 1 x0m x10 (zLe_of_iLe _ _ hx_m0) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs00] at hp1 ⊢
            exact goal_of_parts 1 0 0 0 1 0 1 0 x00 x10 (zLe_of_iLe _ _ hx_00) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs10] at hp1 ⊢
            exact goal_of_parts 1 0 0 1 1 0 1 1 x00 x1p (zLe_of_iLe _ _ hx_0p) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 ⊢; rw [hs01] at hp1 ⊢
            exact goal_of_parts 1 1 0 (-1) 1 1 1 0 x00 x1m (zLe_of_iLe _ _ hx_0m) hp0 hp1
          · dsimp only [routeIsZero, boolInt] at hp0 hp1 ⊢; rw [hs11] at hp0 hp1 ⊢
            exact goal_of_parts 1 1 0 0 1 1 1 1 x00 x10 (zLe_of_iLe _ _ hx_00) hp0 hp1
        · -- r0 = one, r1 = one: all z = 0, d0 = 0, d1 = 0
          have hz (bf : Bool) : PureMooreTable.read ⟨b00, b01, b10, b11, .one, .one⟩ bf = .one := by
            cases bf <;> rfl
          have hgoal := goal_of_parts 0 0 0 0 (boolInt b00) (boolInt b01) (boolInt b10) (boolInt b11)
            (-imax0 ms0 - imax0 ms2) (-imax0 ms1 - imax0 ms3)
          have hmain : zLe (toZ rhs) (toZ (base + (-imax0 ms0 - imax0 ms2) + (-imax0 ms1 - imax0 ms3) - r00)) := by
            refine zLe_congr (zEq_refl _) ?_ h1z
            have h1' : zEq (toZ (base - muPen - r00))
                           (zSub (zSub (toZ base) (zAdd (toZ (imax0 ms0)) (zAdd (toZ (imax0 ms1)) (zAdd (toZ (imax0 ms2)) (toZ (imax0 ms3)))))) (toZ r00)) :=
              zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_sub _ _) (zSub_congr (zEq_refl _) (toZ_sum4 _ _ _ _))) (zEq_refl _))
            have h2' : zEq (toZ (base + (-imax0 ms0 - imax0 ms2) + (-imax0 ms1 - imax0 ms3) - r00))
                           (zSub (zAdd (zAdd (toZ base) (zSub (zNeg (toZ (imax0 ms0))) (toZ (imax0 ms2))))
                                       (zSub (zNeg (toZ (imax0 ms1))) (toZ (imax0 ms3)))) (toZ r00)) :=
              zEq_trans (toZ_sub _ _) (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_refl _) (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_neg _) (zEq_refl _))))) (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_neg _) (zEq_refl _))))) (zEq_refl _))
            refine zEq_trans h1' (zEq_trans (zSub_congr ?_ (zEq_refl _)) (zEq_symm h2'))
            have h5 (B M0 M1 M2 M3 : Z) :
                zEq (zSub B (zAdd M0 (zAdd M1 (zAdd M2 M3))))
                    (zAdd (zAdd B (zSub (zNeg M0) M2)) (zSub (zNeg M1) M3)) := by
              dsimp [zEq, zAdd, zSub, zNeg]
              rw [Nat.add_assoc B.1 (M0.2 + M2.2) (M1.2 + M3.2), Nat.add_assoc B.2 (M0.1 + M2.1) (M1.1 + M3.1),
                  Nat.add_add_add_comm M0.2 M2.2 M1.2 M3.2, Nat.add_add_add_comm M0.1 M2.1 M1.1 M3.1,
                  Nat.add_assoc M0.2 M1.2 (M2.2 + M3.2), Nat.add_assoc M0.1 M1.1 (M2.1 + M3.1)]
            exact h5 _ _ _ _ _
          have hp0' : zLe (toZ (-imax0 ms0 - imax0 ms2))
                          (zSub (zAdd (toZ (s0 * 0)) (toZ (a0c * 0))) (zAdd (toZ (ms0 * boolInt b00)) (toZ (ms2 * boolInt b10)))) := by
            have hle := zLe_neg (zLe_add (hmax_b ms0 b00) (hmax_b ms2 b10))
            refine zLe_congr ?_ ?_ hle
            · refine zEq_trans ?_ (zEq_symm (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_neg _) (zEq_refl _))))
              rfl
            · exact zEq_trans (by dsimp [zEq, zSub, zNeg]; rw [Nat.zero_add, Nat.zero_add])
                (zSub_congr (zEq_symm (zEq_trans (zAdd_congr (hmul0 s0) (hmul0 a0c)) (zAdd_zero_r _))) (zEq_refl _))
          have hp1' : zLe (toZ (-imax0 ms1 - imax0 ms3))
                          (zSub (zAdd (toZ (s1 * 0)) (toZ (a1c * 0))) (zAdd (toZ (ms1 * boolInt b01)) (toZ (ms3 * boolInt b11)))) := by
            have hle := zLe_neg (zLe_add (hmax_b ms1 b01) (hmax_b ms3 b11))
            refine zLe_congr ?_ ?_ hle
            · refine zEq_trans ?_ (zEq_symm (zEq_trans (toZ_sub _ _) (zSub_congr (toZ_neg _) (zEq_refl _))))
              rfl
            · exact zEq_trans (by dsimp [zEq, zSub, zNeg]; rw [Nat.zero_add, Nat.zero_add])
                (zSub_congr (zEq_symm (zEq_trans (zAdd_congr (hmul0 s1) (hmul0 a1c)) (zAdd_zero_r _))) (zEq_refl _))
          rw [hz b00, hz b01, hz b10, hz b11]; dsimp only [routeIsZero, boolInt]; rw [hs00]
          exact hgoal hmain hp0' hp1'

private theorem check20_sound (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d)
    (kS s0S s1S : Int) (a0 a1 : SAa) (A0n A1n Ad : Z)
    (ha0 : Enc (b.toCtx d hv hbv hin) a0 A0n Ad)
    (ha1 : Enc (b.toCtx d hv hbv hin) a1 A1n Ad)
    (m0 m1 m2 m3 tgt : Int)
    (hchk : check20 b kS s0S s1S a0 a1 m0 m1 m2 m3 tgt = true) :
    zLe (zMul Ad (zMul (zOfNat d.D) (toZ tgt)))
        (zAdd (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ kS))
                         (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s0S))
                               (zMul (zOfNat (jdZNum d false true))  (toZ s1S)))))
              (zMul (zOfNat S_nat)
                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n)))) := by
  let dZ := zOfNat d.D
  let sZ := zOfNat S_nat
  have hDpos : zLt (0, 0) dZ := zLt_ofNat_pos hv.1
  have hSpos : zLt (0, 0) sZ := zLt_ofNat_pos (by decide)
  have hAd_nn := zLe_of_zLt ha0.1
  have hD_nn  := zLe_of_zLt hDpos
  -- Per-table inequality
  have htab (t : PureMooreTable) :
      let u00 := boolInt (t.upd false false); let u01 := boolInt (t.upd false true)
      let u10 := boolInt (t.upd true  false); let u11 := boolInt (t.upd true  true)
      let z00 := boolInt (routeIsZero (t.read (t.upd false false)))
      let z01 := boolInt (routeIsZero (t.read (t.upd false true)))
      let z10 := boolInt (routeIsZero (t.read (t.upd true  false)))
      let z11 := boolInt (routeIsZero (t.read (t.upd true  true)))
      zLe (zMul Ad (zMul dZ (toZ (tgt * S))))
          (zAdd (zMul Ad (zMul dZ (zMul sZ (zAdd (toZ kS) (zAdd (zMul (toZ z00) (toZ s0S)) (zMul (toZ z01) (toZ s1S)))))))
            (zAdd (zMul Ad (zMul sZ
                    (zAdd (zMul (toZ m0) (zSub (zOfNat (d.p1Num false false)) (zMul (toZ u00) dZ)))
                      (zAdd (zMul (toZ m1) (zSub (zOfNat (d.p1Num false true))  (zMul (toZ u01) dZ)))
                        (zAdd (zMul (toZ m2) (zSub (zOfNat (d.p1Num true  false)) (zMul (toZ u10) dZ)))
                              (zMul (toZ m3) (zSub (zOfNat (d.p1Num true  true))  (zMul (toZ u11) dZ))))))))
                  (zMul (zOfNat (S_nat * S_nat)) (zMul dZ
                    (zAdd (zMul (zSub (toZ z10) (toZ z00)) A0n) (zMul (zSub (toZ z11) (toZ z01)) A1n)))))) := by
    dsimp only
    let u00 := boolInt (t.upd false false); let u01 := boolInt (t.upd false true)
    let u10 := boolInt (t.upd true  false); let u11 := boolInt (t.upd true  true)
    let z00 := boolInt (routeIsZero (t.read (t.upd false false)))
    let z01 := boolInt (routeIsZero (t.read (t.upd false true)))
    let z10 := boolInt (routeIsZero (t.read (t.upd true  false)))
    let z11 := boolInt (routeIsZero (t.read (t.upd true  true)))
    let d0 := z10 - z00; let d1 := z11 - z01
    have h1 := zMul_le_mul_nonneg (zMul_nonneg hAd_nn hD_nn) (check20Aux_table_int S b kS s0S s1S a0 a1 m0 m1 m2 m3 tgt hchk t)
    have h2 := check20_rad_bound b d hv hbv hin a0 a1 A0n A1n Ad ha0 ha1 m0 m1 m2 m3 d0 d1
    have h3 := zLe_trans
      (zLe_congr (zMul_assoc Ad dZ _) (zEq_trans (zMul_assoc Ad dZ _) (zEq_trans (zMul_congr (zEq_refl Ad) (zMul_add dZ _ _)) (zMul_add Ad _ _))) h1)
      (zLe_add (zLe_refl _) h2)
    refine zLe_congr (zEq_refl _) ?_ h3
    -- Algebraic rearrangement of the constant + mu + A terms
    have hP : zEq (zMul Ad (zMul dZ (toZ (kS * S + s0S * S * z00 + s1S * S * z01 -
                                          m0 * S * u00 - m1 * S * u01 - m2 * S * u10 - m3 * S * u11))))
                  (zSub (zMul Ad (zMul dZ (zMul sZ (zAdd (toZ kS) (zAdd (zMul (toZ z00) (toZ s0S)) (zMul (toZ z01) (toZ s1S)))))))
                        (zMul Ad (zMul sZ (zAdd (zMul (toZ m0) (zMul (toZ u00) dZ))
                                            (zAdd (zMul (toZ m1) (zMul (toZ u01) dZ))
                                              (zAdd (zMul (toZ m2) (zMul (toZ u10) dZ))
                                                    (zMul (toZ m3) (zMul (toZ u11) dZ)))))))) := by
      have hm_s (v u : Int) : zEq (zMul dZ (toZ (v * S * u))) (zMul sZ (zMul (toZ v) (zMul (toZ u) dZ))) :=
        zEq_trans (zMul_congr (zEq_refl dZ) (zEq_trans (toZ_mul (v * S) u) (zMul_congr (toZ_mul v S) (zEq_refl (toZ u)))))
          (zEq_trans (zMul_comm dZ _)
            (zEq_trans (zMul_assoc (zMul (toZ v) sZ) (toZ u) dZ)
              (zEq_trans (zMul_congr (zMul_comm (toZ v) sZ) (zEq_refl _)) (zMul_assoc sZ (toZ v) (zMul (toZ u) dZ)))))
      have hs_k : zEq (toZ (kS * S + s0S * S * z00 + s1S * S * z01))
                      (zMul sZ (zAdd (toZ kS) (zAdd (zMul (toZ z00) (toZ s0S)) (zMul (toZ z01) (toZ s1S))))) := by
        have hz_f (sv zv : Int) : zEq (toZ (sv * S * zv)) (zMul sZ (zMul (toZ zv) (toZ sv))) :=
          zEq_trans (toZ_mul (sv * S) zv) (zEq_trans (zMul_congr (zEq_trans (toZ_mul sv S) (zMul_comm (toZ sv) sZ)) (zEq_refl _))
            (zEq_trans (zMul_assoc sZ (toZ sv) (toZ zv)) (zMul_congr (zEq_refl sZ) (zMul_comm (toZ sv) (toZ zv)))))
        refine zEq_trans (toZ_add _ _) (zEq_trans (zAdd_congr (zEq_trans (toZ_add _ _) (zAdd_congr (zEq_trans (toZ_mul kS S) (zMul_comm (toZ kS) sZ)) (hz_f s0S z00))) (hz_f s1S z01)) ?_)
        exact zEq_trans (zAdd_assoc _ _ _)
          (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add sZ _ _))) (zEq_symm (zMul_add sZ _ _)))
      have hsub4 : zEq (toZ (kS * S + s0S * S * z00 + s1S * S * z01 - m0 * S * u00 - m1 * S * u01 - m2 * S * u10 - m3 * S * u11))
                       (zSub (toZ (kS * S + s0S * S * z00 + s1S * S * z01))
                             (zAdd (toZ (m0 * S * u00)) (zAdd (toZ (m1 * S * u01)) (zAdd (toZ (m2 * S * u10)) (toZ (m3 * S * u11)))))) := by
        have ss (a b c : Z) : zEq (zSub (zSub a b) c) (zSub a (zAdd b c)) := by
          dsimp [zEq, zAdd, zSub]; rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_assoc a.2 b.1 c.1]
        refine zEq_trans (toZ_sub _ _) (zEq_trans (zSub_congr (zEq_trans (toZ_sub _ _) (zEq_trans (zSub_congr (zEq_trans (toZ_sub _ _) (zEq_trans (zSub_congr (toZ_sub _ _) (zEq_refl _)) (ss _ _ _))) (zEq_refl _)) (ss _ _ _))) (zEq_refl _)) (zEq_trans (ss _ _ _) (zSub_congr (zEq_refl _) ?_)))
        exact zEq_trans (zAdd_assoc (zAdd (toZ (m0 * S * u00)) (toZ (m1 * S * u01))) (toZ (m2 * S * u10)) (toZ (m3 * S * u11)))
          (zAdd_assoc (toZ (m0 * S * u00)) (toZ (m1 * S * u01)) (zAdd (toZ (m2 * S * u10)) (toZ (m3 * S * u11))))
      refine zEq_trans (zMul_congr (zEq_refl Ad) (zEq_trans (zMul_congr (zEq_refl dZ) hsub4) (zMul_sub dZ _ _))) (zEq_trans (zMul_sub Ad _ _) (zSub_congr ?_ ?_))
      · exact zMul_congr (zEq_refl Ad) (zMul_congr (zEq_refl dZ) hs_k)
      · refine zMul_congr (zEq_refl Ad) ?_
        refine zEq_trans (zMul_add dZ _ _) (zEq_trans (zAdd_congr (hm_s m0 u00) (zEq_trans (zMul_add dZ _ _) (zAdd_congr (hm_s m1 u01) (zEq_trans (zMul_add dZ _ _) (zAdd_congr (hm_s m2 u10) (hm_s m3 u11)))))) ?_)
        exact zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add sZ _ _))))
          (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add sZ _ _))) (zEq_symm (zMul_add sZ _ _)))
    have hdiff_mu : zEq (zSub (zMul Ad (zMul sZ (zAdd (zMul (toZ m0) (zOfNat (d.p1Num false false)))
                                                  (zAdd (zMul (toZ m1) (zOfNat (d.p1Num false true)))
                                                    (zAdd (zMul (toZ m2) (zOfNat (d.p1Num true false)))
                                                          (zMul (toZ m3) (zOfNat (d.p1Num true true))))))))
                              (zMul Ad (zMul sZ (zAdd (zMul (toZ m0) (zMul (toZ u00) dZ))
                                                  (zAdd (zMul (toZ m1) (zMul (toZ u01) dZ))
                                                    (zAdd (zMul (toZ m2) (zMul (toZ u10) dZ))
                                                          (zMul (toZ m3) (zMul (toZ u11) dZ))))))))
                        (zMul Ad (zMul sZ (zAdd (zMul (toZ m0) (zSub (zOfNat (d.p1Num false false)) (zMul (toZ u00) dZ)))
                                            (zAdd (zMul (toZ m1) (zSub (zOfNat (d.p1Num false true))  (zMul (toZ u01) dZ)))
                                              (zAdd (zMul (toZ m2) (zSub (zOfNat (d.p1Num true  false)) (zMul (toZ u10) dZ)))
                                                    (zMul (toZ m3) (zSub (zOfNat (d.p1Num true  true))  (zMul (toZ u11) dZ)))))))) := by
      have sw (a b c d : Z) : zEq (zSub (zAdd a b) (zAdd c d)) (zAdd (zSub a c) (zSub b d)) := by
        dsimp [zEq, zAdd, zSub]
        rw [Nat.add_add_add_comm a.1 b.1 c.2 d.2, Nat.add_add_add_comm a.2 b.2 c.1 d.1]
      refine zEq_trans (zEq_symm (zMul_sub Ad _ _)) (zMul_congr (zEq_refl Ad) (zEq_trans (zEq_symm (zMul_sub sZ _ _)) (zMul_congr (zEq_refl sZ) ?_)))
      refine zEq_trans (sw _ _ _ _) (zAdd_congr (zEq_symm (zMul_sub _ _ _)) ?_)
      refine zEq_trans (sw _ _ _ _) (zAdd_congr (zEq_symm (zMul_sub _ _ _)) ?_)
      exact zEq_trans (sw _ _ _ _) (zAdd_congr (zEq_symm (zMul_sub _ _ _)) (zEq_symm (zMul_sub _ _ _)))
    have hcomb (K U P Q : Z) : zEq (zAdd (zSub K U) (zAdd P Q)) (zAdd K (zAdd (zSub P U) Q)) := by
      dsimp [zEq, zAdd, zSub]
      rw [Nat.add_assoc K.1 U.2 (P.1 + Q.1), Nat.add_comm U.2 (P.1 + Q.1), Nat.add_assoc P.1 Q.1 U.2,
          Nat.add_comm Q.1 U.2, ← Nat.add_assoc P.1 U.2 Q.1,
          Nat.add_assoc K.2 U.1 (P.2 + Q.2), Nat.add_comm U.1 (P.2 + Q.2), Nat.add_assoc P.2 Q.2 U.1,
          Nat.add_comm Q.2 U.1, ← Nat.add_assoc P.2 U.1 Q.2]
    refine zEq_trans (zAdd_congr hP (zEq_refl _)) (zEq_trans (hcomb _ _ _ _) (zAdd_congr (zEq_refl _) (zAdd_congr hdiff_mu ?_)))
    exact zMul_congr (zEq_refl _) (zMul_congr (zEq_refl dZ) (zAdd_congr (zMul_congr (toZ_sub z10 z00) (zEq_refl A0n)) (zMul_congr (toZ_sub z11 z01) (zEq_refl A1n))))
  -- Sum htab over all (w, t) in ts
  have hsum_ts : ∀ ts : List (Nat × PureMooreTable),
      zLe (zMul (zOfNat (JointDist.weightSum ts)) (zMul Ad (zMul dZ (toZ (tgt * S)))))
          (zAdd (zMul Ad (zMul dZ (zMul sZ (zAdd (zMul (zOfNat (JointDist.weightSum ts)) (toZ kS))
                                            (zAdd (zMul (zOfNat (jdZSum false false ts)) (toZ s0S))
                                                  (zMul (zOfNat (jdZSum false true ts))  (toZ s1S)))))))
            (zAdd (zMul Ad (zMul sZ
                    (zAdd (zMul (toZ m0) (zSub (zMul (zOfNat (JointDist.weightSum ts)) (zOfNat (d.p1Num false false))) (zMul (zOfNat (JointDist.p1Sum false false ts)) dZ)))
                      (zAdd (zMul (toZ m1) (zSub (zMul (zOfNat (JointDist.weightSum ts)) (zOfNat (d.p1Num false true)))  (zMul (zOfNat (JointDist.p1Sum false true ts))  dZ)))
                        (zAdd (zMul (toZ m2) (zSub (zMul (zOfNat (JointDist.weightSum ts)) (zOfNat (d.p1Num true  false))) (zMul (zOfNat (JointDist.p1Sum true  false ts)) dZ)))
                              (zMul (toZ m3) (zSub (zMul (zOfNat (JointDist.weightSum ts)) (zOfNat (d.p1Num true  true)))  (zMul (zOfNat (JointDist.p1Sum true  true ts))  dZ))))))))
                  (zMul (zOfNat (S_nat * S_nat)) (zMul dZ
                    (zAdd (zMul (zSub (zOfNat (jdZSum true false ts)) (zOfNat (jdZSum false false ts))) A0n)
                          (zMul (zSub (zOfNat (jdZSum true true ts))  (zOfNat (jdZSum false true ts)))  A1n)))))) := by
    intro ts
    induction ts with
    | nil =>
      dsimp [JointDist.weightSum, jdZSum, JointDist.p1Sum]
      have hzL (u : Z) : zEq (zMul (zOfNat 0) u) (0, 0) := by dsimp [zEq, zMul, zOfNat]; rw [Nat.zero_mul, Nat.zero_mul]
      have hzR (u : Z) : zEq (zMul u (0, 0)) (0, 0) := by dsimp [zEq, zMul]
      have hzSub : zEq (zSub (0, 0) (0, 0)) (0, 0) := rfl
      have h0R1 : zEq (zMul Ad (zMul dZ (zMul sZ (zAdd (zMul (zOfNat 0) (toZ kS)) (zAdd (zMul (zOfNat 0) (toZ s0S)) (zMul (zOfNat 0) (toZ s1S))))))) (0, 0) :=
        zEq_trans (zMul_congr (zEq_refl Ad) (zMul_congr (zEq_refl dZ) (zMul_congr (zEq_refl sZ)
          (zEq_trans (zAdd_congr (hzL _) (zEq_trans (zAdd_congr (hzL _) (hzL _)) (zAdd_zero_r _))) (zAdd_zero_r _)))))
          (zEq_trans (zMul_congr (zEq_refl Ad) (zMul_congr (zEq_refl dZ) (hzR sZ))) (zEq_trans (zMul_congr (zEq_refl Ad) (hzR dZ)) (hzR Ad)))
      have h0R2 : zEq (zMul Ad (zMul sZ
          (zAdd (zMul (toZ m0) (zSub (zMul (zOfNat 0) (zOfNat (d.p1Num false false))) (zMul (zOfNat 0) dZ)))
            (zAdd (zMul (toZ m1) (zSub (zMul (zOfNat 0) (zOfNat (d.p1Num false true)))  (zMul (zOfNat 0) dZ)))
              (zAdd (zMul (toZ m2) (zSub (zMul (zOfNat 0) (zOfNat (d.p1Num true  false))) (zMul (zOfNat 0) dZ)))
                    (zMul (toZ m3) (zSub (zMul (zOfNat 0) (zOfNat (d.p1Num true  true)))  (zMul (zOfNat 0) dZ)))))))) (0, 0) := by
        have ht (mk : Int) (p : Nat) : zEq (zMul (toZ mk) (zSub (zMul (zOfNat 0) (zOfNat p)) (zMul (zOfNat 0) dZ))) (0, 0) :=
          zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zSub_congr (hzL _) (hzL _)) hzSub)) (hzR _)
        exact zEq_trans (zMul_congr (zEq_refl Ad) (zMul_congr (zEq_refl sZ)
          (zEq_trans (zAdd_congr (ht _ _) (zEq_trans (zAdd_congr (ht _ _) (zEq_trans (zAdd_congr (ht _ _) (ht _ _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))))
          (zEq_trans (zMul_congr (zEq_refl Ad) (hzR sZ)) (hzR Ad))
      have h0R3 : zEq (zMul (zOfNat (S_nat * S_nat)) (zMul dZ
          (zAdd (zMul (zSub (zOfNat 0) (zOfNat 0)) A0n) (zMul (zSub (zOfNat 0) (zOfNat 0)) A1n)))) (0, 0) :=
        zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl dZ)
          (zEq_trans (zAdd_congr (hzL A0n) (hzL A1n)) (zAdd_zero_r _))))
          (zEq_trans (zMul_congr (zEq_refl _) (hzR dZ)) (hzR _))
      have h0R : zEq (zAdd _ (zAdd _ _)) (0, 0) :=
        zEq_trans (zAdd_congr h0R1 (zEq_trans (zAdd_congr h0R2 h0R3) (zAdd_zero_r _))) (zAdd_zero_r _)
      exact zLe_congr (zEq_symm (hzL _)) (zEq_symm h0R) (zLe_refl (0, 0))
    | cons hd tl ih =>
      cases hd with | mk w t =>
      have hw_nn : zLe (0, 0) (zOfNat w) := by dsimp [zLe, zOfNat]; exact Nat.zero_le _
      have hhd := zMul_le_mul_nonneg hw_nn (htab t)
      have htot := zLe_add hhd ih
      have hbool_w (bf : Bool) : zEq (zMul (zOfNat w) (toZ (boolInt bf))) (zOfNat (if bf then w else 0)) := by
        cases bf with
        | false => rfl
        | true  => dsimp [boolInt, zEq, zMul, toZ, zOfNat]; rw [Nat.mul_one]
      have hL : zEq (zAdd (zMul (zOfNat w) (zMul Ad (zMul dZ (toZ (tgt * S)))))
                          (zMul (zOfNat (JointDist.weightSum tl)) (zMul Ad (zMul dZ (toZ (tgt * S))))))
                    (zMul (zOfNat (JointDist.weightSum ((w, t) :: tl))) (zMul Ad (zMul dZ (toZ (tgt * S))))) :=
        zEq_symm (zAdd_mul (zOfNat w) (zOfNat (JointDist.weightSum tl)) _)
      refine zLe_congr hL ?_ htot
      have sw4 (a b c d : Z) : zEq (zAdd (zAdd a b) (zAdd c d)) (zAdd (zAdd a c) (zAdd b d)) := by
        dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm a.1 b.1 c.1 d.1, Nat.add_add_add_comm a.2 b.2 c.2 d.2]
      refine zEq_trans (zAdd_congr (zMul_add (zOfNat w) _ _) (zEq_refl _)) (zEq_trans (sw4 _ _ _ _) (zAdd_congr ?_ ?_))
      · -- Constant + s0S + s1S block
        have hf (x : Z) : zEq (zMul (zOfNat w) (zMul Ad (zMul dZ (zMul sZ x)))) (zMul Ad (zMul dZ (zMul sZ (zMul (zOfNat w) x)))) := by
          refine zEq_trans (zEq_symm (zMul_assoc (zOfNat w) Ad _)) (zEq_trans (zMul_congr (zMul_comm (zOfNat w) Ad) (zEq_refl _)) (zEq_trans (zMul_assoc Ad (zOfNat w) _) (zMul_congr (zEq_refl Ad) ?_)))
          refine zEq_trans (zEq_symm (zMul_assoc (zOfNat w) dZ _)) (zEq_trans (zMul_congr (zMul_comm (zOfNat w) dZ) (zEq_refl _)) (zEq_trans (zMul_assoc dZ (zOfNat w) _) (zMul_congr (zEq_refl dZ) ?_)))
          exact zEq_trans (zEq_symm (zMul_assoc (zOfNat w) sZ x)) (zEq_trans (zMul_congr (zMul_comm (zOfNat w) sZ) (zEq_refl x)) (zMul_assoc sZ (zOfNat w) x))
        refine zEq_trans (zAdd_congr (hf _) (zEq_refl _)) ?_
        refine zEq_trans (zEq_symm (zMul_add Ad _ _)) (zMul_congr (zEq_refl Ad)
          (zEq_trans (zEq_symm (zMul_add dZ _ _)) (zMul_congr (zEq_refl dZ)
            (zEq_trans (zEq_symm (zMul_add sZ _ _)) (zMul_congr (zEq_refl sZ) ?_)))))
        refine zEq_trans (zAdd_congr (zEq_trans (zMul_add (zOfNat w) _ _) (zAdd_congr (zEq_refl _) (zMul_add (zOfNat w) _ _))) (zEq_refl _)) ?_
        refine zEq_trans (sw4 _ _ _ _) (zAdd_congr (zEq_symm (zAdd_mul (zOfNat w) (zOfNat (JointDist.weightSum tl)) (toZ kS))) ?_)
        refine zEq_trans (sw4 _ _ _ _) (zAdd_congr ?_ ?_)
        · exact zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_assoc _ _ (toZ s0S))) (zMul_congr (hbool_w _) (zEq_refl _))) (zEq_refl _))
            (zEq_symm (zAdd_mul (zOfNat (if routeIsZero (t.read (t.upd false false)) = true then w else 0)) (zOfNat (jdZSum false false tl)) (toZ s0S)))
        · exact zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_assoc _ _ (toZ s1S))) (zMul_congr (hbool_w _) (zEq_refl _))) (zEq_refl _))
            (zEq_symm (zAdd_mul (zOfNat (if routeIsZero (t.read (t.upd false true)) = true then w else 0)) (zOfNat (jdZSum false true tl)) (toZ s1S)))
      · refine zEq_trans (zAdd_congr (zMul_add (zOfNat w) _ _) (zEq_refl _)) (zEq_trans (sw4 _ _ _ _) (zAdd_congr ?_ ?_))
        · -- Mu block
          have hfm (x : Z) : zEq (zMul (zOfNat w) (zMul Ad (zMul sZ x))) (zMul Ad (zMul sZ (zMul (zOfNat w) x))) := by
            refine zEq_trans (zEq_symm (zMul_assoc (zOfNat w) Ad _)) (zEq_trans (zMul_congr (zMul_comm (zOfNat w) Ad) (zEq_refl _)) (zEq_trans (zMul_assoc Ad (zOfNat w) _) (zMul_congr (zEq_refl Ad) ?_)))
            exact zEq_trans (zEq_symm (zMul_assoc (zOfNat w) sZ x)) (zEq_trans (zMul_congr (zMul_comm (zOfNat w) sZ) (zEq_refl x)) (zMul_assoc sZ (zOfNat w) x))
          have hmu_term (mk : Int) (q x : Bool) :
              zEq (zAdd (zMul (zOfNat w) (zMul (toZ mk) (zSub (zOfNat (d.p1Num q x)) (zMul (toZ (boolInt (t.upd q x))) dZ))))
                        (zMul (toZ mk) (zSub (zMul (zOfNat (JointDist.weightSum tl)) (zOfNat (d.p1Num q x))) (zMul (zOfNat (JointDist.p1Sum q x tl)) dZ))))
                  (zMul (toZ mk) (zSub (zMul (zOfNat (JointDist.weightSum ((w, t) :: tl))) (zOfNat (d.p1Num q x))) (zMul (zOfNat (JointDist.p1Sum q x ((w, t) :: tl))) dZ))) := by
            have e1 : zEq (zMul (zOfNat w) (zMul (toZ mk) (zSub (zOfNat (d.p1Num q x)) (zMul (toZ (boolInt (t.upd q x))) dZ))))
                          (zMul (toZ mk) (zSub (zMul (zOfNat w) (zOfNat (d.p1Num q x))) (zMul (zOfNat (if t.upd q x then w else 0)) dZ))) :=
              zEq_trans (zEq_symm (zMul_assoc (zOfNat w) (toZ mk) _))
                (zEq_trans (zMul_congr (zMul_comm (zOfNat w) (toZ mk)) (zEq_refl _))
                  (zEq_trans (zMul_assoc (toZ mk) (zOfNat w) _)
                    (zMul_congr (zEq_refl (toZ mk))
                      (zEq_trans (zMul_sub (zOfNat w) _ _)
                        (zSub_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc _ _ dZ)) (zMul_congr (hbool_w _) (zEq_refl dZ))))))))
            have sub_add (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zSub (zAdd a c) (zAdd b d)) := by
              dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_add_add_comm a.2 b.1 c.2 d.1]
            refine zEq_trans (zAdd_congr e1 (zEq_refl _)) (zEq_trans (zEq_symm (zMul_add (toZ mk) _ _)) (zMul_congr (zEq_refl (toZ mk)) ?_))
            exact zEq_trans (sub_add _ _ _ _)
              (zSub_congr (zEq_symm (zAdd_mul (zOfNat w) (zOfNat (JointDist.weightSum tl)) (zOfNat (d.p1Num q x))))
                (zEq_symm (zAdd_mul (zOfNat (if t.upd q x = true then w else 0)) (zOfNat (JointDist.p1Sum q x tl)) dZ)))
          refine zEq_trans (zAdd_congr (hfm _) (zEq_refl _)) (zEq_trans (zEq_symm (zMul_add Ad _ _)) (zMul_congr (zEq_refl Ad) (zEq_trans (zEq_symm (zMul_add sZ _ _)) (zMul_congr (zEq_refl sZ) ?_))))
          refine zEq_trans (zAdd_congr (zEq_trans (zMul_add (zOfNat w) _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zMul_add (zOfNat w) _ _) (zAdd_congr (zEq_refl _) (zMul_add (zOfNat w) _ _))))) (zEq_refl _)) ?_
          refine zEq_trans (sw4 _ _ _ _) (zAdd_congr (hmu_term m0 false false) ?_)
          refine zEq_trans (sw4 _ _ _ _) (zAdd_congr (hmu_term m1 false true) ?_)
          exact zEq_trans (sw4 _ _ _ _) (zAdd_congr (hmu_term m2 true false) (hmu_term m3 true true))
        · -- A0n, A1n block
          have hfA (x : Z) : zEq (zMul (zOfNat w) (zMul (zOfNat (S_nat * S_nat)) (zMul dZ x)))
                                 (zMul (zOfNat (S_nat * S_nat)) (zMul dZ (zMul (zOfNat w) x))) :=
            zEq_trans (zEq_symm (zMul_assoc (zOfNat w) (zOfNat (S_nat * S_nat)) _))
              (zEq_trans (zMul_congr (zMul_comm (zOfNat w) (zOfNat (S_nat * S_nat))) (zEq_refl _))
                (zEq_trans (zMul_assoc (zOfNat (S_nat * S_nat)) (zOfNat w) _)
                  (zMul_congr (zEq_refl _)
                    (zEq_trans (zEq_symm (zMul_assoc (zOfNat w) dZ x))
                      (zEq_trans (zMul_congr (zMul_comm (zOfNat w) dZ) (zEq_refl x)) (zMul_assoc dZ (zOfNat w) x))))))
          have hdz (x : Bool) (An : Z) :
              zEq (zAdd (zMul (zOfNat w) (zMul (zSub (toZ (boolInt (routeIsZero (t.read (t.upd true x))))) (toZ (boolInt (routeIsZero (t.read (t.upd false x)))))) An))
                        (zMul (zSub (zOfNat (jdZSum true x tl)) (zOfNat (jdZSum false x tl))) An))
                  (zMul (zSub (zOfNat (jdZSum true x ((w, t) :: tl))) (zOfNat (jdZSum false x ((w, t) :: tl)))) An) := by
            have sub_add (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zSub (zAdd a c) (zAdd b d)) := by
              dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_add_add_comm a.2 b.1 c.2 d.1]
            have e1 : zEq (zMul (zOfNat w) (zSub (toZ (boolInt (routeIsZero (t.read (t.upd true x))))) (toZ (boolInt (routeIsZero (t.read (t.upd false x)))))))
                          (zSub (zOfNat (if routeIsZero (t.read (t.upd true x)) then w else 0)) (zOfNat (if routeIsZero (t.read (t.upd false x)) then w else 0))) :=
              zEq_trans (zMul_sub (zOfNat w) _ _) (zSub_congr (hbool_w _) (hbool_w _))
            exact zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_assoc _ _ An)) (zMul_congr e1 (zEq_refl An))) (zEq_refl _))
              (zEq_trans (zEq_symm (zAdd_mul _ _ An)) (zMul_congr (sub_add _ _ _ _) (zEq_refl An)))
          refine zEq_trans (zAdd_congr (hfA _) (zEq_refl _)) (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_add dZ _ _)) (zMul_congr (zEq_refl dZ) ?_))))
          exact zEq_trans (zAdd_congr (zMul_add (zOfNat w) _ _) (zEq_refl _))
            (zEq_trans (sw4 _ _ _ _) (zAdd_congr (hdz false A0n) (hdz true A1n)))
  -- Instantiate ts := d.tables, cancel mu = 0, cancel d.D * S_nat > 0!
  have hmain := hsum_ts d.tables
  rw [hv.2] at hmain
  have hmu0 (q x : Bool) : zEq (zSub (zMul dZ (zOfNat (d.p1Num q x))) (zMul (zOfNat (JointDist.p1Sum q x d.tables)) dZ)) (0, 0) :=
    zEq_trans (zSub_congr (zEq_refl _) (zMul_comm (zOfNat (d.p1Num q x)) dZ)) (zSub_self _)
  have hmu_zero : zEq (zMul Ad (zMul sZ
      (zAdd (zMul (toZ m0) (zSub (zMul dZ (zOfNat (d.p1Num false false))) (zMul (zOfNat (JointDist.p1Sum false false d.tables)) dZ)))
        (zAdd (zMul (toZ m1) (zSub (zMul dZ (zOfNat (d.p1Num false true)))  (zMul (zOfNat (JointDist.p1Sum false true d.tables))  dZ)))
          (zAdd (zMul (toZ m2) (zSub (zMul dZ (zOfNat (d.p1Num true  false))) (zMul (zOfNat (JointDist.p1Sum true  false d.tables)) dZ)))
                (zMul (toZ m3) (zSub (zMul dZ (zOfNat (d.p1Num true  true)))  (zMul (zOfNat (JointDist.p1Sum true  true d.tables))  dZ)))))))) (0, 0) := by
    have hz (u : Z) : zEq (zMul u (0, 0)) (0, 0) := by dsimp [zEq, zMul]
    have h4 : zEq (zAdd (zMul (toZ m0) (zSub (zMul dZ (zOfNat (d.p1Num false false))) (zMul (zOfNat (JointDist.p1Sum false false d.tables)) dZ)))
                    (zAdd (zMul (toZ m1) (zSub (zMul dZ (zOfNat (d.p1Num false true)))  (zMul (zOfNat (JointDist.p1Sum false true d.tables))  dZ)))
                      (zAdd (zMul (toZ m2) (zSub (zMul dZ (zOfNat (d.p1Num true  false))) (zMul (zOfNat (JointDist.p1Sum true  false d.tables)) dZ)))
                            (zMul (toZ m3) (zSub (zMul dZ (zOfNat (d.p1Num true  true)))  (zMul (zOfNat (JointDist.p1Sum true  true d.tables))  dZ)))))) (0, 0) :=
      zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) (hmu0 false false)) (hz _))
        (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) (hmu0 false true)) (hz _))
          (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) (hmu0 true false)) (hz _))
                                 (zEq_trans (zMul_congr (zEq_refl _) (hmu0 true true)) (hz _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
    exact zEq_trans (zMul_congr (zEq_refl Ad) (zEq_trans (zMul_congr (zEq_refl sZ) h4) (hz sZ))) (hz Ad)
  have hDS_pos : zLt (0, 0) (zMul dZ sZ) := zMul_pos_pos hDpos hSpos
  have hL_f : zEq (zMul dZ (zMul Ad (zMul dZ (toZ (tgt * S)))))
                  (zMul (zMul dZ sZ) (zMul Ad (zMul dZ (toZ tgt)))) := by
    refine zEq_trans (zMul_congr (zEq_refl dZ) (zMul_congr (zEq_refl Ad) (zMul_congr (zEq_refl dZ) (zEq_trans (toZ_mul tgt S) (zMul_comm (toZ tgt) sZ))))) ?_
    refine zEq_trans (zMul_congr (zEq_refl dZ) (zMul_congr (zEq_refl Ad) (zEq_trans (zEq_symm (zMul_assoc dZ sZ (toZ tgt))) (zEq_trans (zMul_congr (zMul_comm dZ sZ) (zEq_refl _)) (zMul_assoc sZ dZ (toZ tgt)))))) ?_
    refine zEq_trans (zMul_congr (zEq_refl dZ) (zEq_trans (zEq_symm (zMul_assoc Ad sZ _)) (zEq_trans (zMul_congr (zMul_comm Ad sZ) (zEq_refl _)) (zMul_assoc sZ Ad _)))) ?_
    exact zEq_symm (zMul_assoc dZ sZ _)
  have hR_f : zEq (zAdd (zMul Ad (zMul dZ (zMul sZ (zAdd (zMul dZ (toZ kS))
                                                    (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s0S))
                                                          (zMul (zOfNat (jdZNum d false true))  (toZ s1S)))))))
                    (zAdd (zMul Ad (zMul sZ
                            (zAdd (zMul (toZ m0) (zSub (zMul dZ (zOfNat (d.p1Num false false))) (zMul (zOfNat (JointDist.p1Sum false false d.tables)) dZ)))
                              (zAdd (zMul (toZ m1) (zSub (zMul dZ (zOfNat (d.p1Num false true)))  (zMul (zOfNat (JointDist.p1Sum false true d.tables))  dZ)))
                                (zAdd (zMul (toZ m2) (zSub (zMul dZ (zOfNat (d.p1Num true  false))) (zMul (zOfNat (JointDist.p1Sum true  false d.tables)) dZ)))
                                      (zMul (toZ m3) (zSub (zMul dZ (zOfNat (d.p1Num true  true)))  (zMul (zOfNat (JointDist.p1Sum true  true d.tables))  dZ))))))))
                          (zMul (zOfNat (S_nat * S_nat)) (zMul dZ
                            (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                  (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n))))))
                  (zMul (zMul dZ sZ)
                    (zAdd (zMul Ad (zAdd (zMul dZ (toZ kS))
                                     (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s0S))
                                           (zMul (zOfNat (jdZNum d false true))  (toZ s1S)))))
                          (zMul sZ (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                         (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n))))) := by
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr hmu_zero (zEq_refl _)) (zAdd_zero_l _))) ?_
    refine zEq_trans (zAdd_congr ?_ ?_) (zEq_symm (zMul_add (zMul dZ sZ) _ _))
    · exact zEq_trans (zMul_congr (zEq_refl Ad) (zEq_symm (zMul_assoc dZ sZ _)))
        (zEq_trans (zEq_symm (zMul_assoc Ad (zMul dZ sZ) _))
          (zEq_trans (zMul_congr (zMul_comm Ad (zMul dZ sZ)) (zEq_refl _)) (zMul_assoc (zMul dZ sZ) Ad _)))
    · exact zEq_trans (zMul_congr (zEq_symm (zMul_ofNat S_nat S_nat)) (zEq_refl _))
        (zEq_trans (zMul_assoc sZ sZ _)
          (zEq_trans (zMul_congr (zEq_refl sZ)
            (zEq_trans (zEq_symm (zMul_assoc sZ dZ _))
              (zEq_trans (zMul_congr (zMul_comm sZ dZ) (zEq_refl _)) (zMul_assoc dZ sZ _))))
            (zEq_trans (zEq_symm (zMul_assoc sZ dZ _)) (zMul_congr (zMul_comm sZ dZ) (zEq_refl _)))))
  exact zLe_of_mul_pos hDS_pos (zLe_congr hL_f hR_f hmain)

/-! ### Exact Linearity of `jdCycleWalk` and 6-Cycle Rational Cost Formulas -/

private theorem jd_cycleWalk_add (d : JointDist) :
    ∀ (xp : Bool) (seq : List Bool) (n1 b1 n2 b2 : Nat),
      jdCycleWalk d xp seq (n1 + n2) (b1 + b2) =
      let r1 := jdCycleWalk d xp seq n1 b1
      let r2 := jdCycleWalk d xp seq n2 b2
      (r1.1 + r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)
  | _, [], _, _, _, _ => rfl
  | xp, x :: xs, n1, b1, n2, b2 => by
    have hn : jdNextNum d x (n1 + n2) (b1 + b2) = jdNextNum d x n1 b1 + jdNextNum d x n2 b2 := by
      dsimp [jdNextNum]
      rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]
    have hb : jdNextBar d x (n1 + n2) (b1 + b2) = jdNextBar d x n1 b1 + jdNextBar d x n2 b2 := by
      dsimp [jdNextBar]
      rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]
    dsimp [jdCycleWalk]
    rw [hn, hb, jd_cycleWalk_add d x xs _ _ _ _]
    dsimp only
    apply congrArg (Prod.mk _); apply congrArg (Prod.mk _)
    have hc : ((b1 + b2) * d.stepCostNum false xp x + (n1 + n2) * d.stepCostNum true xp x) * d.D ^ xs.length =
              (b1 * d.stepCostNum false xp x + n1 * d.stepCostNum true xp x) * d.D ^ xs.length +
              (b2 * d.stepCostNum false xp x + n2 * d.stepCostNum true xp x) * d.D ^ xs.length := by
      rw [dist2 b1 b2, dist2 n1 n2, Nat.add_add_add_comm, dist2]
    rw [hc, Nat.add_add_add_comm]

private theorem jd_cycleWalk_linear (d : JointDist) (xp : Bool) (seq : List Bool) (num bar : Nat) :
    let w0 := jdCycleWalk d xp seq 0 1
    let w1 := jdCycleWalk d xp seq 1 0
    jdCycleWalk d xp seq num bar =
    (bar * w0.1 + num * w1.1, bar * w0.2.1 + num * w1.2.1, bar * w0.2.2 + num * w1.2.2) := by
  dsimp only
  have hn : bar * 0 + num * 1 = num := by rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  have hb : bar * 1 + num * 0 = bar := by rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have h1 := jd_cycleWalk_add d xp seq (bar * 0) (bar * 1) (num * 1) (num * 0)
  rw [hn, hb, jd_cycleWalk_scale d bar xp seq 0 1, jd_cycleWalk_scale d num xp seq 1 0] at h1
  exact h1

private theorem isInv_of_walk01 (d : JointDist) (hv : jdValid d) (seq : List Bool)
    (hpos : 0 < (jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1) :
    IsInvCycle d seq (jdCycleWalk d (lastBit seq) seq 0 1).1 (jdCycleWalk d (lastBit seq) seq 1 0).2.1 := by
  refine ⟨hpos, ?_⟩
  rw [jd_cycleWalk_linear d (lastBit seq) seq]
  dsimp only
  have h1 := jd_cycleWalk_sum d hv (lastBit seq) seq 1 0
  rw [Nat.add_zero, Nat.one_mul] at h1
  rw [Nat.mul_comm (jdCycleWalk d (lastBit seq) seq 1 0).2.1, ← Nat.mul_add,
      Nat.add_comm (jdCycleWalk d (lastBit seq) seq 1 0).2.1, h1]

private theorem cycleCostGe_of_endpoints (d : JointDist) (hv : jdValid d) (seq : List Bool) (Tnum Tden : Nat)
    (h0 : CycleCostGe d seq 0 1 Tnum Tden) (h1 : CycleCostGe d seq 1 0 Tnum Tden) :
    ∃ num bar, IsInvCycle d seq num bar ∧ CycleCostGe d seq num bar Tnum Tden := by
  let w0 := jdCycleWalk d (lastBit seq) seq 0 1
  let w1 := jdCycleWalk d (lastBit seq) seq 1 0
  cases hden : w0.1 + w1.2.1 with
  | zero =>
    have hw0 : w0.1 = 0 := by
      cases hw : w0.1 with
      | zero => rfl
      | succ k => rw [hw, Nat.succ_add] at hden; exact Nat.noConfusion hden
    exact ⟨0, 1, ⟨Nat.zero_lt_one, by change w0.1 = 0 * d.D ^ seq.length; rw [hw0, Nat.zero_mul]⟩, h0⟩
  | succ k =>
    have hpos : 0 < w0.1 + w1.2.1 := by rw [hden]; exact Nat.zero_lt_succ k
    refine ⟨w0.1, w1.2.1, isInv_of_walk01 d hv seq hpos, ?_⟩
    dsimp [CycleCostGe] at h0 h1 ⊢
    rw [Nat.mul_one] at h0
    rw [Nat.mul_one] at h1
    rw [jd_cycleWalk_linear d (lastBit seq) seq w0.1 w1.2.1]
    dsimp only
    have hm0 := Nat.mul_le_mul_left w1.2.1 h0
    have hm1 := Nat.mul_le_mul_left w0.1 h1
    have htot := Nat.add_le_add hm0 hm1
    rw [← assoc2 w1.2.1 Tden w0.2.2, Nat.mul_comm w1.2.1 Tden, assoc2 Tden w1.2.1 w0.2.2,
        ← assoc2 w0.1 Tden w1.2.2, Nat.mul_comm w0.1 Tden, assoc2 Tden w0.1 w1.2.2, ← Nat.mul_add Tden] at htot
    refine Nat.le_trans ?_ htot
    have hL : Tnum * (seq.length * (w0.1 + w1.2.1) * d.D ^ seq.length) =
              w1.2.1 * (Tnum * (seq.length * d.D ^ seq.length)) + w0.1 * (Tnum * (seq.length * d.D ^ seq.length)) := by
      rw [← dist2 w1.2.1 w0.1, Nat.add_comm w1.2.1 w0.1,
          Nat.mul_comm (w0.1 + w1.2.1), assoc2 Tnum (seq.length * d.D ^ seq.length),
          assoc2 seq.length (d.D ^ seq.length), Nat.mul_comm (d.D ^ seq.length) (w0.1 + w1.2.1),
          ← assoc2 seq.length (w0.1 + w1.2.1)]
    rw [hL]; exact Nat.le_refl _

private theorem enc_add_rat {ctx : NoiseCtx} {a b : SAa} {n1 d1 n2 d2 : Z}
    (ha : Enc ctx a n1 d1) (hb : Enc ctx b n2 d2) :
    Enc ctx (a.add b) (zAdd (zMul d2 n1) (zMul d1 n2)) (zMul d1 d2) :=
  enc_add (enc_congr (zEq_refl _) (zMul_comm d2 d1) (enc_scale_rat hb.1 ha)) (enc_scale_rat ha.1 hb)

private theorem enc_sub_rat {ctx : NoiseCtx} {a b : SAa} {n1 d1 n2 d2 : Z}
    (ha : Enc ctx a n1 d1) (hb : Enc ctx b n2 d2) :
    Enc ctx (a.sub b) (zSub (zMul d2 n1) (zMul d1 n2)) (zMul d1 d2) :=
  enc_sub (enc_congr (zEq_refl _) (zMul_comm d2 d1) (enc_scale_rat hb.1 ha)) (enc_scale_rat ha.1 hb)

private theorem enc_one (ctx : NoiseCtx) : Enc ctx (SAa.pt S) (1, 0) (1, 0) := by
  have hSpos : zLt (0, 0) (zOfNat S_nat) := zLt_ofNat_pos (by decide)
  have h := enc_pt ctx S
  -- Enc ctx (SAa.pt S) (zOfNat S_nat) (zOfNat S_nat) → cancel S_nat!
  refine ⟨by dsimp [zLt]; exact Nat.zero_lt_one, h.2.1, ?_⟩
  have h1 := h.2.2
  have hL : zEq (zSub (zMul (zOfNat (S_nat * ctx.M)) (toZ S)) (zMul (zOfNat S_nat) ((SAa.pt S).evalLin ctx)))
                (zMul (zOfNat S_nat) (zSub (zMul (zOfNat (S_nat * ctx.M)) (1, 0)) (zMul (1, 0) ((SAa.pt S).evalLin ctx)))) := by
    have h1r (x : Z) : zEq (zMul x (1, 0)) x := by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
    have h1l (x : Z) : zEq (zMul (1, 0) x) x := zEq_trans (zMul_comm (1, 0) x) (h1r x)
    refine zEq_trans ?_ (zEq_symm (zMul_sub (zOfNat S_nat) _ _))
    exact zSub_congr
      (zEq_trans (zMul_comm _ (zOfNat S_nat)) (zMul_congr (zEq_refl _) (zEq_symm (h1r _))))
      (zMul_congr (zEq_refl _) (zEq_symm (h1l _)))
  have hR : zEq (zMul (zOfNat S_nat) (zMul (zOfNat ctx.M) (toZ (SAa.pt S).err)))
                (zMul (zOfNat S_nat) (zMul (1, 0) (zMul (zOfNat ctx.M) (toZ (SAa.pt S).err)))) := by
    have h1l (x : Z) : zEq (zMul (1, 0) x) x := by dsimp [zEq, zMul]; rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact zMul_congr (zEq_refl _) (zEq_symm (h1l _))
  exact zAbsLe_of_mul_pos hSpos (zAbsLe_congr hL hR h1)

private theorem enc_zero (ctx : NoiseCtx) : Enc ctx (SAa.pt 0) (0, 0) (1, 0) := by
  refine ⟨by dsimp [zLt]; exact Nat.zero_lt_one, zLe_refl (0, 0), ?_⟩
  have h0 (t : Z) : zEq (zMul (toZ 0) t) (0, 0) := by dsimp [zEq, zMul, toZ]; rw [Nat.zero_mul, Nat.zero_mul]
  have hlin : zEq ((SAa.pt 0).evalLin ctx) (0, 0) := by
    dsimp [SAa.evalLin, SAa.pt]
    exact zEq_trans (zAdd_congr (by dsimp [zEq, zMul, toZ])
      (zEq_trans (zAdd_congr (h0 _) (zEq_trans (zAdd_congr (h0 _) (zEq_trans (zAdd_congr (h0 _) (h0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
  have hL : zEq (0, 0) (zSub (zMul (zOfNat (S_nat * ctx.M)) (0, 0)) (zMul (1, 0) ((SAa.pt 0).evalLin ctx))) := by
    have hz1 : zEq (zMul (zOfNat (S_nat * ctx.M)) (0, 0)) (0, 0) := by dsimp [zEq, zMul]
    have hz2 : zEq (zMul (1, 0) (0, 0)) (0, 0) := by dsimp [zEq, zMul]
    exact zEq_symm (zEq_trans (zSub_congr hz1 (zEq_trans (zMul_congr (zEq_refl (1, 0)) hlin) hz2)) rfl)
  have hR : zEq (0, 0) (zMul (1, 0) (zMul (zOfNat ctx.M) (toZ 0))) := by dsimp [zEq, zMul, toZ]
  exact zAbsLe_congr hL hR ⟨zLe_refl _, zLe_refl _⟩

private theorem jdStepCost_Z (d : JointDist) (hv : jdValid d) (xp x : Bool) (num bar : Nat) :
    let N := zOfNat (num + bar)
    let D := zOfNat d.D
    let z0 := zOfNat (jdZNum d false x)
    let dz := zSub (zOfNat (jdZNum d true x)) (zOfNat (jdZNum d false x))
    zEq (zOfNat (bar * d.stepCostNum false xp x + num * d.stepCostNum true xp x))
        (if xp then zAdd (zMul N (zAdd D (zMul (4, 0) z0))) (zMul (zOfNat num) (zMul (4, 0) dz))
               else zAdd (zMul N (zSub (zMul (5, 0) D) (zMul (4, 0) z0))) (zMul (zOfNat num) (zMul (0, 4) dz))) := by
  cases xp with
  | true =>
    dsimp only
    rw [jd_stepCost_true d hv false x, jd_stepCost_true d hv true x]
    dsimp [zEq, zAdd, zSub, zMul, zOfNat]
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
        Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.add_zero,
        Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
        Nat.mul_zero, Nat.zero_add, Nat.zero_add,
        Nat.mul_add bar, Nat.mul_add num, dist2 num bar, Nat.mul_add num, Nat.mul_add bar]
    rw [Nat.add_add_add_comm (bar * d.D) (bar * (4 * jdZNum d false x)) (num * d.D) (num * (4 * jdZNum d true x)),
        Nat.add_comm (bar * d.D) (num * d.D),
        Nat.add_assoc (num * d.D + bar * d.D),
        Nat.add_add_add_comm (num * d.D) (num * (4 * jdZNum d false x)) (bar * d.D) (bar * (4 * jdZNum d false x)),
        Nat.add_assoc (num * d.D + bar * d.D),
        Nat.add_comm (bar * (4 * jdZNum d false x)) (num * (4 * jdZNum d true x)),
        Nat.add_assoc (num * (4 * jdZNum d true x)) (bar * (4 * jdZNum d false x)),
        Nat.add_comm (bar * (4 * jdZNum d false x)) (num * (4 * jdZNum d false x)),
        Nat.add_comm (num * (4 * jdZNum d true x)) (num * (4 * jdZNum d false x) + bar * (4 * jdZNum d false x)),
        Nat.add_assoc (num * (4 * jdZNum d false x)) (bar * (4 * jdZNum d false x)),
        ← Nat.add_assoc (num * (4 * jdZNum d false x)) (bar * (4 * jdZNum d false x))]
  | false =>
    dsimp only
    have h0 := jd_stepCost_false d hv false x
    have h1 := jd_stepCost_false d hv true x
    dsimp [zEq, zAdd, zSub, zMul, zOfNat]
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
        Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add,
        Nat.zero_add, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
    have hA : bar * d.stepCostNum false false x + bar * (4 * jdZNum d false x) = bar * (5 * d.D) := by
      rw [← Nat.mul_add, h0]
    have hB : num * d.stepCostNum true false x + num * (4 * jdZNum d true x) = num * (5 * d.D) := by
      rw [← Nat.mul_add, h1]
    rw [dist2 num bar (5 * d.D), dist2 num bar (4 * jdZNum d false x), ← hA, ← hB]
    rw [Nat.add_comm (num * (4 * jdZNum d false x)) (bar * (4 * jdZNum d false x)),
        Nat.add_assoc (bar * (4 * jdZNum d false x)) (num * (4 * jdZNum d false x)) (num * (4 * jdZNum d true x)),
        Nat.add_comm (num * (4 * jdZNum d false x)) (num * (4 * jdZNum d true x)),
        ← Nat.add_assoc (bar * (4 * jdZNum d false x)) (num * (4 * jdZNum d true x)) (num * (4 * jdZNum d false x)),
        ← Nat.add_assoc (bar * d.stepCostNum false false x + num * d.stepCostNum true false x),
        Nat.add_add_add_comm (bar * d.stepCostNum false false x) (num * d.stepCostNum true false x)
          (bar * (4 * jdZNum d false x)) (num * (4 * jdZNum d true x)),
        Nat.add_comm (bar * d.stepCostNum false false x + bar * (4 * jdZNum d false x))
          (num * d.stepCostNum true false x + num * (4 * jdZNum d true x))]

private theorem jdNextNum_Z (d : JointDist) (x : Bool) (num bar : Nat) :
    zEq (zOfNat (jdNextNum d x num bar))
        (zAdd (zMul (zOfNat (d.p1Num false x)) (zOfNat (num + bar)))
              (zMul (zSub (zOfNat (d.p1Num true x)) (zOfNat (d.p1Num false x))) (zOfNat num))) := by
  dsimp [jdNextNum, zEq, zAdd, zSub, zMul, zOfNat]
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_mul, Nat.zero_add,
      Nat.mul_add (d.p1Num false x) num bar, Nat.add_assoc (d.p1Num false x * bar),
      Nat.add_comm (d.p1Num true x * num) (d.p1Num false x * num),
      ← Nat.add_assoc (d.p1Num false x * bar), Nat.add_comm (d.p1Num false x * bar) (d.p1Num false x * num)]

/-! ### Affine Recurrence & Accumulator Soundness -/

private def affFold (d : JointDist) (a b : Z) (dp : Nat) : List Bool → Z × Z × Nat
  | [] => (a, b, dp)
  | x :: xs =>
    let sx := zSub (zOfNat (d.p1Num true x)) (zOfNat (d.p1Num false x))
    affFold d (zMul sx a) (zAdd (zMul (zOfNat (d.p1Num false x)) (zOfNat dp)) (zMul sx b)) (dp * d.D) xs

private theorem affFold_walk (d : JointDist) (hv : jdValid d) :
    ∀ (seq : List Bool) (xp : Bool) (num bar : Nat) (a b : Z) (dp : Nat) (num0 bar0 : Nat),
      num + bar = (num0 + bar0) * dp →
      zEq (zOfNat num) (zAdd (zMul b (zOfNat (num0 + bar0))) (zMul a (zOfNat num0))) →
      let r := affFold d a b dp seq
      zEq (zOfNat (jdCycleWalk d xp seq num bar).1)
          (zAdd (zMul r.2.1 (zOfNat (num0 + bar0))) (zMul r.1 (zOfNat num0)))
  | [], _, _, _, _, _, _, _, _, _, hnum => hnum
  | x :: xs, xp, num, bar, a, b, dp, num0, bar0, hsum, hnum => by
    dsimp [jdCycleWalk, affFold]
    apply affFold_walk d hv xs x (jdNextNum d x num bar) (jdNextBar d x num bar)
    · rw [jd_next_sum d hv x num bar, hsum, Nat.mul_comm d.D, assoc2]
    · let sx := zSub (zOfNat (d.p1Num true x)) (zOfNat (d.p1Num false x))
      have hstep := jdNextNum_Z d x num bar
      rw [hsum] at hstep
      refine zEq_trans hstep ?_
      have h1 : zEq (zMul (zOfNat (d.p1Num false x)) (zOfNat ((num0 + bar0) * dp)))
                    (zMul (zMul (zOfNat (d.p1Num false x)) (zOfNat dp)) (zOfNat (num0 + bar0))) :=
        zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_ofNat (num0 + bar0) dp)) (zMul_comm (zOfNat (num0 + bar0)) (zOfNat dp))))
          (zEq_symm (zMul_assoc _ _ _))
      have h2 : zEq (zMul sx (zOfNat num))
                    (zAdd (zMul (zMul sx b) (zOfNat (num0 + bar0))) (zMul (zMul sx a) (zOfNat num0))) :=
        zEq_trans (zMul_congr (zEq_refl sx) hnum)
          (zEq_trans (zMul_add sx _ _) (zAdd_congr (zEq_symm (zMul_assoc sx b _)) (zEq_symm (zMul_assoc sx a _))))
      exact zEq_trans (zAdd_congr h1 h2)
        (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr (zEq_symm (zAdd_mul _ _ _)) (zEq_refl _)))

private theorem walk_aff_den (d : JointDist) (hv : jdValid d) (seq : List Bool) :
    let w0 := jdCycleWalk d (lastBit seq) seq 0 1
    let w1 := jdCycleWalk d (lastBit seq) seq 1 0
    let r  := affFold d (1, 0) (0, 0) 1 seq
    zEq (zOfNat w0.1) r.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (zSub (zOfNat (d.D ^ seq.length)) r.1) := by
  dsimp only
  let r := affFold d (1, 0) (0, 0) 1 seq
  have h1r (x : Z) : zEq (zMul x (1, 0)) x := by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
  have h0r (x : Z) : zEq (zMul x (0, 0)) (0, 0) := by dsimp [zEq, zMul]
  have h0l (x : Z) : zEq (zMul (0, 0) x) (0, 0) := by dsimp [zEq, zMul]; rw [Nat.zero_mul, Nat.zero_mul]
  have h1l (x : Z) : zEq (zMul (1, 0) x) x := zEq_trans (zMul_comm (1, 0) x) (h1r x)
  have hw0_raw := affFold_walk d hv seq (lastBit seq) 0 1 (1, 0) (0, 0) 1 0 1 rfl
    (zEq_symm (zEq_trans (zAdd_congr (h0l _) (h0r _)) rfl))
  have hw0 : zEq (zOfNat (jdCycleWalk d (lastBit seq) seq 0 1).1) r.2.1 :=
    zEq_trans hw0_raw (zEq_trans (zAdd_congr (h1r r.2.1) (h0r r.1)) (zAdd_zero_r r.2.1))
  have hw1_raw := affFold_walk d hv seq (lastBit seq) 1 0 (1, 0) (0, 0) 1 1 0 rfl
    (zEq_symm (zEq_trans (zAdd_congr (h0l _) (h1l _)) (zAdd_zero_l _)))
  have hw1 : zEq (zOfNat (jdCycleWalk d (lastBit seq) seq 1 0).1) (zAdd r.2.1 r.1) :=
    zEq_trans hw1_raw (zAdd_congr (h1r r.2.1) (h1r r.1))
  have hsum1 := jd_cycleWalk_sum d hv (lastBit seq) seq 1 0
  rw [Nat.add_zero, Nat.one_mul] at hsum1
  refine ⟨hw0, ?_⟩
  -- w0.1 + w1.2.1 + r.1 = (r.2.1 + r.1) + w1.2.1 = w1.1 + w1.2.1 = D^L!
  have hadd : zEq (zAdd (zOfNat ((jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) r.1)
                  (zOfNat (d.D ^ seq.length)) := by
    have hsplit : zEq (zOfNat ((jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1))
                      (zAdd (zOfNat (jdCycleWalk d (lastBit seq) seq 0 1).1) (zOfNat (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) := rfl
    refine zEq_trans (zAdd_congr hsplit (zEq_refl r.1)) ?_
    refine zEq_trans (zAdd_assoc _ _ r.1) (zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ r.1)) (zEq_trans (zEq_symm (zAdd_assoc _ r.1 _)) ?_))
    refine zEq_trans (zAdd_congr (zEq_trans (zAdd_congr hw0 (zEq_refl r.1)) (zEq_symm hw1)) (zEq_refl _)) ?_
    change zEq (zOfNat ((jdCycleWalk d (lastBit seq) seq 1 0).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) _
    rw [hsum1]; exact zEq_refl _
  dsimp [zEq, zAdd, zSub] at hadd ⊢
  rw [Nat.add_comm (zOfNat (d.D ^ seq.length)).2 r.1.1, ← Nat.add_assoc, hadd]
  dsimp [zOfNat]; rw [Nat.zero_add]

private def AccBound (ctx : NoiseCtx) (d : JointDist) (Tnum Tden : Nat)
    (lSum : Nat) (k12 s012 s112 : Int) (a0 a1 : SAa) : Prop :=
  HasCycleGe d Tnum Tden ∨
  ∃ A0n A1n Ad : Z,
    Enc ctx a0 A0n Ad ∧ Enc ctx a1 A1n Ad ∧
    ((lSum = 0 ∧ zEq A0n (0, 0) ∧ zEq A1n (0, 0) ∧ k12 = 0 ∧ s012 = 0 ∧ s112 = 0) ∨
     zLt (zMul (zOfNat Tden)
               (zAdd (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ k12))
                                (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012))
                                      (zMul (zOfNat (jdZNum d false true))  (toZ s112)))))
                     (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                           (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n))))
         (zMul (zOfNat (Tnum * (12 * lSum))) (zMul Ad (zOfNat d.D))))

private theorem acc_base (ctx : NoiseCtx) (d : JointDist) (Tnum Tden : Nat) :
    AccBound ctx d Tnum Tden 0 0 0 0 (SAa.pt 0) (SAa.pt 0) :=
  Or.inr ⟨(0, 0), (0, 0), (1, 0), enc_zero ctx, enc_zero ctx,
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem zLt_add_lt {a b c d : Z} (h1 : zLt a b) (h2 : zLt c d) : zLt (zAdd a c) (zAdd b d) := by
  dsimp [zLt, zAdd] at h1 h2 ⊢
  rw [Nat.add_add_add_comm a.1 c.1 b.2 d.2, Nat.add_add_add_comm b.1 d.1 a.2 c.2]
  exact Nat.add_lt_add h1 h2

private theorem zMul_lt_mul_pos {k x y : Z} (hk : zLt (0, 0) k) (h : zLt x y) :
    zLt (zMul k x) (zMul k y) := by
  have hsub : zLt (0, 0) (zSub y x) := by
    dsimp [zLt, zSub]; rw [Nat.zero_add, Nat.add_comm y.2 x.1]; exact h
  have hp := zMul_pos_pos hk hsub
  have heq : zEq (zMul k (zSub y x)) (zSub (zMul k y) (zMul k x)) := zMul_sub k y x
  have hp' := zLt_congr (zEq_refl _) heq hp
  dsimp [zLt, zSub] at hp' ⊢
  rw [Nat.zero_add, Nat.add_comm (zMul k y).2 (zMul k x).1] at hp'
  exact hp'

private theorem acc_combine {ctx : NoiseCtx} {d : JointDist} {Tnum Tden : Nat}
    {lSum : Nat} {k12 s012 s112 : Int} {a0 a1 a0' a1' : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    {l : Nat} (hl : 0 < l)
    {seq : List Bool} (hmem : seq ∈ sig6) (hlen_div : seq.length * (12 / seq.length) = 12)
    {num bar : Nat} (hinv : IsInvCycle d seq num bar)
    {dk ds0 ds1 : Int} {dA0 dA1 dAd : Z} (hdAd_pos : zLt (0, 0) dAd)
    (hnew0 : ∀ A0n Ad, Enc ctx a0 A0n Ad → Enc ctx a0' (zAdd (zMul dAd A0n) (zMul Ad dA0)) (zMul Ad dAd))
    (hnew1 : ∀ A1n Ad, Enc ctx a1 A1n Ad → Enc ctx a1' (zAdd (zMul dAd A1n) (zMul Ad dA1)) (zMul Ad dAd))
    (hcost :
      ∃ scale : Nat, 0 < scale ∧
      zEq (zMul (zOfNat scale) (zMul (zOfNat (12 / seq.length)) (zOfNat (l * (jdCycleWalk d (lastBit seq) seq num bar).2.2))))
          (zAdd (zMul dAd (zAdd (zMul (zOfNat d.D) (toZ (dk * (l : Int))))
                            (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (ds0 * (l : Int))))
                                  (zMul (zOfNat (jdZNum d false true))  (toZ (ds1 * (l : Int)))))))
                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) dA0)
                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  dA1))) ∧
      zEq (zMul dAd (zOfNat d.D)) (zOfNat (scale * ((num + bar) * d.D ^ seq.length)))) :
    AccBound ctx d Tnum Tden (lSum + l) (k12 + dk * (l : Int)) (s012 + ds0 * (l : Int)) (s112 + ds1 * (l : Int))
      a0' a1' := by
  cases hprev with
  | inl hwin => exact Or.inl hwin
  | inr hacc =>
    cases Nat.le_total (Tnum * (seq.length * (num + bar) * d.D ^ seq.length))
                       (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2) with
    | inl hge => exact Or.inl ⟨seq, hmem, num, bar, hinv, hge⟩
    | inr hlt_le =>
      cases Nat.eq_or_lt_of_le hlt_le with
      | inl heq => exact Or.inl ⟨seq, hmem, num, bar, hinv, by dsimp [CycleCostGe]; rw [heq]; exact Nat.le_refl _⟩
      | inr hlt =>
        obtain ⟨A0n, A1n, Ad, ha0, ha1, hkind⟩ := hacc
        obtain ⟨scale, hsc_pos, hsc_cost, hsc_den⟩ := hcost
        refine Or.inr ⟨_, _, zMul Ad dAd, hnew0 A0n Ad ha0, hnew1 A1n Ad ha1, Or.inr ?_⟩
        -- Strict inequality for the new cycle!
        have hcyc_lt :
            zLt (zMul (zOfNat Tden)
                  (zAdd (zMul dAd (zAdd (zMul (zOfNat d.D) (toZ (dk * (l : Int))))
                                    (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (ds0 * (l : Int))))
                                          (zMul (zOfNat (jdZNum d false true))  (toZ (ds1 * (l : Int)))))))
                        (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) dA0)
                              (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  dA1))))
                (zMul (zOfNat (Tnum * (12 * l))) (zMul dAd (zOfNat d.D))) := by
          have h12pos : 0 < 12 / seq.length := by
            cases h12 : 12 / seq.length with
            | zero => rw [h12, Nat.mul_zero] at hlen_div; exact Nat.noConfusion hlen_div
            | succ k => exact Nat.zero_lt_succ k
          have hm1 : scale * (12 / seq.length) * l * (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2) <
                     scale * (12 / seq.length) * l * (Tnum * (seq.length * (num + bar) * d.D ^ seq.length)) := by
            have hk : 0 < scale * (12 / seq.length) * l := mul_pos2 (mul_pos2 hsc_pos h12pos) hl
            have hd := Nat.mul_le_mul_left (scale * (12 / seq.length) * l) hlt
            rw [Nat.mul_succ] at hd
            exact Nat.lt_of_lt_of_le (by
              have h0 := Nat.add_lt_add_left hk (scale * (12 / seq.length) * l * (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2))
              rw [Nat.add_zero] at h0; exact h0) hd
          have hltZ : zLt (zOfNat (scale * (12 / seq.length) * l * (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2)))
                          (zOfNat (scale * (12 / seq.length) * l * (Tnum * (seq.length * (num + bar) * d.D ^ seq.length)))) := by
            dsimp [zLt, zOfNat]; exact hm1
          have hL_eq : zEq (zOfNat (scale * (12 / seq.length) * l * (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2)))
                           (zMul (zOfNat Tden) (zMul (zOfNat scale) (zMul (zOfNat (12 / seq.length)) (zOfNat (l * (jdCycleWalk d (lastBit seq) seq num bar).2.2))))) := by
            refine zEq_trans ?_ (zEq_symm (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat _ _)) (zMul_ofNat _ _))) (zMul_ofNat _ _)))
            have heq : scale * (12 / seq.length) * l * (Tden * (jdCycleWalk d (lastBit seq) seq num bar).2.2) =
                       Tden * (scale * (12 / seq.length * (l * (jdCycleWalk d (lastBit seq) seq num bar).2.2))) := by
              rw [← assoc2 (scale * (12 / seq.length) * l) Tden, Nat.mul_comm (scale * (12 / seq.length) * l) Tden,
                  assoc2 Tden (scale * (12 / seq.length) * l), assoc2 (scale * (12 / seq.length)) l,
                  assoc2 scale (12 / seq.length)]
            rw [heq]; exact zEq_refl _
          have hR_eq : zEq (zOfNat (scale * (12 / seq.length) * l * (Tnum * (seq.length * (num + bar) * d.D ^ seq.length))))
                           (zMul (zOfNat (Tnum * (12 * l))) (zOfNat (scale * ((num + bar) * d.D ^ seq.length)))) := by
            refine zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))
            have heq : scale * (12 / seq.length) * l * (Tnum * (seq.length * (num + bar) * d.D ^ seq.length)) =
                       Tnum * (12 * l) * (scale * ((num + bar) * d.D ^ seq.length)) := by
              let Q := (num + bar) * d.D ^ seq.length
              have h1 : seq.length * (num + bar) * d.D ^ seq.length = seq.length * Q := assoc2 seq.length (num + bar) _
              rw [h1]
              have h2 : scale * (12 / seq.length) * l * (Tnum * (seq.length * Q)) =
                        (Tnum * ((seq.length * (12 / seq.length)) * l)) * (scale * Q) := by
                calc scale * (12 / seq.length) * l * (Tnum * (seq.length * Q))
                    = scale * (12 / seq.length) * l * (seq.length * (Tnum * Q)) := by
                        rw [← assoc2 Tnum seq.length Q, Nat.mul_comm Tnum seq.length, assoc2 seq.length Tnum Q]
                  _ = (scale * (12 / seq.length) * l * seq.length) * (Tnum * Q) := (assoc2 _ seq.length (Tnum * Q)).symm
                  _ = (scale * ((seq.length * (12 / seq.length)) * l)) * (Tnum * Q) := by
                        rw [assoc2 (scale * (12 / seq.length)) l seq.length, Nat.mul_comm l seq.length,
                            ← assoc2 (scale * (12 / seq.length)) seq.length l, assoc2 scale (12 / seq.length) seq.length,
                            Nat.mul_comm (12 / seq.length) seq.length, assoc2 scale (seq.length * (12 / seq.length)) l]
                  _ = ((seq.length * (12 / seq.length)) * l) * (scale * (Tnum * Q)) := by
                        rw [Nat.mul_comm scale ((seq.length * (12 / seq.length)) * l), assoc2 _ scale (Tnum * Q)]
                  _ = ((seq.length * (12 / seq.length)) * l) * (Tnum * (scale * Q)) := by
                        rw [← assoc2 scale Tnum Q, Nat.mul_comm scale Tnum, assoc2 Tnum scale Q]
                  _ = (Tnum * ((seq.length * (12 / seq.length)) * l)) * (scale * Q) := by
                        rw [← assoc2 _ Tnum (scale * Q), Nat.mul_comm _ Tnum]
              rw [hlen_div] at h2; exact h2
            rw [heq]; exact zEq_refl _
          exact zLt_congr (zEq_trans hL_eq (zMul_congr (zEq_refl _) hsc_cost))
            (zEq_trans hR_eq (zMul_congr (zEq_refl _) (zEq_symm hsc_den))) hltZ
        -- Now combine old (scaled by dAd) + new (scaled by Ad)!
        let oldVal := zAdd (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ k12))
                                     (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012))
                                           (zMul (zOfNat (jdZNum d false true))  (toZ s112)))))
                           (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                 (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n))
        let newVal := zAdd (zMul dAd (zAdd (zMul (zOfNat d.D) (toZ (dk * (l : Int))))
                                      (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (ds0 * (l : Int))))
                                            (zMul (zOfNat (jdZNum d false true))  (toZ (ds1 * (l : Int)))))))
                           (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) dA0)
                                 (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  dA1))
        have hcomb_eq :
            zEq (zAdd (zMul dAd oldVal) (zMul Ad newVal))
                (zAdd (zMul (zMul Ad dAd) (zAdd (zMul (zOfNat d.D) (toZ (k12 + dk * (l : Int))))
                                            (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (s012 + ds0 * (l : Int))))
                                                  (zMul (zOfNat (jdZNum d false true))  (toZ (s112 + ds1 * (l : Int)))))))
                      (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zAdd (zMul dAd A0n) (zMul Ad dA0)))
                            (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zAdd (zMul dAd A1n) (zMul Ad dA1))))) := by
          have sw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
            dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
          refine zEq_trans (zAdd_congr (zMul_add dAd _ _) (zMul_add Ad _ _)) (zEq_trans (sw4 _ _ _ _) (zAdd_congr ?_ ?_))
          · have hL1 : zEq (zMul dAd (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ k12)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012)) (zMul (zOfNat (jdZNum d false true)) (toZ s112))))))
                           (zMul (zMul Ad dAd) (zAdd (zMul (zOfNat d.D) (toZ k12)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012)) (zMul (zOfNat (jdZNum d false true)) (toZ s112))))) :=
              zEq_trans (zEq_symm (zMul_assoc dAd Ad _)) (zMul_congr (zMul_comm dAd Ad) (zEq_refl _))
            have hL2 : zEq (zMul Ad (zMul dAd (zAdd (zMul (zOfNat d.D) (toZ (dk * (l : Int)))) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (ds0 * (l : Int)))) (zMul (zOfNat (jdZNum d false true)) (toZ (ds1 * (l : Int))))))))
                           (zMul (zMul Ad dAd) (zAdd (zMul (zOfNat d.D) (toZ (dk * (l : Int)))) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (ds0 * (l : Int)))) (zMul (zOfNat (jdZNum d false true)) (toZ (ds1 * (l : Int))))))) :=
              zEq_symm (zMul_assoc Ad dAd _)
            refine zEq_trans (zAdd_congr hL1 hL2) (zEq_trans (zEq_symm (zMul_add (zMul Ad dAd) _ _)) (zMul_congr (zEq_refl _) ?_))
            refine zEq_trans (sw4 _ _ _ _) (zAdd_congr
              (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm (toZ_add _ _)))) ?_)
            exact zEq_trans (sw4 _ _ _ _) (zAdd_congr
              (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm (toZ_add _ _))))
              (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm (toZ_add _ _)))))
          · have hf (c u v : Z) : zEq (zMul c (zMul u v)) (zMul u (zMul c v)) :=
              zEq_trans (zEq_symm (zMul_assoc c u v)) (zEq_trans (zMul_congr (zMul_comm c u) (zEq_refl v)) (zMul_assoc u c v))
            refine zEq_trans (zAdd_congr (zMul_add dAd _ _) (zMul_add Ad _ _)) (zEq_trans (sw4 _ _ _ _) (zAdd_congr ?_ ?_))
            · exact zEq_trans (zAdd_congr (hf dAd _ _) (hf Ad _ _)) (zEq_symm (zMul_add _ _ _))
            · exact zEq_trans (zAdd_congr (hf dAd _ _) (hf Ad _ _)) (zEq_symm (zMul_add _ _ _))
        have hrhs_comb : zEq (zAdd (zMul dAd (zMul (zOfNat (Tnum * (12 * lSum))) (zMul Ad (zOfNat d.D))))
                                   (zMul Ad (zMul (zOfNat (Tnum * (12 * l))) (zMul dAd (zOfNat d.D)))))
                             (zMul (zOfNat (Tnum * (12 * (lSum + l)))) (zMul (zMul Ad dAd) (zOfNat d.D))) := by
          have e1 (t : Nat) : zEq (zMul dAd (zMul (zOfNat t) (zMul Ad (zOfNat d.D)))) (zMul (zOfNat t) (zMul (zMul Ad dAd) (zOfNat d.D))) :=
            zEq_trans (zEq_symm (zMul_assoc dAd (zOfNat t) _))
              (zEq_trans (zMul_congr (zMul_comm dAd (zOfNat t)) (zEq_refl _))
                (zEq_trans (zMul_assoc (zOfNat t) dAd _)
                  (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc dAd Ad _)) (zMul_congr (zMul_comm dAd Ad) (zEq_refl _))))))
          have e2 (t : Nat) : zEq (zMul Ad (zMul (zOfNat t) (zMul dAd (zOfNat d.D)))) (zMul (zOfNat t) (zMul (zMul Ad dAd) (zOfNat d.D))) :=
            zEq_trans (zEq_symm (zMul_assoc Ad (zOfNat t) _))
              (zEq_trans (zMul_congr (zMul_comm Ad (zOfNat t)) (zEq_refl _))
                (zEq_trans (zMul_assoc (zOfNat t) Ad _) (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc Ad dAd _)))))
          refine zEq_trans (zAdd_congr (e1 _) (e2 _)) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr ?_ (zEq_refl _)))
          change zEq (zOfNat (Tnum * (12 * lSum) + Tnum * (12 * l))) (zOfNat (Tnum * (12 * (lSum + l))))
          rw [← Nat.mul_add Tnum, ← Nat.mul_add 12]; exact zEq_refl _
        have hnew_lt := zMul_lt_mul_pos ha0.1 hcyc_lt
        have hnew_L : zEq (zMul Ad (zMul (zOfNat Tden) newVal)) (zMul (zOfNat Tden) (zMul Ad newVal)) :=
          zEq_trans (zEq_symm (zMul_assoc Ad _ newVal)) (zEq_trans (zMul_congr (zMul_comm Ad _) (zEq_refl newVal)) (zMul_assoc _ Ad newVal))
        cases hkind with
        | inl hzero =>
          obtain ⟨hl0, hA0z, hA1z, hk0, hs0z, hs1z⟩ := hzero
          have hold0 : zEq oldVal (0, 0) := by
            subst hl0 hk0 hs0z hs1z
            have hz (u : Z) : zEq (zMul u (0, 0)) (0, 0) := by dsimp [zEq, zMul]
            have h1 : zEq (zAdd (zMul (zOfNat d.D) (toZ 0)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ 0)) (zMul (zOfNat (jdZNum d false true)) (toZ 0)))) (0, 0) :=
              zEq_trans (zAdd_congr (hz _) (zEq_trans (zAdd_congr (hz _) (hz _)) (zAdd_zero_r _))) (zAdd_zero_r _)
            have h2 : zEq (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n)) (0, 0) :=
              zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hA0z) (hz _)) (zEq_trans (zMul_congr (zEq_refl _) hA1z) (hz _))) (zAdd_zero_r _)
            exact zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl Ad) h1) (hz Ad)) h2) (zAdd_zero_r _)
          have hL0 : zEq (zMul (zOfNat Tden) (zMul Ad newVal)) (zMul (zOfNat Tden) (zAdd (zMul dAd oldVal) (zMul Ad newVal))) :=
            zEq_symm (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl dAd) hold0) (by dsimp [zEq, zMul])) (zEq_refl _)) (zAdd_zero_l _)))
          have hR0 : zEq (zMul Ad (zMul (zOfNat (Tnum * (12 * l))) (zMul dAd (zOfNat d.D))))
                         (zAdd (zMul dAd (zMul (zOfNat (Tnum * (12 * lSum))) (zMul Ad (zOfNat d.D))))
                               (zMul Ad (zMul (zOfNat (Tnum * (12 * l))) (zMul dAd (zOfNat d.D))))) := by
            subst hl0
            have hz0 : zEq (zMul (zOfNat 0) (zMul Ad (zOfNat d.D))) (0, 0) := by
              dsimp [zEq, zMul, zOfNat]; rw [Nat.zero_mul, Nat.zero_mul]
            have hz : zEq (zMul dAd (zMul (zOfNat (Tnum * (12 * 0))) (zMul Ad (zOfNat d.D)))) (0, 0) :=
              zEq_trans (zMul_congr (zEq_refl dAd) hz0) (by dsimp [zEq, zMul])
            exact zEq_symm (zEq_trans (zAdd_congr hz (zEq_refl _)) (zAdd_zero_l _))
          exact zLt_congr (zEq_trans hnew_L (zEq_trans hL0 (zMul_congr (zEq_refl _) hcomb_eq)))
            (zEq_trans hR0 hrhs_comb) hnew_lt
        | inr hold_lt =>
          have h1 := zMul_lt_mul_pos hdAd_pos hold_lt
          have h1L : zEq (zMul dAd (zMul (zOfNat Tden) oldVal)) (zMul (zOfNat Tden) (zMul dAd oldVal)) :=
            zEq_trans (zEq_symm (zMul_assoc dAd _ oldVal)) (zEq_trans (zMul_congr (zMul_comm dAd _) (zEq_refl oldVal)) (zMul_assoc _ dAd oldVal))
          have hsum := zLt_add_lt (zLt_congr h1L (zEq_refl _) h1) (zLt_congr hnew_L (zEq_refl _) hnew_lt)
          exact zLt_congr (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) hcomb_eq)) hrhs_comb hsum

/-! ### Exact Verifier Definitions (`verifyLeaf`, `verifyLeaf01`, `verifyTree`, `rootBox`) -/

def verifyLeaf (b : Box4) (l0 l1 l2 l3 l4 l5 : Nat) (m0 m1 m2 m3 tgt : Int) : Bool :=
  if !(Nat.beq (l0 + l1 + l2 + l3 + l4 + l5) 1024) then false
  else
    let p0 : SAa := ⟨b.c0, b.r0, 0, 0, 0, 0⟩
    let p1 : SAa := ⟨b.c1, 0, b.r1, 0, 0, 0⟩
    let p2 : SAa := ⟨b.c2, 0, 0, b.r2, 0, 0⟩
    let p3 : SAa := ⟨b.c3, 0, 0, 0, b.r3, 0⟩
    let s0 := p2.sub p0; let s1 := p3.sub p1
    let (ok0, a0_0, a1_0) := if Nat.beq l0 0 then (true, SAa.pt 0, SAa.pt 0) else
      let (ok, inv) := ((SAa.pt S).sub p2 |>.add p0).invPos
      (ok, (p0.mul inv).scaleInt ((-48) * (l0 : Int)), SAa.pt 0)
    let (ok1, a0_1, a1_1) := if Nat.beq l1 0 then (true, a0_0, a1_0) else
      let (ok, inv) := ((SAa.pt S).sub p3 |>.add p1).invPos
      (ok, a0_0, a1_0.add ((p1.mul inv).scaleInt (48 * (l1 : Int))))
    let (ok2, a0_2, a1_2) := if Nat.beq l2 0 then (true, a0_1, a1_1) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let (ok, inv) := ((SAa.pt S).sub a2).invPos
      let y0 := b2.mul inv
      (ok, a0_1.add (y0.scaleInt (24 * (l2 : Int))), a1_1.add ((p0.add (s0.mul y0)).scaleInt ((-24) * (l2 : Int))))
    let (ok3, a0_3, a1_3) := if Nat.beq l3 0 then (true, a0_2, a1_2) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, a0_2.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (16 * (l3 : Int))),
           a1_2.add ((b2.add (a2.mul y0)).scaleInt ((-16) * (l3 : Int))))
    let (ok4, a0_4, a1_4) := if Nat.beq l4 0 then (true, a0_3, a1_3) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, a0_3.add (y0.scaleInt (16 * (l4 : Int))),
           a1_3.add (((b2.sub p0).add ((a2.sub s0).mul y0)).scaleInt (16 * (l4 : Int))))
    let (ok5, a0_5, a1_5) := if Nat.beq l5 0 then (true, a0_4, a1_4) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let a4 := a3.mul s1; let b4 := p1.add (s1.mul b3)
      let (ok, inv) := ((SAa.pt S).sub a4).invPos
      let y0 := b4.mul inv
      (ok, a0_4.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (12 * (l5 : Int))),
           a1_4.add (((b3.sub b2).add ((a3.sub a2).mul y0)).scaleInt (12 * (l5 : Int))))
    if !(ok0 && ok1 && ok2 && ok3 && ok4 && ok5) then false
    else
      let kS  := (60 * (l0 : Int) + 12 * (l1 : Int) + 36 * (l2 : Int) + 44 * (l3 : Int) + 28 * (l4 : Int) + 36 * (l5 : Int)) * SCALE_12L
      let s0S := ((-48) * (l0 : Int) + 24 * (l2 : Int) + 16 * (l4 : Int)) * SCALE_12L
      let s1S := (48 * (l1 : Int) + (-24) * (l2 : Int) + (-16) * (l3 : Int)) * SCALE_12L
      check20 b kS s0S s1S (a0_5.divPos (12 * L_SUM)) (a1_5.divPos (12 * L_SUM)) m0 m1 m2 m3 tgt

def verifyLeaf01 (b : Box4) (m00 m01 m02 m03 m10 m11 m12 m13 tgt : Int) : Bool :=
  let p0 : SAa := ⟨b.c0, b.r0, 0, 0, 0, 0⟩
  let p2 : SAa := ⟨b.c2, 0, 0, b.r2, 0, 0⟩
  check20 b (3 * S) (2 * S) ((-2) * S) (SAa.pt 0) (p0.scaleInt (-2)) m00 m01 m02 m03 tgt &&
  check20 b (3 * S) (2 * S) ((-2) * S) (SAa.pt (2 * S)) (p2.scaleInt (-2)) m10 m11 m12 m13 tgt

def verifyTree (b : Box4) (t : CertTree) (tgt : Int) : Bool :=
  match t with
  | .sym =>
    let lo0 := b.c0 - b.r0
    let lo1 := b.c1 - b.r1; let hi1 := b.c1 + b.r1
    let lo2 := b.c2 - b.r2
    let lo3 := b.c3 - b.r3; let hi3 := b.c3 + b.r3
    iLt (hi1 + hi3) (lo0 + lo2) || iLt (2 * S) (lo0 + lo2 + lo1 + lo3)
  | .lf l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 =>
    verifyLeaf b l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 tgt
  | .lf01 m00 m01 m02 m03 m10 m11 m12 m13 =>
    verifyLeaf01 b m00 m01 m02 m03 m10 m11 m12 m13 tgt
  | .sp dim l r =>
    match dim with
    | 0 => let hr := Int.tdiv b.r0 2
           if iLe (2 * hr) b.r0 && iLe b.r0 (2 * hr) then
             verifyTree { b with c0 := b.c0 - hr, r0 := hr } l tgt &&
             verifyTree { b with c0 := b.c0 + hr, r0 := hr } r tgt
           else false
    | 1 => let hr := Int.tdiv b.r1 2
           if iLe (2 * hr) b.r1 && iLe b.r1 (2 * hr) then
             verifyTree { b with c1 := b.c1 - hr, r1 := hr } l tgt &&
             verifyTree { b with c1 := b.c1 + hr, r1 := hr } r tgt
           else false
    | 2 => let hr := Int.tdiv b.r2 2
           if iLe (2 * hr) b.r2 && iLe b.r2 (2 * hr) then
             verifyTree { b with c2 := b.c2 - hr, r2 := hr } l tgt &&
             verifyTree { b with c2 := b.c2 + hr, r2 := hr } r tgt
           else false
    | _ => let hr := Int.tdiv b.r3 2
           if iLe (2 * hr) b.r3 && iLe b.r3 (2 * hr) then
             verifyTree { b with c3 := b.c3 - hr, r3 := hr } l tgt &&
             verifyTree { b with c3 := b.c3 + hr, r3 := hr } r tgt
           else false

def rootBox : Box4 := ⟨614400, 614400, 614400, 614400, 614400, 614400, 614400, 614400⟩

/-! ### Exact Cost Identities for the 6 Canonical Cycles -/

private theorem zEq_of_iLe_both {a b : Int} (h1 : iLe a b = true) (h2 : iLe b a = true) :
    zEq (toZ a) (toZ b) :=
  Nat.le_antisymm (zLe_of_iLe a b h1) (zLe_of_iLe b a h2)

private theorem nat_eq_of_beq : ∀ m n : Nat, Nat.beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (nat_eq_of_beq m n h)

private theorem cost_c0 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let N := zOfNat (num + bar)
    let z00 := zOfNat (jdZNum d false false)
    let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
    zEq (zOfNat (12 * (jdCycleWalk d false [false] num bar).2.2))
        (zAdd (zMul N (zAdd (zMul D (toZ 60)) (zMul z00 (toZ (-48)))))
              (zMul dz0 (zMul (toZ (-48)) (zOfNat num)))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have hs := jdStepCost_Z d hv false false num bar
  refine zEq_trans (zEq_symm (zMul_ofNat 12 _)) (zEq_trans (zMul_congr (zEq_refl (12, 0)) hs) ?_)
  refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (12, 0) _) (zMul_congr (zEq_refl _) ?_)))
    refine zEq_trans (zMul_sub (12, 0) _ _) (zEq_trans (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))) (zAdd_congr ?_ ?_))
    · exact zEq_trans (zEq_symm (zMul_assoc (12, 0) (5, 0) _)) (zEq_trans (zMul_comm _ _) (zEq_refl _))
    · refine zEq_trans (zNeg_congr (zEq_symm (zMul_assoc (12, 0) (4, 0) _))) ?_
      exact zEq_trans (zEq_symm (zMul_neg_l (48, 0) _)) (zEq_trans (zMul_congr (rfl : zEq (zNeg (48, 0)) (toZ (-48))) (zEq_refl _)) (zMul_comm _ _))
  · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat num) _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) ?_)
    refine zEq_trans (zMul_assoc (zOfNat num) (12, 0) _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (12, 0) (0, 4) _))) ?_)
    exact zEq_trans (zEq_symm (zMul_assoc (zOfNat num) (0, 48) _)) (zEq_trans (zMul_comm _ _) (zMul_congr (zEq_refl _) (zMul_comm (zOfNat num) (0, 48))))

private theorem cost_c1 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let N := zOfNat (num + bar)
    let z01 := zOfNat (jdZNum d false true)
    let dz1 := zSub (zOfNat (jdZNum d true true)) (zOfNat (jdZNum d false true))
    zEq (zOfNat (12 * (jdCycleWalk d true [true] num bar).2.2))
        (zAdd (zMul N (zAdd (zMul D (toZ 12)) (zMul z01 (toZ 48))))
              (zMul dz1 (zMul (toZ 48) (zOfNat num)))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have hs := jdStepCost_Z d hv true true num bar
  refine zEq_trans (zEq_symm (zMul_ofNat 12 _)) (zEq_trans (zMul_congr (zEq_refl (12, 0)) hs) ?_)
  refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (12, 0) _) (zMul_congr (zEq_refl _) ?_)))
    refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr (zMul_comm (12, 0) _) ?_)
    exact zEq_trans (zEq_symm (zMul_assoc (12, 0) (4, 0) _)) (zMul_comm (48, 0) _)
  · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat num) _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) ?_)
    refine zEq_trans (zMul_assoc (zOfNat num) (12, 0) _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (12, 0) (4, 0) _))) ?_)
    exact zEq_trans (zEq_symm (zMul_assoc (zOfNat num) (48, 0) _)) (zEq_trans (zMul_comm _ _) (zMul_congr (zEq_refl _) (zMul_comm (zOfNat num) (48, 0))))

private theorem cost_c2 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let N := zOfNat (num + bar)
    let ND := zMul N D
    let z00 := zOfNat (jdZNum d false false)
    let z01 := zOfNat (jdZNum d false true)
    let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
    let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
    let n1 := jdNextNum d false num bar
    zEq (zOfNat (6 * (jdCycleWalk d true [false, true] num bar).2.2))
        (zAdd (zMul ND (zAdd (zMul D (toZ 36)) (zAdd (zMul z00 (toZ 24)) (zMul z01 (toZ (-24))))))
              (zAdd (zMul dz0 (zMul (toZ 24) (zMul D (zOfNat num))))
                    (zMul dz1 (zMul (toZ (-24)) (zOfNat n1))))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  have hs0 := jdStepCost_Z d hv true false num bar
  have hs1 := jdStepCost_Z d hv false true n1 b1
  have hn1_sum : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
  rw [hn1_sum] at hs1
  have hND : zEq (zOfNat (d.D * (num + bar))) (zMul (zOfNat (num + bar)) (zOfNat d.D)) :=
    zEq_trans (zEq_symm (zMul_ofNat d.D (num + bar))) (zMul_comm (zOfNat d.D) (zOfNat (num + bar)))
  have hstep0 : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D))
                    (zAdd (zMul (zMul (zOfNat (num + bar)) (zOfNat d.D)) (zAdd (zOfNat d.D) (zMul (4, 0) (zOfNat (jdZNum d false false)))))
                          (zMul (zMul (zOfNat d.D) (zOfNat num)) (zMul (4, 0) (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false)))))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zEq_trans (zMul_congr hs0 (zEq_refl (zOfNat d.D))) ?_)
    refine zEq_trans (zAdd_mul _ _ (zOfNat d.D)) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ (zOfNat d.D)) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ (zOfNat d.D))) (zEq_symm (zMul_assoc _ (zOfNat d.D) _)))
    · exact zEq_trans (zMul_comm _ (zOfNat d.D)) (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat num) _))
  have hstep1 : zEq (zOfNat (b1 * d.stepCostNum false false true + n1 * d.stepCostNum true false true))
                    (zAdd (zMul (zMul (zOfNat (num + bar)) (zOfNat d.D)) (zSub (zMul (5, 0) (zOfNat d.D)) (zMul (4, 0) (zOfNat (jdZNum d false true)))))
                          (zMul (zOfNat n1) (zMul (0, 4) (zSub (zOfNat (jdZNum d true true)) (zOfNat (jdZNum d false true)))))) :=
    zEq_trans hs1 (zAdd_congr (zMul_congr hND (zEq_refl _)) (zEq_refl _))
  have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
  have hsum : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D +
                           (b1 * d.stepCostNum false false true + n1 * d.stepCostNum true false true)))
                  (zAdd (zMul (zMul (zOfNat (num + bar)) (zOfNat d.D))
                          (zAdd (zMul (6, 0) (zOfNat d.D)) (zAdd (zMul (4, 0) (zOfNat (jdZNum d false false))) (zMul (0, 4) (zOfNat (jdZNum d false true))))))
                        (zAdd (zMul (zMul (zOfNat d.D) (zOfNat num)) (zMul (4, 0) (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false)))))
                              (zMul (zOfNat n1) (zMul (0, 4) (zSub (zOfNat (jdZNum d true true)) (zOfNat (jdZNum d false true))))))) := by
    refine zEq_trans (zAdd_congr hstep0 hstep1) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ (zEq_refl _)))
    refine zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) ?_)
    have hD6 : zEq (zAdd (zOfNat d.D) (zMul (5, 0) (zOfNat d.D))) (zMul (6, 0) (zOfNat d.D)) := by
      dsimp [zEq, zAdd, zMul, zOfNat]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm d.D (5 * d.D), ← Nat.succ_mul 5 d.D]
    have h4neg : zEq (zNeg (zMul (4, 0) (zOfNat (jdZNum d false true)))) (zMul (0, 4) (zOfNat (jdZNum d false true))) := by
      dsimp [zEq, zNeg, zMul, zOfNat]; rw [Nat.zero_add, Nat.zero_add]
    exact zEq_trans (zAdd_congr (zEq_refl _) (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))))
      (zEq_trans (hsw4 _ _ _ _) (zAdd_congr hD6 (zAdd_congr (zEq_refl _) h4neg)))
  refine zEq_trans (zEq_symm (zMul_ofNat 6 _)) (zEq_trans (zMul_congr (zEq_refl (6, 0)) hsum) ?_)
  refine zEq_trans (zMul_add (6, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (6, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (6, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (6, 0) _) (zMul_congr (zEq_refl _) ?_)))
    refine zEq_trans (zMul_add (6, 0) _ _) (zAdd_congr (zEq_trans (zEq_symm (zMul_assoc (6, 0) (6, 0) _)) (zMul_comm (36, 0) _)) ?_)
    exact zEq_trans (zMul_add (6, 0) _ _) (zAdd_congr
      (zEq_trans (zEq_symm (zMul_assoc (6, 0) (4, 0) _)) (zMul_comm (24, 0) _))
      (zEq_trans (zEq_symm (zMul_assoc (6, 0) (0, 4) _)) (zMul_comm (0, 24) _)))
  · refine zEq_trans (zMul_add (6, 0) _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_assoc (6, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (6, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (6, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (6, 0) (4, 0) _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (24, 0) _)) (zEq_trans (zMul_comm _ _) (zMul_congr (zEq_refl _) (zMul_comm _ (24, 0)))))
    · refine zEq_trans (zEq_symm (zMul_assoc (6, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (6, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (6, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (6, 0) (0, 4) _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (0, 24) _)) (zEq_trans (zMul_comm _ _) (zMul_congr (zEq_refl _) (zMul_comm _ (0, 24)))))

private theorem verifyLeaf01_sound (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d)
    (Tnum Tden : Nat) (tgt : Int)
    (htgt : zLe (zOfNat (Tnum * S_nat)) (zMul (zOfNat Tden) (toZ tgt)))
    (m00 m01 m02 m03 m10 m11 m12 m13 : Int)
    (hok : verifyLeaf01 b m00 m01 m02 m03 m10 m11 m12 m13 tgt = true) :
    HasCycleGe d Tnum Tden := by
  dsimp [verifyLeaf01] at hok
  obtain ⟨hc0, hc1⟩ := bool_and_elim hok
  obtain ⟨hp0, _, hp2, _⟩ := enc_p_var b d hv hbv hin
  let ctx := b.toCtx d hv hbv hin
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  -- Endpoint y0 = 0 (num = 0, bar = 1)
  have h0_chk : CycleCostGe d [false, true] 0 1 Tnum Tden := by
    have ha0 : Enc ctx (SAa.pt 0) (0, 0) (zOfNat d.D) :=
      enc_congr (by dsimp [zEq, zMul]) (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]) (enc_scale_rat hDpos (enc_zero ctx))
    have ha1 : Enc ctx (SAa.scaleInt (-2) ⟨b.c0, b.r0, 0, 0, 0, 0⟩) (zMul (toZ (-2)) (zOfNat (d.p1Num false false))) (zOfNat d.D) :=
      enc_scaleInt (-2) hp0
    have hchk := check20_sound b d hv hbv hin (3 * S) (2 * S) ((-2) * S) _ _ _ _ _ ha0 ha1 m00 m01 m02 m03 tgt hc0
    have hcost := cost_c2 d hv 0 1
    have hn1 : jdNextNum d false 0 1 = d.p1Num false false := by dsimp [jdNextNum]; rw [Nat.mul_one]
    rw [hn1] at hcost
    have h2 : zLe (zMul (zOfNat (12 * Tnum * S_nat)) (zMul (zOfNat d.D) (zOfNat d.D)))
                  (zMul (zOfNat (12 * Tden)) (zMul (zOfNat d.D) (zMul (zOfNat d.D) (toZ tgt)))) := by
      have hm := zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _ : zLe (0, 0) (zOfNat 12)) htgt
      have hm2 := zMul_le_mul_nonneg (zMul_nonneg (zLe_of_zLt hDpos) (zLe_of_zLt hDpos)) hm
      refine zLe_congr ?_ ?_ hm2
      · exact zEq_trans (zMul_comm _ _) (zMul_congr (zEq_trans (zMul_ofNat 12 _) (by rw [assoc2 12 Tnum S_nat]; exact zEq_refl _)) (zEq_refl _))
      · exact zEq_trans (zMul_comm _ _) (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (zOfNat 12) (zOfNat Tden) (toZ tgt))) (zEq_refl _))
          (zEq_trans (zMul_congr (zMul_congr (zMul_ofNat 12 Tden) (zEq_refl _)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat (12 * Tden)) (toZ tgt) _)
              (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm (toZ tgt) _) (zMul_assoc (zOfNat d.D) (zOfNat d.D) (toZ tgt)))))))
    have h3 := zLe_trans h2 (zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _ : zLe (0, 0) (zOfNat (12 * Tden))) hchk)
    have hR : zEq (zMul (zOfNat (12 * Tden))
                    (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ (3 * S)))
                                               (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (2 * S)))
                                                     (zMul (zOfNat (jdZNum d false true))  (toZ ((-2) * S))))))
                          (zMul (zOfNat S_nat)
                            (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (0, 0))
                                  (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num false false))))))))
                  (zMul (zOfNat (6 * S_nat)) (zOfNat (Tden * (jdCycleWalk d true [false, true] 0 1).2.2))) := by
      have h12 : zEq (zOfNat (12 * Tden)) (zMul (zOfNat Tden) (12, 0)) :=
        zEq_trans (zEq_symm (zMul_ofNat 12 Tden)) (zMul_comm (12, 0) (zOfNat Tden))
      have hS_fac : zEq (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ (3 * S)))
                                                   (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (2 * S)))
                                                         (zMul (zOfNat (jdZNum d false true))  (toZ ((-2) * S))))))
                              (zMul (zOfNat S_nat)
                                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (0, 0))
                                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num false false)))))))
                        (zMul (zOfNat S_nat)
                          (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ 3)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ 2)) (zMul (zOfNat (jdZNum d false true)) (toZ (-2))))))
                                (zMul (zSub (zOfNat (jdZNum d true true)) (zOfNat (jdZNum d false true))) (zMul (toZ (-2)) (zOfNat (d.p1Num false false)))))) := by
        refine zEq_trans (zAdd_congr ?_ ?_) (zEq_symm (zMul_add (zOfNat S_nat) _ _))
        · have hf (u : Z) (c : Int) : zEq (zMul u (toZ (c * S))) (zMul (zOfNat S_nat) (zMul u (toZ c))) :=
            zEq_trans (zMul_congr (zEq_refl u) (zEq_trans (toZ_mul c S) (zMul_comm (toZ c) (zOfNat S_nat))))
              (zEq_trans (zEq_symm (zMul_assoc u (zOfNat S_nat) (toZ c))) (zEq_trans (zMul_congr (zMul_comm u (zOfNat S_nat)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) u (toZ c))))
          refine zEq_trans (zMul_congr (zEq_refl _) (zAdd_congr (hf _ 3) (zAdd_congr (hf _ 2) (hf _ (-2))))) ?_
          refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat S_nat) _ _))) (zEq_symm (zMul_add (zOfNat S_nat) _ _)))) ?_
          exact zEq_trans (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat S_nat) _)) (zEq_trans (zMul_congr (zMul_comm (zOfNat d.D) (zOfNat S_nat)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) (zOfNat d.D) _))
        · exact zMul_congr (zEq_refl (zOfNat S_nat)) (zEq_trans (zAdd_congr (by dsimp [zEq, zMul]) (zEq_refl _)) (zAdd_zero_l _))
      have h12_in : zEq (zMul (12, 0)
                          (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ 3)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ 2)) (zMul (zOfNat (jdZNum d false true)) (toZ (-2))))))
                                (zMul (zSub (zOfNat (jdZNum d true true)) (zOfNat (jdZNum d false true))) (zMul (toZ (-2)) (zOfNat (d.p1Num false false))))))
                        (zOfNat (6 * (jdCycleWalk d true [false, true] 0 1).2.2)) := by
        refine zEq_trans ?_ (zEq_symm hcost)
        have h1D : zEq (zMul (zOfNat (0 + 1)) (zOfNat d.D)) (zOfNat d.D) := by dsimp [zEq, zMul, zOfNat]; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        have h0r (x : Z) : zEq (zMul x (0, 0)) (0, 0) := by dsimp [zEq, zMul]
        have h0z : zEq (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zMul (toZ 24) (zMul (zOfNat d.D) (zOfNat 0)))) (0, 0) :=
          zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (h0r (zOfNat d.D))) (h0r (toZ 24)))) (h0r _)
        refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr ?_ ?_)
        · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat d.D) _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) (zOfNat d.D)) (zEq_refl _)) (zEq_trans (zMul_assoc (zOfNat d.D) (12, 0) _) (zMul_congr (zEq_symm h1D) ?_)))
          have hm (u : Z) (c : Int) : zEq (zMul (12, 0) (zMul u (toZ c))) (zMul u (zMul (12, 0) (toZ c))) :=
            zEq_trans (zEq_symm (zMul_assoc (12, 0) u (toZ c))) (zEq_trans (zMul_congr (zMul_comm (12, 0) u) (zEq_refl _)) (zMul_assoc u (12, 0) (toZ c)))
          exact zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr (hm _ 3) (zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr (hm _ 2) (hm _ (-2)))))
        · refine zEq_trans ?_ (zEq_symm (zEq_trans (zAdd_congr h0z (zEq_refl _)) (zAdd_zero_l _)))
          refine zEq_trans (zEq_symm (zMul_assoc (12, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (12, 0) _) (zMul_congr (zEq_refl _) ?_)))
          exact zEq_trans (zEq_symm (zMul_assoc (12, 0) (toZ (-2)) (zOfNat (d.p1Num false false)))) (zMul_congr rfl (zEq_refl _))
      refine zEq_trans (zMul_congr h12 hS_fac) ?_
      refine zEq_trans (zMul_assoc (zOfNat Tden) (12, 0) _) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zOfNat Tden))
        (zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat S_nat) _))
          (zEq_trans (zMul_congr (zMul_comm (12, 0) (zOfNat S_nat)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat S_nat) (12, 0) _) (zMul_congr (zEq_refl (zOfNat S_nat)) h12_in))))) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (zOfNat Tden) (zOfNat S_nat) _)) ?_
      refine zEq_trans (zMul_congr (zMul_comm (zOfNat Tden) (zOfNat S_nat)) (zEq_refl _)) ?_
      refine zEq_trans (zMul_assoc (zOfNat S_nat) (zOfNat Tden) _) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zOfNat S_nat)) (zMul_ofNat Tden _)) ?_
      refine zEq_trans (zMul_ofNat S_nat _) (zEq_trans ?_ (zEq_symm (zMul_ofNat (6 * S_nat) _)))
      have heq : S_nat * (Tden * (6 * (jdCycleWalk d true [false, true] 0 1).2.2)) =
                 6 * S_nat * (Tden * (jdCycleWalk d true [false, true] 0 1).2.2) := by
        rw [← assoc2 Tden 6, Nat.mul_comm Tden 6, assoc2 6 Tden, ← assoc2 S_nat 6, Nat.mul_comm S_nat 6]
      rw [heq]; exact zEq_refl _
    have hL : zEq (zMul (zOfNat (12 * Tnum * S_nat)) (zMul (zOfNat d.D) (zOfNat d.D)))
                  (zMul (zOfNat (6 * S_nat)) (zOfNat (Tnum * (2 * (0 + 1) * d.D ^ 2)))) := by
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat d.D d.D)) (zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))))
      have heq : 12 * Tnum * S_nat * (d.D * d.D) = 6 * S_nat * (Tnum * (2 * (0 + 1) * d.D ^ 2)) := by
        have h12_eq : 12 = 6 * 2 := rfl
        have hp2_eq : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [h12_eq, hp2_eq, Nat.zero_add, Nat.mul_one]
        calc 6 * 2 * Tnum * S_nat * (d.D * d.D)
            = 6 * (2 * Tnum) * S_nat * (d.D * d.D) := by rw [assoc2 6 2 Tnum]
          _ = 6 * (Tnum * 2) * S_nat * (d.D * d.D) := by rw [Nat.mul_comm 2 Tnum]
          _ = 6 * ((Tnum * 2) * S_nat) * (d.D * d.D) := by rw [assoc2 6 (Tnum * 2) S_nat]
          _ = 6 * (S_nat * (Tnum * 2)) * (d.D * d.D) := by rw [Nat.mul_comm (Tnum * 2) S_nat]
          _ = 6 * S_nat * (Tnum * 2) * (d.D * d.D) := by rw [← assoc2 6 S_nat (Tnum * 2)]
          _ = 6 * S_nat * (Tnum * 2 * (d.D * d.D)) := assoc2 (6 * S_nat) (Tnum * 2) (d.D * d.D)
          _ = 6 * S_nat * (Tnum * (2 * (d.D * d.D))) := by rw [assoc2 Tnum 2 (d.D * d.D)]
      rw [heq]; exact zEq_refl _
    have hfin := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 6 * S_nat)) (zLe_congr hL hR h3)
    dsimp [CycleCostGe, zLe, zOfNat] at hfin ⊢
    exact hfin
  -- Endpoint y0 = 1 (num = 1, bar = 0)
  have h1_chk : CycleCostGe d [false, true] 1 0 Tnum Tden := by
    have ha0 : Enc ctx (SAa.pt (2 * S)) (zMul (toZ 2) (zOfNat d.D)) (zOfNat d.D) := by
      have h2 := enc_scaleInt 2 (enc_one ctx)
      have h2_eq : SAa.scaleInt 2 (SAa.pt S) = SAa.pt (2 * S) := rfl
      rw [h2_eq] at h2
      have h2' := enc_scale_rat hDpos h2
      refine enc_congr ?_ (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]) h2'
      exact zEq_trans (zMul_comm (zOfNat d.D) _) (zMul_congr (by dsimp [zEq, zMul, toZ]) (zEq_refl _))
    have ha1 : Enc ctx (SAa.scaleInt (-2) ⟨b.c2, 0, 0, b.r2, 0, 0⟩) (zMul (toZ (-2)) (zOfNat (d.p1Num true false))) (zOfNat d.D) :=
      enc_scaleInt (-2) hp2
    have hchk := check20_sound b d hv hbv hin (3 * S) (2 * S) ((-2) * S) _ _ _ _ _ ha0 ha1 m10 m11 m12 m13 tgt hc1
    have hcost := cost_c2 d hv 1 0
    have hn1 : jdNextNum d false 1 0 = d.p1Num true false := by dsimp [jdNextNum]; rw [Nat.zero_add, Nat.mul_one]
    rw [hn1] at hcost
    have h2 : zLe (zMul (zOfNat (12 * Tnum * S_nat)) (zMul (zOfNat d.D) (zOfNat d.D)))
                  (zMul (zOfNat (12 * Tden)) (zMul (zOfNat d.D) (zMul (zOfNat d.D) (toZ tgt)))) := by
      have hm := zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _ : zLe (0, 0) (zOfNat 12)) htgt
      have hm2 := zMul_le_mul_nonneg (zMul_nonneg (zLe_of_zLt hDpos) (zLe_of_zLt hDpos)) hm
      refine zLe_congr ?_ ?_ hm2
      · exact zEq_trans (zMul_comm _ _) (zMul_congr (zEq_trans (zMul_ofNat 12 _) (by rw [assoc2 12 Tnum S_nat]; exact zEq_refl _)) (zEq_refl _))
      · exact zEq_trans (zMul_comm _ _) (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (zOfNat 12) (zOfNat Tden) (toZ tgt))) (zEq_refl _))
          (zEq_trans (zMul_congr (zMul_congr (zMul_ofNat 12 Tden) (zEq_refl _)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat (12 * Tden)) (toZ tgt) _)
              (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm (toZ tgt) _) (zMul_assoc (zOfNat d.D) (zOfNat d.D) (toZ tgt)))))))
    have h3 := zLe_trans h2 (zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _ : zLe (0, 0) (zOfNat (12 * Tden))) hchk)
    have hR : zEq (zMul (zOfNat (12 * Tden))
                    (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ (3 * S)))
                                               (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (2 * S)))
                                                     (zMul (zOfNat (jdZNum d false true))  (toZ ((-2) * S))))))
                          (zMul (zOfNat S_nat)
                            (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zMul (toZ 2) (zOfNat d.D)))
                                  (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num true false))))))))
                  (zMul (zOfNat (6 * S_nat)) (zOfNat (Tden * (jdCycleWalk d true [false, true] 1 0).2.2))) := by
      have h12 : zEq (zOfNat (12 * Tden)) (zMul (zOfNat Tden) (12, 0)) :=
        zEq_trans (zEq_symm (zMul_ofNat 12 Tden)) (zMul_comm (12, 0) (zOfNat Tden))
      have hS_fac : zEq (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ (3 * S)))
                                                   (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (2 * S)))
                                                         (zMul (zOfNat (jdZNum d false true))  (toZ ((-2) * S))))))
                              (zMul (zOfNat S_nat)
                                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zMul (toZ 2) (zOfNat d.D)))
                                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num true false)))))))
                        (zMul (zOfNat S_nat)
                          (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ 3)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ 2)) (zMul (zOfNat (jdZNum d false true)) (toZ (-2))))))
                                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zMul (toZ 2) (zOfNat d.D)))
                                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num true false))))))) := by
        refine zEq_trans (zAdd_congr ?_ (zEq_refl _)) (zEq_symm (zMul_add (zOfNat S_nat) _ _))
        have hf (u : Z) (c : Int) : zEq (zMul u (toZ (c * S))) (zMul (zOfNat S_nat) (zMul u (toZ c))) :=
          zEq_trans (zMul_congr (zEq_refl u) (zEq_trans (toZ_mul c S) (zMul_comm (toZ c) (zOfNat S_nat))))
            (zEq_trans (zEq_symm (zMul_assoc u (zOfNat S_nat) (toZ c))) (zEq_trans (zMul_congr (zMul_comm u (zOfNat S_nat)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) u (toZ c))))
        refine zEq_trans (zMul_congr (zEq_refl _) (zAdd_congr (hf _ 3) (zAdd_congr (hf _ 2) (hf _ (-2))))) ?_
        refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat S_nat) _ _))) (zEq_symm (zMul_add (zOfNat S_nat) _ _)))) ?_
        exact zEq_trans (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat S_nat) _)) (zEq_trans (zMul_congr (zMul_comm (zOfNat d.D) (zOfNat S_nat)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) (zOfNat d.D) _))
      have h12_in : zEq (zMul (12, 0)
                          (zAdd (zMul (zOfNat d.D) (zAdd (zMul (zOfNat d.D) (toZ 3)) (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ 2)) (zMul (zOfNat (jdZNum d false true)) (toZ (-2))))))
                                (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) (zMul (toZ 2) (zOfNat d.D)))
                                      (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  (zMul (toZ (-2)) (zOfNat (d.p1Num true false)))))))
                        (zOfNat (6 * (jdCycleWalk d true [false, true] 1 0).2.2)) := by
        refine zEq_trans ?_ (zEq_symm hcost)
        have h1D : zEq (zMul (zOfNat (1 + 0)) (zOfNat d.D)) (zOfNat d.D) := by dsimp [zEq, zMul, zOfNat]; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        have hD1 : zEq (zMul (zOfNat d.D) (zOfNat 1)) (zOfNat d.D) := by dsimp [zEq, zMul, zOfNat]; rw [Nat.mul_one]
        refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr ?_ ?_)
        · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat d.D) _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) (zOfNat d.D)) (zEq_refl _)) (zEq_trans (zMul_assoc (zOfNat d.D) (12, 0) _) (zMul_congr (zEq_symm h1D) ?_)))
          have hm (u : Z) (c : Int) : zEq (zMul (12, 0) (zMul u (toZ c))) (zMul u (zMul (12, 0) (toZ c))) :=
            zEq_trans (zEq_symm (zMul_assoc (12, 0) u (toZ c))) (zEq_trans (zMul_congr (zMul_comm (12, 0) u) (zEq_refl _)) (zMul_assoc u (12, 0) (toZ c)))
          exact zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr (hm _ 3) (zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr (hm _ 2) (hm _ (-2)))))
        · refine zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr ?_ ?_)
          · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (12, 0) _) (zMul_congr (zEq_refl _) ?_)))
            exact zEq_trans (zEq_symm (zMul_assoc (12, 0) (toZ 2) (zOfNat d.D))) (zMul_congr rfl (zEq_symm hD1))
          · refine zEq_trans (zEq_symm (zMul_assoc (12, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (12, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (12, 0) _) (zMul_congr (zEq_refl _) ?_)))
            exact zEq_trans (zEq_symm (zMul_assoc (12, 0) (toZ (-2)) (zOfNat (d.p1Num true false)))) (zMul_congr rfl (zEq_refl _))
      refine zEq_trans (zMul_congr h12 hS_fac) ?_
      refine zEq_trans (zMul_assoc (zOfNat Tden) (12, 0) _) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zOfNat Tden))
        (zEq_trans (zEq_symm (zMul_assoc (12, 0) (zOfNat S_nat) _))
          (zEq_trans (zMul_congr (zMul_comm (12, 0) (zOfNat S_nat)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat S_nat) (12, 0) _) (zMul_congr (zEq_refl (zOfNat S_nat)) h12_in))))) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (zOfNat Tden) (zOfNat S_nat) _)) ?_
      refine zEq_trans (zMul_congr (zMul_comm (zOfNat Tden) (zOfNat S_nat)) (zEq_refl _)) ?_
      refine zEq_trans (zMul_assoc (zOfNat S_nat) (zOfNat Tden) _) ?_
      refine zEq_trans (zMul_congr (zEq_refl (zOfNat S_nat)) (zMul_ofNat Tden _)) ?_
      refine zEq_trans (zMul_ofNat S_nat _) (zEq_trans ?_ (zEq_symm (zMul_ofNat (6 * S_nat) _)))
      have heq : S_nat * (Tden * (6 * (jdCycleWalk d true [false, true] 1 0).2.2)) =
                 6 * S_nat * (Tden * (jdCycleWalk d true [false, true] 1 0).2.2) := by
        rw [← assoc2 Tden 6, Nat.mul_comm Tden 6, assoc2 6 Tden, ← assoc2 S_nat 6, Nat.mul_comm S_nat 6]
      rw [heq]; exact zEq_refl _
    have hL : zEq (zMul (zOfNat (12 * Tnum * S_nat)) (zMul (zOfNat d.D) (zOfNat d.D)))
                  (zMul (zOfNat (6 * S_nat)) (zOfNat (Tnum * (2 * (1 + 0) * d.D ^ 2)))) := by
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat d.D d.D)) (zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))))
      have heq : 12 * Tnum * S_nat * (d.D * d.D) = 6 * S_nat * (Tnum * (2 * (1 + 0) * d.D ^ 2)) := by
        have h12_eq : 12 = 6 * 2 := rfl
        have hp2_eq : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [h12_eq, hp2_eq, Nat.add_zero, Nat.mul_one]
        calc 6 * 2 * Tnum * S_nat * (d.D * d.D)
            = 6 * (2 * Tnum) * S_nat * (d.D * d.D) := by rw [assoc2 6 2 Tnum]
          _ = 6 * (Tnum * 2) * S_nat * (d.D * d.D) := by rw [Nat.mul_comm 2 Tnum]
          _ = 6 * ((Tnum * 2) * S_nat) * (d.D * d.D) := by rw [assoc2 6 (Tnum * 2) S_nat]
          _ = 6 * (S_nat * (Tnum * 2)) * (d.D * d.D) := by rw [Nat.mul_comm (Tnum * 2) S_nat]
          _ = 6 * S_nat * (Tnum * 2) * (d.D * d.D) := by rw [← assoc2 6 S_nat (Tnum * 2)]
          _ = 6 * S_nat * (Tnum * 2 * (d.D * d.D)) := assoc2 (6 * S_nat) (Tnum * 2) (d.D * d.D)
          _ = 6 * S_nat * (Tnum * (2 * (d.D * d.D))) := by rw [assoc2 Tnum 2 (d.D * d.D)]
      rw [heq]; exact zEq_refl _
    have hfin := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 6 * S_nat)) (zLe_congr hL hR h3)
    dsimp [CycleCostGe, zLe, zOfNat] at hfin ⊢
    exact hfin
  obtain ⟨num, bar, hinv, hge⟩ := cycleCostGe_of_endpoints d hv [false, true] Tnum Tden h0_chk h1_chk
  exact ⟨[false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), num, bar, hinv, hge⟩

/-! ### Rational Fraction Normalization Helpers for `Enc` -/

private theorem enc_cancel {ctx : NoiseCtx} {a : SAa} {k num den : Z}
    (hk : zLt (0, 0) k) (hden : zLt (0, 0) den)
    (h : Enc ctx a (zMul k num) (zMul k den)) : Enc ctx a num den := by
  refine ⟨hden, h.2.1, ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2.2
  let sm := zOfNat (S_nat * ctx.M)
  have hdiff : zEq (zSub (zMul sm (zMul k num)) (zMul (zMul k den) (a.evalLin ctx)))
                   (zMul k (zSub (zMul sm num) (zMul den (a.evalLin ctx)))) := by
    have h1 : zEq (zMul sm (zMul k num)) (zMul k (zMul sm num)) :=
      zEq_trans (zEq_symm (zMul_assoc sm k num))
        (zEq_trans (zMul_congr (zMul_comm sm k) (zEq_refl num)) (zMul_assoc k sm num))
    have h2 := zMul_assoc k den (a.evalLin ctx)
    exact zEq_trans (zSub_congr h1 h2) (zEq_symm (zMul_sub k _ _))
  have hrhs : zEq (zMul (zMul k den) (zMul (zOfNat ctx.M) (toZ a.err)))
                  (zMul k (zMul den (zMul (zOfNat ctx.M) (toZ a.err)))) :=
    zMul_assoc k den _
  have hneg : zEq (zNeg (zMul (zMul k den) (zMul (zOfNat ctx.M) (toZ a.err))))
                  (zMul k (zNeg (zMul den (zMul (zOfNat ctx.M) (toZ a.err))))) :=
    zEq_trans (zNeg_congr hrhs) (zEq_symm (zMul_neg_r k _))
  exact ⟨zLe_of_mul_pos hk (zLe_congr hneg hdiff hlo),
         zLe_of_mul_pos hk (zLe_congr hdiff hrhs hhi)⟩

private theorem enc_of_eq_frac {ctx : NoiseCtx} {a : SAa} {n1 d1 n2 d2 : Z}
    (hd2 : zLt (0, 0) d2)
    (heq : zEq (zMul n1 d2) (zMul n2 d1))
    (h : Enc ctx a n1 d1) : Enc ctx a n2 d2 := by
  have hs := enc_scale_rat hd2 h
  have hs' := enc_congr
    (zEq_trans (zMul_comm d2 n1) (zEq_trans heq (zMul_comm n2 d1)))
    (zMul_comm d2 d1) hs
  exact enc_cancel h.1 hd2 hs'

private theorem enc_add_same {ctx : NoiseCtx} {a b : SAa} {na nb d : Z}
    (ha : Enc ctx a na d) (hb : Enc ctx b nb d) : Enc ctx (a.add b) (zAdd na nb) d :=
  enc_cancel ha.1 ha.1 (enc_congr (zEq_symm (zMul_add d na nb)) (zEq_refl _) (enc_add_rat ha hb))

private theorem enc_sub_same {ctx : NoiseCtx} {a b : SAa} {na nb d : Z}
    (ha : Enc ctx a na d) (hb : Enc ctx b nb d) : Enc ctx (a.sub b) (zSub na nb) d :=
  enc_cancel ha.1 ha.1 (enc_congr (zEq_symm (zMul_sub d na nb)) (zEq_refl _) (enc_sub_rat ha hb))

/-! ### Exact Cost Identities for Cycles c3, c4, c5 -/

private theorem zPow_ofNat (d k : Nat) : zEq (zOfNat (d ^ k)) (zOfNat (d ^ k)) := zEq_refl _

private theorem cost_c3 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let D2 := zOfNat (d.D ^ 2)
    let N := zOfNat (num + bar)
    let ND2 := zMul N D2
    let z01 := zOfNat (jdZNum d false true)
    let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
    let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
    let n1 := jdNextNum d false num bar
    let b1 := jdNextBar d false num bar
    let n2 := jdNextNum d false n1 b1
    zEq (zOfNat (4 * (jdCycleWalk d true [false, false, true] num bar).2.2))
        (zAdd (zMul ND2 (zAdd (zMul D (toZ 44)) (zMul z01 (toZ (-16)))))
              (zAdd (zMul dz0 (zMul (toZ 16) (zSub (zMul D2 (zOfNat num)) (zMul D (zOfNat n1)))))
                    (zMul dz1 (zMul (toZ (-16)) (zOfNat n2))))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have hp1 : d.D ^ 1 = d.D := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp2 : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hp1]
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d false n1 b1
  let b2 := jdNextBar d false n1 b1
  have hs0 := jdStepCost_Z d hv true false num bar
  have hs1 := jdStepCost_Z d hv false false n1 b1
  have hs2 := jdStepCost_Z d hv false true n2 b2
  have hn1_sum : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
  have hn2_sum : n2 + b2 = d.D * (n1 + b1) := jd_next_sum d hv false n1 b1
  rw [hn1_sum] at hs1 hn2_sum
  rw [hn2_sum] at hs2
  have hND2_1 : zEq (zMul (zOfNat (d.D * (num + bar))) (zOfNat d.D)) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
    refine zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _)))
    rw [hp2, Nat.mul_comm d.D (num + bar), assoc2 (num + bar) d.D d.D]; exact zEq_refl _
  have hND2_2 : zEq (zOfNat (d.D * (d.D * (num + bar)))) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
    refine zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))
    rw [hp2, ← assoc2 d.D d.D (num + bar), Nat.mul_comm (d.D * d.D) (num + bar)]; exact zEq_refl _
  let ND2 := zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))
  let D := zOfNat d.D
  let D2 := zOfNat (d.D ^ 2)
  let z00 := zOfNat (jdZNum d false false)
  let z01 := zOfNat (jdZNum d false true)
  let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
  let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
  have hstep0 : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2))
                    (zAdd (zMul ND2 (zAdd D (zMul (4, 0) z00)))
                          (zMul (zMul D2 (zOfNat num)) (zMul (4, 0) dz0))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ (d.D ^ 2))) (zEq_trans (zMul_congr hs0 (zEq_refl D2)) ?_)
    refine zEq_trans (zAdd_mul _ _ D2) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D2) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D2)) (zEq_symm (zMul_assoc _ D2 _)))
    · exact zEq_trans (zMul_comm _ D2) (zEq_symm (zMul_assoc D2 (zOfNat num) _))
  have hstep1 : zEq (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D))
                    (zAdd (zMul ND2 (zSub (zMul (5, 0) D) (zMul (4, 0) z00)))
                          (zMul (zMul D (zOfNat n1)) (zMul (0, 4) dz0))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zEq_trans (zMul_congr hs1 (zEq_refl D)) ?_)
    refine zEq_trans (zAdd_mul _ _ D) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D))
        (zEq_trans (zEq_symm (zMul_assoc _ D _)) (zMul_congr hND2_1 (zEq_refl _))))
    · exact zEq_trans (zMul_comm _ D) (zEq_symm (zMul_assoc D (zOfNat n1) _))
  have hstep2 : zEq (zOfNat (b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true))
                    (zAdd (zMul ND2 (zSub (zMul (5, 0) D) (zMul (4, 0) z01)))
                          (zMul (zOfNat n2) (zMul (0, 4) dz1))) :=
    zEq_trans hs2 (zAdd_congr (zMul_congr hND2_2 (zEq_refl _)) (zEq_refl _))
  have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
  -- Combine step0 + step1 first (cancels 4*z00 and merges dz0)!
  have h01 : zEq (zAdd (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2))
                       (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D)))
                 (zAdd (zMul ND2 (zMul (6, 0) D))
                       (zMul (zSub (zMul D2 (zOfNat num)) (zMul D (zOfNat n1))) (zMul (4, 0) dz0))) := by
    refine zEq_trans (zAdd_congr hstep0 hstep1) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
    · refine zEq_trans (zEq_symm (zMul_add ND2 _ _)) (zMul_congr (zEq_refl ND2) ?_)
      have hD6 : zEq (zAdd D (zMul (5, 0) D)) (zMul (6, 0) D) := by
        dsimp [zEq, zAdd, zMul, zOfNat, D]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm d.D (5 * d.D), ← Nat.succ_mul 5 d.D]
      have hcancel : zEq (zAdd (zMul (4, 0) z00) (zNeg (zMul (4, 0) z00))) (0, 0) := by
        dsimp [zEq, zAdd, zNeg]; rw [Nat.zero_add, Nat.add_comm]
      exact zEq_trans (zAdd_congr (zEq_refl _) (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))))
        (zEq_trans (hsw4 _ _ _ _) (zEq_trans (zAdd_congr hD6 hcancel) (zAdd_zero_r _)))
    · have hneg4 : zEq (zMul (zMul D (zOfNat n1)) (zMul (0, 4) dz0))
                       (zMul (zNeg (zMul D (zOfNat n1))) (zMul (4, 0) dz0)) := by
        have h04 : zEq (0, 4) (zNeg (4, 0)) := rfl
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr h04 (zEq_refl dz0)) (zMul_neg_l (4, 0) dz0)))
          (zEq_trans (zMul_neg_r _ _) (zEq_symm (zMul_neg_l _ _)))
      exact zEq_trans (zAdd_congr (zEq_refl _) hneg4) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_refl _)))
  -- Now add step2!
  have hsum : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2 +
                           ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D +
                            (b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true))))
                  (zAdd (zMul ND2 (zAdd (zMul (11, 0) D) (zMul (0, 4) z01)))
                        (zAdd (zMul (zSub (zMul D2 (zOfNat num)) (zMul D (zOfNat n1))) (zMul (4, 0) dz0))
                              (zMul (zOfNat n2) (zMul (0, 4) dz1)))) := by
    have hassoc : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2 +
                               ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D +
                                (b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true))))
                      (zAdd (zAdd (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2))
                                  (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D)))
                            (zOfNat (b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true))) := by
      dsimp [zEq, zAdd, zOfNat]; rw [Nat.add_assoc]
    refine zEq_trans hassoc (zEq_trans (zAdd_congr h01 hstep2) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ (zEq_refl _))))
    refine zEq_trans (zEq_symm (zMul_add ND2 _ _)) (zMul_congr (zEq_refl ND2) ?_)
    have hD11 : zEq (zAdd (zMul (6, 0) D) (zMul (5, 0) D)) (zMul (11, 0) D) := by
      exact zEq_trans (zEq_symm (zAdd_mul (6, 0) (5, 0) D)) (zMul_congr rfl (zEq_refl D))
    have h4n : zEq (zNeg (zMul (4, 0) z01)) (zMul (0, 4) z01) := by
      dsimp [zEq, zNeg, zMul, zOfNat, z01]; rw [Nat.zero_add, Nat.zero_add]
    exact zEq_trans (zAdd_congr (zEq_refl _) (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))))
      (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr hD11 h4n))
  -- Multiply by 4!
  refine zEq_trans (zEq_symm (zMul_ofNat 4 _)) (zEq_trans (zMul_congr (zEq_refl (4, 0)) hsum) ?_)
  refine zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) ND2 _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) ND2) (zEq_refl _)) (zEq_trans (zMul_assoc ND2 (4, 0) _) (zMul_congr (zEq_refl ND2) ?_)))
    exact zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr
      (zEq_trans (zEq_symm (zMul_assoc (4, 0) (11, 0) D)) (zMul_comm (44, 0) D))
      (zEq_trans (zEq_symm (zMul_assoc (4, 0) (0, 4) z01)) (zMul_comm (0, 16) z01)))
  · refine zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (4, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (4, 0) (4, 0) dz0)))
        (zEq_trans (zEq_symm (zMul_assoc _ (16, 0) dz0)) (zEq_trans (zMul_comm _ dz0) (zMul_congr (zEq_refl dz0) (zMul_comm _ (16, 0)))))
    · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (4, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (4, 0) (0, 4) dz1)))
        (zEq_trans (zEq_symm (zMul_assoc _ (0, 16) dz1)) (zEq_trans (zMul_comm _ dz1) (zMul_congr (zEq_refl dz1) (zMul_comm _ (0, 16)))))

private theorem cost_c4 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let D2 := zOfNat (d.D ^ 2)
    let N := zOfNat (num + bar)
    let ND2 := zMul N D2
    let z00 := zOfNat (jdZNum d false false)
    let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
    let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
    let n1 := jdNextNum d false num bar
    let b1 := jdNextBar d false num bar
    let n2 := jdNextNum d true n1 b1
    zEq (zOfNat (4 * (jdCycleWalk d true [false, true, true] num bar).2.2))
        (zAdd (zMul ND2 (zAdd (zMul D (toZ 28)) (zMul z00 (toZ 16))))
              (zAdd (zMul dz0 (zMul (toZ 16) (zMul D2 (zOfNat num))))
                    (zMul dz1 (zMul (toZ 16) (zSub (zOfNat n2) (zMul D (zOfNat n1))))))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have hp1 : d.D ^ 1 = d.D := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp2 : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hp1]
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d true n1 b1
  let b2 := jdNextBar d true n1 b1
  have hs0 := jdStepCost_Z d hv true false num bar
  have hs1 := jdStepCost_Z d hv false true n1 b1
  have hs2 := jdStepCost_Z d hv true true n2 b2
  have hn1_sum : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
  have hn2_sum : n2 + b2 = d.D * (n1 + b1) := jd_next_sum d hv true n1 b1
  rw [hn1_sum] at hs1 hn2_sum
  rw [hn2_sum] at hs2
  have hND2_1 : zEq (zMul (zOfNat (d.D * (num + bar))) (zOfNat d.D)) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
    refine zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _)))
    rw [hp2, Nat.mul_comm d.D (num + bar), assoc2 (num + bar) d.D d.D]; exact zEq_refl _
  have hND2_2 : zEq (zOfNat (d.D * (d.D * (num + bar)))) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
    refine zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))
    rw [hp2, ← assoc2 d.D d.D (num + bar), Nat.mul_comm (d.D * d.D) (num + bar)]; exact zEq_refl _
  let ND2 := zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))
  let D := zOfNat d.D
  let D2 := zOfNat (d.D ^ 2)
  let z00 := zOfNat (jdZNum d false false)
  let z01 := zOfNat (jdZNum d false true)
  let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
  let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
  have hstep0 : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2))
                    (zAdd (zMul ND2 (zAdd D (zMul (4, 0) z00)))
                          (zMul (zMul D2 (zOfNat num)) (zMul (4, 0) dz0))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ (d.D ^ 2))) (zEq_trans (zMul_congr hs0 (zEq_refl D2)) ?_)
    refine zEq_trans (zAdd_mul _ _ D2) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D2) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D2)) (zEq_symm (zMul_assoc _ D2 _)))
    · exact zEq_trans (zMul_comm _ D2) (zEq_symm (zMul_assoc D2 (zOfNat num) _))
  have hstep1 : zEq (zOfNat ((b1 * d.stepCostNum false false true + n1 * d.stepCostNum true false true) * d.D))
                    (zAdd (zMul ND2 (zSub (zMul (5, 0) D) (zMul (4, 0) z01)))
                          (zMul (zMul D (zOfNat n1)) (zMul (0, 4) dz1))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zEq_trans (zMul_congr hs1 (zEq_refl D)) ?_)
    refine zEq_trans (zAdd_mul _ _ D) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D))
        (zEq_trans (zEq_symm (zMul_assoc _ D _)) (zMul_congr hND2_1 (zEq_refl _))))
    · exact zEq_trans (zMul_comm _ D) (zEq_symm (zMul_assoc D (zOfNat n1) _))
  have hstep2 : zEq (zOfNat (b2 * d.stepCostNum false true true + n2 * d.stepCostNum true true true))
                    (zAdd (zMul ND2 (zAdd D (zMul (4, 0) z01)))
                          (zMul (zOfNat n2) (zMul (4, 0) dz1))) :=
    zEq_trans hs2 (zAdd_congr (zMul_congr hND2_2 (zEq_refl _)) (zEq_refl _))
  have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
  -- Combine step1 + step2 first (cancels 4*z01 and merges dz1)!
  have h12 : zEq (zOfNat ((b1 * d.stepCostNum false false true + n1 * d.stepCostNum true false true) * d.D +
                          (b2 * d.stepCostNum false true true + n2 * d.stepCostNum true true true)))
                 (zAdd (zMul ND2 (zMul (6, 0) D))
                       (zMul (zSub (zOfNat n2) (zMul D (zOfNat n1))) (zMul (4, 0) dz1))) := by
    refine zEq_trans (zAdd_congr hstep1 hstep2) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
    · refine zEq_trans (zEq_symm (zMul_add ND2 _ _)) (zMul_congr (zEq_refl ND2) ?_)
      have hD6 : zEq (zAdd (zMul (5, 0) D) D) (zMul (6, 0) D) := by
        dsimp [zEq, zAdd, zMul, zOfNat, D]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, ← Nat.succ_mul 5 d.D]
      have hcancel : zEq (zAdd (zNeg (zMul (4, 0) z01)) (zMul (4, 0) z01)) (0, 0) := by
        dsimp [zEq, zAdd, zNeg]; rw [Nat.zero_add, Nat.add_comm]
      exact zEq_trans (zAdd_congr (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))) (zEq_refl _))
        (zEq_trans (hsw4 _ _ _ _) (zEq_trans (zAdd_congr hD6 hcancel) (zAdd_zero_r _)))
    · have hneg4 : zEq (zMul (zMul D (zOfNat n1)) (zMul (0, 4) dz1))
                       (zMul (zNeg (zMul D (zOfNat n1))) (zMul (4, 0) dz1)) := by
        have h04 : zEq (0, 4) (zNeg (4, 0)) := rfl
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr h04 (zEq_refl dz1)) (zMul_neg_l (4, 0) dz1)))
          (zEq_trans (zMul_neg_r _ _) (zEq_symm (zMul_neg_l _ _)))
      exact zEq_trans (zAdd_congr hneg4 (zEq_refl _)) (zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_refl _))))
  -- Combine step0 + h12!
  have hsum : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 2 +
                           ((b1 * d.stepCostNum false false true + n1 * d.stepCostNum true false true) * d.D +
                            (b2 * d.stepCostNum false true true + n2 * d.stepCostNum true true true))))
                  (zAdd (zMul ND2 (zAdd (zMul (7, 0) D) (zMul (4, 0) z00)))
                        (zAdd (zMul (zMul D2 (zOfNat num)) (zMul (4, 0) dz0))
                              (zMul (zSub (zOfNat n2) (zMul D (zOfNat n1))) (zMul (4, 0) dz1)))) := by
    refine zEq_trans (zAdd_congr hstep0 h12) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ (zEq_refl _)))
    refine zEq_trans (zEq_symm (zMul_add ND2 _ _)) (zMul_congr (zEq_refl ND2) ?_)
    have hD7 : zEq (zAdd D (zMul (6, 0) D)) (zMul (7, 0) D) := by
      dsimp [zEq, zAdd, zMul, zOfNat, D]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm d.D (6 * d.D), ← Nat.succ_mul 6 d.D]
    exact zEq_trans (zAdd_assoc D (zMul (4, 0) z00) (zMul (6, 0) D))
      (zEq_trans (zAdd_congr (zEq_refl D) (zAdd_comm _ _))
        (zEq_trans (zEq_symm (zAdd_assoc D (zMul (6, 0) D) (zMul (4, 0) z00))) (zAdd_congr hD7 (zEq_refl _))))
  refine zEq_trans (zEq_symm (zMul_ofNat 4 _)) (zEq_trans (zMul_congr (zEq_refl (4, 0)) hsum) ?_)
  refine zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) ND2 _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) ND2) (zEq_refl _)) (zEq_trans (zMul_assoc ND2 (4, 0) _) (zMul_congr (zEq_refl ND2) ?_)))
    exact zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr
      (zEq_trans (zEq_symm (zMul_assoc (4, 0) (7, 0) D)) (zMul_comm (28, 0) D))
      (zEq_trans (zEq_symm (zMul_assoc (4, 0) (4, 0) z00)) (zMul_comm (16, 0) z00)))
  · refine zEq_trans (zMul_add (4, 0) _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (4, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (4, 0) (4, 0) dz0)))
        (zEq_trans (zEq_symm (zMul_assoc _ (16, 0) dz0)) (zEq_trans (zMul_comm _ dz0) (zMul_congr (zEq_refl dz0) (zMul_comm _ (16, 0)))))
    · refine zEq_trans (zEq_symm (zMul_assoc (4, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (4, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (4, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (4, 0) (4, 0) dz1)))
        (zEq_trans (zEq_symm (zMul_assoc _ (16, 0) dz1)) (zEq_trans (zMul_comm _ dz1) (zMul_congr (zEq_refl dz1) (zMul_comm _ (16, 0)))))

private theorem cost_c5 (d : JointDist) (hv : jdValid d) (num bar : Nat) :
    let D := zOfNat d.D
    let D2 := zOfNat (d.D ^ 2)
    let D3 := zOfNat (d.D ^ 3)
    let N := zOfNat (num + bar)
    let ND3 := zMul N D3
    let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
    let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
    let n1 := jdNextNum d false num bar
    let b1 := jdNextBar d false num bar
    let n2 := jdNextNum d false n1 b1
    let b2 := jdNextBar d false n1 b1
    let n3 := jdNextNum d true n2 b2
    zEq (zOfNat (3 * (jdCycleWalk d true [false, false, true, true] num bar).2.2))
        (zAdd (zMul ND3 (zMul D (toZ 36)))
              (zAdd (zMul dz0 (zMul (toZ 12) (zSub (zMul D3 (zOfNat num)) (zMul D2 (zOfNat n1)))))
                    (zMul dz1 (zMul (toZ 12) (zSub (zOfNat n3) (zMul D (zOfNat n2))))))) := by
  dsimp only [jdCycleWalk, List.length]
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have hp1 : d.D ^ 1 = d.D := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp2 : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp3 : d.D ^ 3 = d.D * (d.D * d.D) := by rw [Nat.pow_succ, hp2, Nat.mul_comm]
  rw [hp1]
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d false n1 b1
  let b2 := jdNextBar d false n1 b1
  let n3 := jdNextNum d true n2 b2
  let b3 := jdNextBar d true n2 b2
  have hs0 := jdStepCost_Z d hv true false num bar
  have hs1 := jdStepCost_Z d hv false false n1 b1
  have hs2 := jdStepCost_Z d hv false true n2 b2
  have hs3 := jdStepCost_Z d hv true true n3 b3
  have hn1_sum : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
  have hn2_sum : n2 + b2 = d.D * (n1 + b1) := jd_next_sum d hv false n1 b1
  have hn3_sum : n3 + b3 = d.D * (n2 + b2) := jd_next_sum d hv true n2 b2
  rw [hn1_sum] at hs1 hn2_sum
  rw [hn2_sum] at hs2 hn3_sum
  rw [hn3_sum] at hs3
  have hND3_1 : zEq (zMul (zOfNat (d.D * (num + bar))) (zOfNat (d.D ^ 2))) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := by
    refine zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _)))
    rw [hp3, hp2, Nat.mul_comm d.D (num + bar), assoc2 (num + bar) d.D (d.D * d.D)]; exact zEq_refl _
  have hND3_2 : zEq (zMul (zOfNat (d.D * (d.D * (num + bar)))) (zOfNat d.D)) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := by
    refine zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _)))
    rw [hp3, ← assoc2 d.D d.D (num + bar),
        Nat.mul_comm (d.D * d.D) (num + bar), assoc2 (num + bar) (d.D * d.D) d.D, Nat.mul_comm (d.D * d.D) d.D]; exact zEq_refl _
  have hND3_3 : zEq (zOfNat (d.D * (d.D * (d.D * (num + bar))))) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := by
    refine zEq_trans ?_ (zEq_symm (zMul_ofNat _ _))
    rw [hp3, ← assoc2 d.D d.D (num + bar), ← assoc2 d.D (d.D * d.D) (num + bar), Nat.mul_comm (d.D * (d.D * d.D)) (num + bar)]; exact zEq_refl _
  let ND3 := zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))
  let D := zOfNat d.D
  let D2 := zOfNat (d.D ^ 2)
  let D3 := zOfNat (d.D ^ 3)
  let z00 := zOfNat (jdZNum d false false)
  let z01 := zOfNat (jdZNum d false true)
  let dz0 := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
  let dz1 := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
  have hstep0 : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 3))
                    (zAdd (zMul ND3 (zAdd D (zMul (4, 0) z00)))
                          (zMul (zMul D3 (zOfNat num)) (zMul (4, 0) dz0))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ (d.D ^ 3))) (zEq_trans (zMul_congr hs0 (zEq_refl D3)) ?_)
    refine zEq_trans (zAdd_mul _ _ D3) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D3) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D3)) (zEq_symm (zMul_assoc _ D3 _)))
    · exact zEq_trans (zMul_comm _ D3) (zEq_symm (zMul_assoc D3 (zOfNat num) _))
  have hstep1 : zEq (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D ^ 2))
                    (zAdd (zMul ND3 (zSub (zMul (5, 0) D) (zMul (4, 0) z00)))
                          (zMul (zMul D2 (zOfNat n1)) (zMul (0, 4) dz0))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ (d.D ^ 2))) (zEq_trans (zMul_congr hs1 (zEq_refl D2)) ?_)
    refine zEq_trans (zAdd_mul _ _ D2) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D2) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D2))
        (zEq_trans (zEq_symm (zMul_assoc _ D2 _)) (zMul_congr hND3_1 (zEq_refl _))))
    · exact zEq_trans (zMul_comm _ D2) (zEq_symm (zMul_assoc D2 (zOfNat n1) _))
  have hstep2 : zEq (zOfNat ((b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true) * d.D))
                    (zAdd (zMul ND3 (zSub (zMul (5, 0) D) (zMul (4, 0) z01)))
                          (zMul (zMul D (zOfNat n2)) (zMul (0, 4) dz1))) := by
    refine zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zEq_trans (zMul_congr hs2 (zEq_refl D)) ?_)
    refine zEq_trans (zAdd_mul _ _ D) (zAdd_congr ?_ ?_)
    · exact zEq_trans (zMul_assoc _ _ D) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ D))
        (zEq_trans (zEq_symm (zMul_assoc _ D _)) (zMul_congr hND3_2 (zEq_refl _))))
    · exact zEq_trans (zMul_comm _ D) (zEq_symm (zMul_assoc D (zOfNat n2) _))
  have hstep3 : zEq (zOfNat (b3 * d.stepCostNum false true true + n3 * d.stepCostNum true true true))
                    (zAdd (zMul ND3 (zAdd D (zMul (4, 0) z01)))
                          (zMul (zOfNat n3) (zMul (4, 0) dz1))) :=
    zEq_trans hs3 (zAdd_congr (zMul_congr hND3_3 (zEq_refl _)) (zEq_refl _))
  have hsw4 (u1 u2 v1 v2 : Z) : zEq (zAdd (zAdd u1 u2) (zAdd v1 v2)) (zAdd (zAdd u1 v1) (zAdd u2 v2)) := by
    dsimp [zEq, zAdd]; rw [Nat.add_add_add_comm u1.1 u2.1 v1.1 v2.1, Nat.add_add_add_comm u1.2 u2.2 v1.2 v2.2]
  -- Pair (step0 + step1) and (step2 + step3)!
  have h01 : zEq (zAdd (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 3))
                       (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D ^ 2)))
                 (zAdd (zMul ND3 (zMul (6, 0) D))
                       (zMul (zSub (zMul D3 (zOfNat num)) (zMul D2 (zOfNat n1))) (zMul (4, 0) dz0))) := by
    refine zEq_trans (zAdd_congr hstep0 hstep1) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
    · refine zEq_trans (zEq_symm (zMul_add ND3 _ _)) (zMul_congr (zEq_refl ND3) ?_)
      have hD6 : zEq (zAdd D (zMul (5, 0) D)) (zMul (6, 0) D) := by
        dsimp [zEq, zAdd, zMul, zOfNat, D]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm d.D (5 * d.D), ← Nat.succ_mul 5 d.D]
      have hcancel : zEq (zAdd (zMul (4, 0) z00) (zNeg (zMul (4, 0) z00))) (0, 0) := by
        dsimp [zEq, zAdd, zNeg]; rw [Nat.zero_add, Nat.add_comm]
      exact zEq_trans (zAdd_congr (zEq_refl _) (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))))
        (zEq_trans (hsw4 _ _ _ _) (zEq_trans (zAdd_congr hD6 hcancel) (zAdd_zero_r _)))
    · have hneg4 : zEq (zMul (zMul D2 (zOfNat n1)) (zMul (0, 4) dz0))
                       (zMul (zNeg (zMul D2 (zOfNat n1))) (zMul (4, 0) dz0)) := by
        have h04 : zEq (0, 4) (zNeg (4, 0)) := rfl
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr h04 (zEq_refl dz0)) (zMul_neg_l (4, 0) dz0)))
          (zEq_trans (zMul_neg_r _ _) (zEq_symm (zMul_neg_l _ _)))
      exact zEq_trans (zAdd_congr (zEq_refl _) hneg4) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_refl _)))
  have h23 : zEq (zOfNat ((b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true) * d.D +
                          (b3 * d.stepCostNum false true true + n3 * d.stepCostNum true true true)))
                 (zAdd (zMul ND3 (zMul (6, 0) D))
                       (zMul (zSub (zOfNat n3) (zMul D (zOfNat n2))) (zMul (4, 0) dz1))) := by
    refine zEq_trans (zAdd_congr hstep2 hstep3) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ ?_))
    · refine zEq_trans (zEq_symm (zMul_add ND3 _ _)) (zMul_congr (zEq_refl ND3) ?_)
      have hD6 : zEq (zAdd (zMul (5, 0) D) D) (zMul (6, 0) D) := by
        dsimp [zEq, zAdd, zMul, zOfNat, D]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, ← Nat.succ_mul 5 d.D]
      have hcancel : zEq (zAdd (zNeg (zMul (4, 0) z01)) (zMul (4, 0) z01)) (0, 0) := by
        dsimp [zEq, zAdd, zNeg]; rw [Nat.zero_add, Nat.add_comm]
      exact zEq_trans (zAdd_congr (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))) (zEq_refl _))
        (zEq_trans (hsw4 _ _ _ _) (zEq_trans (zAdd_congr hD6 hcancel) (zAdd_zero_r _)))
    · have hneg4 : zEq (zMul (zMul D (zOfNat n2)) (zMul (0, 4) dz1))
                       (zMul (zNeg (zMul D (zOfNat n2))) (zMul (4, 0) dz1)) := by
        have h04 : zEq (0, 4) (zNeg (4, 0)) := rfl
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr h04 (zEq_refl dz1)) (zMul_neg_l (4, 0) dz1)))
          (zEq_trans (zMul_neg_r _ _) (zEq_symm (zMul_neg_l _ _)))
      exact zEq_trans (zAdd_congr hneg4 (zEq_refl _)) (zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_refl _))))
  have hsum : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 3 +
                           ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D ^ 2 +
                            ((b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true) * d.D +
                             (b3 * d.stepCostNum false true true + n3 * d.stepCostNum true true true)))))
                  (zAdd (zMul ND3 (zMul (12, 0) D))
                        (zAdd (zMul (zSub (zMul D3 (zOfNat num)) (zMul D2 (zOfNat n1))) (zMul (4, 0) dz0))
                              (zMul (zSub (zOfNat n3) (zMul D (zOfNat n2))) (zMul (4, 0) dz1)))) := by
    have hassoc : zEq (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 3 +
                               ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D ^ 2 +
                                ((b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true) * d.D +
                                 (b3 * d.stepCostNum false true true + n3 * d.stepCostNum true true true)))))
                      (zAdd (zAdd (zOfNat ((bar * d.stepCostNum false true false + num * d.stepCostNum true true false) * d.D ^ 3))
                                  (zOfNat ((b1 * d.stepCostNum false false false + n1 * d.stepCostNum true false false) * d.D ^ 2)))
                            (zOfNat ((b2 * d.stepCostNum false false true + n2 * d.stepCostNum true false true) * d.D +
                                     (b3 * d.stepCostNum false true true + n3 * d.stepCostNum true true true)))) := by
      dsimp [zEq, zAdd, zOfNat]; rw [Nat.add_assoc]
    refine zEq_trans hassoc (zEq_trans (zAdd_congr h01 h23) (zEq_trans (hsw4 _ _ _ _) (zAdd_congr ?_ (zEq_refl _))))
    refine zEq_trans (zEq_symm (zMul_add ND3 _ _)) (zMul_congr (zEq_refl ND3) ?_)
    exact zEq_trans (zEq_symm (zAdd_mul (6, 0) (6, 0) D)) (zMul_congr rfl (zEq_refl D))
  refine zEq_trans (zEq_symm (zMul_ofNat 3 _)) (zEq_trans (zMul_congr (zEq_refl (3, 0)) hsum) ?_)
  refine zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)
  · refine zEq_trans (zEq_symm (zMul_assoc (3, 0) ND3 _)) (zEq_trans (zMul_congr (zMul_comm (3, 0) ND3) (zEq_refl _)) (zEq_trans (zMul_assoc ND3 (3, 0) _) (zMul_congr (zEq_refl ND3) ?_)))
    exact zEq_trans (zEq_symm (zMul_assoc (3, 0) (12, 0) D)) (zMul_comm (36, 0) D)
  · refine zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_assoc (3, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (3, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (3, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (3, 0) (4, 0) dz0)))
        (zEq_trans (zEq_symm (zMul_assoc _ (12, 0) dz0)) (zEq_trans (zMul_comm _ dz0) (zMul_congr (zEq_refl dz0) (zMul_comm _ (12, 0)))))
    · refine zEq_trans (zEq_symm (zMul_assoc (3, 0) _ _)) (zEq_trans (zMul_congr (zMul_comm (3, 0) _) (zEq_refl _)) (zEq_trans (zMul_assoc _ (3, 0) _) ?_))
      exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (3, 0) (4, 0) dz1)))
        (zEq_trans (zEq_symm (zMul_assoc _ (12, 0) dz1)) (zEq_trans (zMul_comm _ dz1) (zMul_congr (zEq_refl dz1) (zMul_comm _ (12, 0)))))

/-! ### `verifyLeaf` Soundness via 6-Stage `AccBound` Induction -/

private theorem zPow_pos (d : Nat) (hd : 0 < d) : ∀ k : Nat, 0 < d ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => mul_pos2 (zPow_pos d hd k) hd

private theorem nat_pos_of_zLt_zero {n : Nat} (h : zLt (0, 0) (zOfNat n)) : 0 < n := by
  dsimp [zLt, zOfNat] at h; exact h

private theorem nat_pos_of_beq_false {n : Nat} (h : Nat.beq n 0 = false) : 0 < n := by
  cases n with
  | zero => exact Bool.noConfusion h
  | succ k => exact Nat.zero_lt_succ k

private theorem acc_congr_params {ctx : NoiseCtx} {d : JointDist} {Tnum Tden l1 l2 : Nat}
    {k1 s01 s11 k2 s02 s12 : Int} {a0 a1 : SAa}
    (hl : l1 = l2) (hk : zEq (toZ k1) (toZ k2)) (hs0 : zEq (toZ s01) (toZ s02)) (hs1 : zEq (toZ s11) (toZ s12))
    (h : AccBound ctx d Tnum Tden l1 k1 s01 s11 a0 a1) :
    AccBound ctx d Tnum Tden l2 k2 s02 s12 a0 a1 := by
  cases h with
  | inl hw => exact Or.inl hw
  | inr hacc =>
    obtain ⟨A0n, A1n, Ad, ha0, ha1, hkind⟩ := hacc
    refine Or.inr ⟨A0n, A1n, Ad, ha0, ha1, ?_⟩
    cases hkind with
    | inl hz =>
      obtain ⟨hl0, hA0, hA1, hk0, hs00, hs10⟩ := hz
      -- If l1 = 0, wait: we need k2 = 0? Actually let's use zEq (toZ k1) (0, 0) or just prove k2 = 0 from toZ!
      have zEq_toZ_zero {x : Int} (hx : zEq (0, 0) (toZ x)) : x = 0 := by
        cases x with
        | ofNat n => dsimp [zEq, toZ] at hx; rw [← hx]; rfl
        | negSucc n => dsimp [zEq, toZ] at hx; rw [Nat.zero_add] at hx; exact False.elim (Nat.noConfusion hx)
      rw [hk0] at hk; rw [hs00] at hs0; rw [hs10] at hs1
      exact Or.inl ⟨by rw [← hl]; exact hl0, hA0, hA1, zEq_toZ_zero hk, zEq_toZ_zero hs0, zEq_toZ_zero hs1⟩
    | inr hlt =>
      rw [hl] at hlt
      exact Or.inr (zLt_congr
        (zMul_congr (zEq_refl _) (zAdd_congr (zMul_congr (zEq_refl _)
          (zAdd_congr (zMul_congr (zEq_refl _) hk) (zAdd_congr (zMul_congr (zEq_refl _) hs0) (zMul_congr (zEq_refl _) hs1)))) (zEq_refl _)))
        (zEq_refl _) hlt)

private theorem acc_skip_zero {ctx : NoiseCtx} {d : JointDist} {Tnum Tden lSum : Nat}
    {k12 s012 s112 dk ds0 ds1 : Int} {a0 a1 : SAa}
    (h : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1) :
    AccBound ctx d Tnum Tden (lSum + 0) (k12 + dk * ((0 : Nat) : Int)) (s012 + ds0 * ((0 : Nat) : Int))
      (s112 + ds1 * ((0 : Nat) : Int)) a0 a1 := by
  have hz (a c : Int) : zEq (toZ a) (toZ (a + c * ((0 : Nat) : Int))) :=
    zEq_symm (zEq_trans (toZ_add a _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (toZ_mul c _) (by dsimp [zEq, zMul, toZ]))) (zAdd_zero_r _)))
  exact acc_congr_params rfl (hz k12 dk) (hz s012 ds0) (hz s112 ds1) h

private theorem enc_add_zero_term {ctx : NoiseCtx} {a0 : SAa} {A0n Ad dAd : Z}
    (hdAd : zLt (0, 0) dAd) (ha0 : Enc ctx a0 A0n Ad) :
    Enc ctx a0 (zAdd (zMul dAd A0n) (zMul Ad (0, 0))) (zMul Ad dAd) := by
  have hs := enc_scale_rat hdAd ha0
  refine enc_congr ?_ (zMul_comm dAd Ad) hs
  exact zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (by dsimp [zEq, zMul])) (zAdd_zero_r _))

private theorem enc_aff_step {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {a b px sx : SAa} {A B : Z} {k : Nat} (x : Bool)
    (ha : Enc ctx a A (zOfNat (d.D ^ k)))
    (hb : Enc ctx b B (zOfNat (d.D ^ k)))
    (hpx : Enc ctx px (zOfNat (d.p1Num false x)) (zOfNat d.D))
    (hsx : Enc ctx sx (zSub (zOfNat (d.p1Num true x)) (zOfNat (d.p1Num false x))) (zOfNat d.D)) :
    let sx_n := zSub (zOfNat (d.p1Num true x)) (zOfNat (d.p1Num false x))
    Enc ctx (a.mul sx) (zMul sx_n A) (zOfNat (d.D ^ (k + 1))) ∧
    Enc ctx (px.add (sx.mul b)) (zAdd (zMul (zOfNat (d.p1Num false x)) (zOfNat (d.D ^ k))) (zMul sx_n B)) (zOfNat (d.D ^ (k + 1))) := by
  have hDk_pos : zLt (0, 0) (zOfNat (d.D ^ k)) := zLt_ofNat_pos (zPow_pos d.D hv.1 k)
  have hDpow : zEq (zMul (zOfNat (d.D ^ k)) (zOfNat d.D)) (zOfNat (d.D ^ (k + 1))) :=
    zEq_trans (zMul_ofNat (d.D ^ k) d.D) (by rw [Nat.pow_succ]; exact zEq_refl _)
  have hDpow' : zEq (zMul (zOfNat d.D) (zOfNat (d.D ^ k))) (zOfNat (d.D ^ (k + 1))) :=
    zEq_trans (zMul_comm _ _) hDpow
  refine ⟨?_, ?_⟩
  · exact enc_congr (zMul_comm _ _) hDpow (enc_mul ha hsx)
  · have h1 := enc_congr (zMul_comm _ _) hDpow (enc_scale_rat hDk_pos hpx)
    have h2 := enc_congr (zEq_refl _) hDpow' (enc_mul hsx hb)
    exact enc_add_same h1 h2

private theorem inv_cycle_enc {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    (seq : List Bool) (a_aa b_aa : SAa)
    (ha : Enc ctx a_aa (affFold d (1, 0) (0, 0) 1 seq).1 (zOfNat (d.D ^ seq.length)))
    (hb : Enc ctx b_aa (affFold d (1, 0) (0, 0) 1 seq).2.1 (zOfNat (d.D ^ seq.length)))
    (hok : (((SAa.pt S).sub a_aa).invPos).1 = true) :
    let num := (jdCycleWalk d (lastBit seq) seq 0 1).1
    let bar := (jdCycleWalk d (lastBit seq) seq 1 0).2.1
    IsInvCycle d seq num bar ∧ zLt (0, 0) (zOfNat (num + bar)) ∧
    Enc ctx (b_aa.mul (((SAa.pt S).sub a_aa).invPos).2) (zOfNat num) (zOfNat (num + bar)) := by
  have hDL_pos : zLt (0, 0) (zOfNat (d.D ^ seq.length)) := zLt_ofNat_pos (zPow_pos d.D hv.1 seq.length)
  have h1 : Enc ctx (SAa.pt S) (zOfNat (d.D ^ seq.length)) (zOfNat (d.D ^ seq.length)) :=
    enc_congr (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
      (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
      (enc_scale_rat hDL_pos (enc_one ctx))
  have hsub := enc_sub_same h1 ha
  obtain ⟨hw0, hden⟩ := walk_aff_den d hv seq
  have hsub' : Enc ctx ((SAa.pt S).sub a_aa) (zOfNat ((jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) (zOfNat (d.D ^ seq.length)) :=
    enc_congr (zEq_symm hden) (zEq_refl _) hsub
  obtain ⟨hNpos, hinv⟩ := enc_invPos hsub' hok
  have hinv_cyc : IsInvCycle d seq (jdCycleWalk d (lastBit seq) seq 0 1).1 (jdCycleWalk d (lastBit seq) seq 1 0).2.1 :=
    isInv_of_walk01 d hv seq (nat_pos_of_zLt_zero hNpos)
  have hmul := enc_mul (enc_congr (zEq_symm hw0) (zEq_refl _) hb) hinv
  have hy0 : Enc ctx (b_aa.mul (((SAa.pt S).sub a_aa).invPos).2)
      (zOfNat (jdCycleWalk d (lastBit seq) seq 0 1).1)
      (zOfNat ((jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) :=
    enc_cancel hDL_pos hNpos (enc_congr (zMul_comm _ _) (zEq_refl _) hmul)
  exact ⟨hinv_cyc, hNpos, hy0⟩

private theorem zMul_toZ_nat (c : Int) (l : Nat) (x : Z) :
    zEq (zMul (zOfNat l) (zMul (toZ c) x)) (zMul (toZ (c * (l : Int))) x) :=
  zEq_trans (zEq_symm (zMul_assoc (zOfNat l) (toZ c) x))
    (zMul_congr (zEq_trans (zMul_comm (zOfNat l) (toZ c)) (zEq_symm (toZ_mul c (l : Int)))) (zEq_refl x))

private theorem scale_cost_toZ (l : Nat) (x : Z) (c : Int) :
    zEq (zMul (zOfNat l) (zMul x (toZ c))) (zMul x (toZ (c * (l : Int)))) :=
  zEq_trans (zEq_symm (zMul_assoc (zOfNat l) x (toZ c)))
    (zEq_trans (zMul_congr (zMul_comm (zOfNat l) x) (zEq_refl _))
      (zEq_trans (zMul_assoc x (zOfNat l) (toZ c))
        (zMul_congr (zEq_refl x) (zEq_trans (zMul_comm (zOfNat l) (toZ c)) (zEq_symm (toZ_mul c (l : Int)))))))

private theorem scale_cost_dz (l : Nat) (dz c_term : Z) (c : Int) :
    zEq (zMul (zOfNat l) (zMul dz (zMul (toZ c) c_term))) (zMul dz (zMul (toZ (c * (l : Int))) c_term)) :=
  zEq_trans (zEq_symm (zMul_assoc (zOfNat l) dz _))
    (zEq_trans (zMul_congr (zMul_comm (zOfNat l) dz) (zEq_refl _))
      (zEq_trans (zMul_assoc dz (zOfNat l) _) (zMul_congr (zEq_refl dz) (zMul_toZ_nat c l c_term))))

private theorem zMul_one_l (x : Z) : zEq (zMul (1, 0) x) x := by
  dsimp [zEq, zMul]; rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

private theorem zMul_zero_r (x : Z) : zEq (zMul x (0, 0)) (0, 0) := by
  dsimp [zEq, zMul]

private theorem zSub_sub_eq_sub_add_comm (a b c : Z) :
    zEq (zSub (zSub a b) c) (zSub a (zAdd c b)) := by
  dsimp [zEq, zSub, zAdd]
  rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_comm b.2 c.2, Nat.add_assoc a.2 b.1 c.1, Nat.add_comm b.1 c.1]

private theorem zEq_init_aff (num bar : Nat) :
    zEq (zOfNat num) (zAdd (zMul (0, 0) (zOfNat (num + bar))) (zMul (1, 0) (zOfNat num))) :=
  zEq_symm (zEq_trans (zAdd_congr (by dsimp [zEq, zMul]; rw [Nat.zero_mul, Nat.zero_mul]) (zMul_one_l _)) (zAdd_zero_l _))

private theorem enc_p_1D {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d) :
    Enc ctx (SAa.pt S) (zOfNat d.D) (zOfNat d.D) :=
  enc_congr (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
    (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add])
    (enc_scale_rat (zLt_ofNat_pos hv.1) (enc_one ctx))

private theorem enc_aff1_false {ctx : NoiseCtx} {d : JointDist}
    {p0 s0 : SAa}
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D)) :
    Enc ctx s0 (affFold d (1, 0) (0, 0) 1 [false]).1 (zOfNat (d.D ^ 1)) ∧
    Enc ctx p0 (affFold d (1, 0) (0, 0) 1 [false]).2.1 (zOfNat (d.D ^ 1)) := by
  dsimp [affFold]; rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  refine ⟨enc_congr (by dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]) (zEq_refl _) hs0,
          enc_congr (by dsimp [zEq, zAdd, zMul, zOfNat]; rw [Nat.mul_one]) (zEq_refl _) hp0⟩

private theorem leafStage0_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden : Nat} {p0 p2 : SAa}
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hp2 : Enc ctx p2 (zOfNat (d.p1Num true false)) (zOfNat d.D))
    (l0 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l0 0 then (true, SAa.pt 0, SAa.pt 0) else
      let (ok, inv) := ((SAa.pt S).sub p2 |>.add p0).invPos
      (ok, (p0.mul inv).scaleInt ((-48) * (l0 : Int)), SAa.pt 0))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (0 + l0) (0 + 60 * (l0 : Int)) (0 + (-48) * (l0 : Int)) (0 + 0 * (l0 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have h1D : Enc ctx (SAa.pt S) (zOfNat d.D) (zOfNat d.D) := enc_p_1D hv
  cases hb0 : Nat.beq l0 0 with
  | true =>
    have hl0 : l0 = 0 := nat_eq_of_beq l0 0 hb0
    dsimp only; rw [hl0]; exact acc_skip_zero (acc_base ctx d Tnum Tden)
  | false =>
    have hl0 : 0 < l0 := nat_pos_of_beq_false hb0
    rw [hb0] at hok; dsimp only at hok ⊢
    have hden_aa : Enc ctx (((SAa.pt S).sub p2).add p0)
        (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false)))) (zOfNat d.D) := by
      refine enc_congr ?_ (zEq_refl _) (enc_add_same (enc_sub_same h1D hp2) hp0)
      dsimp [zEq, zAdd, zSub, zOfNat]; rw [Nat.zero_add, Nat.zero_add]
    obtain ⟨hw0, hden0⟩ := walk_aff_den d hv [false]
    have hden0' : zEq (zOfNat ((jdCycleWalk d false [false] 0 1).1 + (jdCycleWalk d false [false] 1 0).2.1))
                      (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false)))) := by
      dsimp [affFold, lastBit, List.length] at hden0
      refine zEq_trans hden0 (zSub_congr (by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _) ?_)
      dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
    have hw0' : zEq (zOfNat (jdCycleWalk d false [false] 0 1).1) (zOfNat (d.p1Num false false)) := by
      dsimp [affFold, lastBit] at hw0
      exact zEq_trans hw0 (by dsimp [zEq, zAdd, zMul, zOfNat]; rw [Nat.mul_one])
    obtain ⟨hNpos, hinv⟩ := enc_invPos (enc_congr (zEq_symm hden0') (zEq_refl _) hden_aa) hok
    let num := (jdCycleWalk d false [false] 0 1).1
    let bar := (jdCycleWalk d false [false] 1 0).2.1
    have hy0 : Enc ctx (p0.mul (((SAa.pt S).sub p2).add p0).invPos.2) (zOfNat num) (zOfNat (num + bar)) :=
      enc_cancel hDpos hNpos (enc_congr (zMul_comm _ _) (zEq_refl _) (enc_mul (enc_congr (zEq_symm hw0') (zEq_refl _) hp0) hinv))
    have hdA0 : Enc ctx ((p0.mul (((SAa.pt S).sub p2).add p0).invPos.2).scaleInt ((-48) * (l0 : Int)))
        (zMul (toZ ((-48) * (l0 : Int))) (zOfNat num)) (zOfNat (num + bar)) :=
      enc_scaleInt ((-48) * (l0 : Int)) hy0
    refine acc_combine (dA0 := zMul (toZ ((-48) * (l0 : Int))) (zOfNat num)) (acc_base ctx d Tnum Tden) hl0 (List.Mem.head _) rfl
      (isInv_of_walk01 d hv [false] (nat_pos_of_zLt_zero hNpos)) hNpos
      (fun A0n Ad ha0 => ?_)
      (fun A1n Ad ha1 => enc_add_zero_term hNpos ha1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hA0z : zEq A0n (0, 0) := by
        have hle := ha0.2.2
        have hev : zEq (SAa.evalLin ctx (SAa.pt 0)) (0, 0) := by
          dsimp [SAa.evalLin, SAa.pt, zEq, zAdd, zMul, toZ]
          rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
        have hle' := zAbsLe_congr
          (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hev) (zMul_zero_r Ad))) (zAdd_zero_r _))
          (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_r (zOfNat ctx.M))) (zMul_zero_r Ad)) hle
        have hsm_pos : zLt (0, 0) (zOfNat (S_nat * ctx.M)) := zLt_ofNat_pos (mul_pos2 (by decide) ctx.hM)
        have hA0_0 : zEq (zMul (zOfNat (S_nat * ctx.M)) A0n) (0, 0) :=
          Nat.le_antisymm hle'.2 hle'.1
        have hle1 : zLe (zMul (zOfNat (S_nat * ctx.M)) A0n) (zMul (zOfNat (S_nat * ctx.M)) (0, 0)) :=
          zLe_congr (zEq_symm hA0_0) (zEq_symm (zMul_zero_r _)) (zLe_refl (0, 0))
        have hle2 : zLe (zMul (zOfNat (S_nat * ctx.M)) (0, 0)) (zMul (zOfNat (S_nat * ctx.M)) A0n) :=
          zLe_congr (zEq_symm (zMul_zero_r _)) (zEq_symm hA0_0) (zLe_refl (0, 0))
        exact Nat.le_antisymm (zLe_of_mul_pos hsm_pos hle1) (zLe_of_mul_pos hsm_pos hle2)
      refine enc_congr ?_ (zEq_refl _) (enc_scale_rat ha0.1 hdA0)
      exact zEq_symm (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hA0z) (zMul_zero_r _)) (zEq_refl _)) (zAdd_zero_l _))
    · have hc0 := cost_c0 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l0 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l0) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l0)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l0) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 12 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l0)) hc0) ?_)
      refine zEq_trans (zMul_add (zOfNat l0) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l0) (zOfNat (num + bar)) _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l0) _) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat (num + bar)) (zOfNat l0) _) (zMul_congr (zEq_refl _) ?_)))
        refine zEq_trans (zMul_add (zOfNat l0) _ _) (zAdd_congr (scale_cost_toZ l0 _ 60) ?_)
        refine zEq_trans (scale_cost_toZ l0 _ (-48)) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (toZ_mul 0 (l0 : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zMul_zero_r _))) (zAdd_zero_r _))
      · refine zEq_trans (scale_cost_dz l0 _ _ (-48)) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_r _)) (zAdd_zero_r _))
    · refine zEq_trans (zMul_ofNat _ _) ?_
      dsimp [List.length]; rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _

private theorem leafStage1_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden lSum : Nat} {k12 s012 s112 : Int} {a0 a1 p1 p3 : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    (hp1 : Enc ctx p1 (zOfNat (d.p1Num false true)) (zOfNat d.D))
    (hp3 : Enc ctx p3 (zOfNat (d.p1Num true true)) (zOfNat d.D))
    (l1 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l1 0 then (true, a0, a1) else
      let (ok, inv) := ((SAa.pt S).sub p3 |>.add p1).invPos
      (ok, a0, a1.add ((p1.mul inv).scaleInt (48 * (l1 : Int)))))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (lSum + l1) (k12 + 12 * (l1 : Int)) (s012 + 0 * (l1 : Int)) (s112 + 48 * (l1 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have h1D : Enc ctx (SAa.pt S) (zOfNat d.D) (zOfNat d.D) := enc_p_1D hv
  cases hb1 : Nat.beq l1 0 with
  | true =>
    have hl1 : l1 = 0 := nat_eq_of_beq l1 0 hb1
    dsimp only; rw [hl1]; exact acc_skip_zero hprev
  | false =>
    have hl1 : 0 < l1 := nat_pos_of_beq_false hb1
    rw [hb1] at hok; dsimp only at hok ⊢
    have hden_aa : Enc ctx (((SAa.pt S).sub p3).add p1)
        (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true)))) (zOfNat d.D) := by
      refine enc_congr ?_ (zEq_refl _) (enc_add_same (enc_sub_same h1D hp3) hp1)
      dsimp [zEq, zAdd, zSub, zOfNat]; rw [Nat.zero_add, Nat.zero_add]
    obtain ⟨hw0, hden1⟩ := walk_aff_den d hv [true]
    have hden1' : zEq (zOfNat ((jdCycleWalk d true [true] 0 1).1 + (jdCycleWalk d true [true] 1 0).2.1))
                      (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true)))) := by
      dsimp [affFold, lastBit, List.length] at hden1
      refine zEq_trans hden1 (zSub_congr (by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _) ?_)
      dsimp [zEq, zMul]; rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
    have hw0' : zEq (zOfNat (jdCycleWalk d true [true] 0 1).1) (zOfNat (d.p1Num false true)) := by
      dsimp [affFold, lastBit] at hw0
      exact zEq_trans hw0 (by dsimp [zEq, zAdd, zMul, zOfNat]; rw [Nat.mul_one])
    obtain ⟨hNpos, hinv⟩ := enc_invPos (enc_congr (zEq_symm hden1') (zEq_refl _) hden_aa) hok
    let num := (jdCycleWalk d true [true] 0 1).1
    let bar := (jdCycleWalk d true [true] 1 0).2.1
    have hy0 : Enc ctx (p1.mul (((SAa.pt S).sub p3).add p1).invPos.2) (zOfNat num) (zOfNat (num + bar)) :=
      enc_cancel hDpos hNpos (enc_congr (zMul_comm _ _) (zEq_refl _) (enc_mul (enc_congr (zEq_symm hw0') (zEq_refl _) hp1) hinv))
    have hdA1 : Enc ctx ((p1.mul (((SAa.pt S).sub p3).add p1).invPos.2).scaleInt (48 * (l1 : Int)))
        (zMul (toZ (48 * (l1 : Int))) (zOfNat num)) (zOfNat (num + bar)) :=
      enc_scaleInt (48 * (l1 : Int)) hy0
    refine acc_combine hprev hl1 (List.Mem.tail _ (List.Mem.head _)) rfl
      (isInv_of_walk01 d hv [true] (nat_pos_of_zLt_zero hNpos)) hNpos
      (fun A0n Ad ha0 => enc_add_zero_term hNpos ha0)
      (fun A1n Ad ha1 => enc_add_rat ha1 hdA1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hc1 := cost_c1 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l1 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l1) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l1)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l1) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 12 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l1)) hc1) ?_)
      refine zEq_trans (zMul_add (zOfNat l1) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l1) (zOfNat (num + bar)) _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l1) _) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat (num + bar)) (zOfNat l1) _) (zMul_congr (zEq_refl _) ?_)))
        refine zEq_trans (zMul_add (zOfNat l1) _ _) (zAdd_congr (scale_cost_toZ l1 _ 12) ?_)
        refine zEq_trans (scale_cost_toZ l1 _ 48) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (toZ_mul 0 (l1 : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zMul_zero_r _)) (zEq_refl _)) (zAdd_zero_l _))
      · refine zEq_trans (scale_cost_dz l1 _ _ 48) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zMul_zero_r _) (zEq_refl _)) (zAdd_zero_l _))
    · refine zEq_trans (zMul_ofNat _ _) ?_
      dsimp [List.length]; rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _

private theorem leafStage2_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden lSum : Nat} {k12 s012 s112 : Int} {a0 a1 p0 p1 s0 s1 : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hp1 : Enc ctx p1 (zOfNat (d.p1Num false true)) (zOfNat d.D))
    (hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D))
    (hs1 : Enc ctx s1 (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true))) (zOfNat d.D))
    (l2 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l2 0 then (true, a0, a1) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let (ok, inv) := ((SAa.pt S).sub a2).invPos
      let y0 := b2.mul inv
      (ok, a0.add (y0.scaleInt (24 * (l2 : Int))), a1.add ((p0.add (s0.mul y0)).scaleInt ((-24) * (l2 : Int)))))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (lSum + l2) (k12 + 36 * (l2 : Int)) (s012 + 24 * (l2 : Int)) (s112 + (-24) * (l2 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  cases hb2 : Nat.beq l2 0 with
  | true =>
    have hl2 : l2 = 0 := nat_eq_of_beq l2 0 hb2
    dsimp only; rw [hl2]; exact acc_skip_zero hprev
  | false =>
    have hl2 : 0 < l2 := nat_pos_of_beq_false hb2
    rw [hb2] at hok; dsimp only at hok ⊢
    obtain ⟨h1_0, h1_1⟩ := enc_aff1_false hp0 hs0
    obtain ⟨ha2, hb2_enc⟩ := enc_aff_step hv true h1_0 h1_1 hp1 hs1
    obtain ⟨hinv2, hNpos, hy0⟩ := inv_cycle_enc hv [false, true] (s0.mul s1) (p1.add (s1.mul p0)) ha2 hb2_enc hok
    let num := (jdCycleWalk d true [false, true] 0 1).1
    let bar := (jdCycleWalk d true [false, true] 1 0).2.1
    let n1  := jdNextNum d false num bar
    let y0_aa := (p1.add (s1.mul p0)).mul (((SAa.pt S).sub (s0.mul s1)).invPos).2
    have hdAd_pos : zLt (0, 0) (zMul (zOfNat (num + bar)) (zOfNat d.D)) := zMul_pos_pos hNpos hDpos
    have hy0_D : Enc ctx y0_aa (zMul (zOfNat d.D) (zOfNat num)) (zMul (zOfNat (num + bar)) (zOfNat d.D)) :=
      enc_congr (zEq_refl _) (zMul_comm _ _) (enc_scale_rat hDpos hy0)
    have hy1 : Enc ctx (p0.add (s0.mul y0_aa)) (zOfNat n1) (zMul (zOfNat (num + bar)) (zOfNat d.D)) := by
      have hp0_N := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hp0)
      have hs0_y := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul hs0 hy0)
      exact enc_congr (zEq_symm (jdNextNum_Z d false num bar)) (zEq_refl _) (enc_add_same hp0_N hs0_y)
    have hdA0 := enc_scaleInt (24 * (l2 : Int)) hy0_D
    have hdA1 := enc_scaleInt ((-24) * (l2 : Int)) hy1
    refine acc_combine hprev hl2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl
      hinv2 hdAd_pos
      (fun A0n Ad ha0 => enc_add_rat ha0 hdA0)
      (fun A1n Ad ha1 => enc_add_rat ha1 hdA1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hc2 := cost_c2 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l2 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l2) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l2)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l2) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 6 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l2)) hc2) ?_)
      refine zEq_trans (zMul_add (zOfNat l2) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l2) _ _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l2) _) (zEq_refl _))
            (zEq_trans (zMul_assoc _ (zOfNat l2) _) (zMul_congr (zEq_refl _) ?_)))
        exact zEq_trans (zMul_add (zOfNat l2) _ _) (zAdd_congr (scale_cost_toZ l2 _ 36)
          (zEq_trans (zMul_add (zOfNat l2) _ _) (zAdd_congr (scale_cost_toZ l2 _ 24) (scale_cost_toZ l2 _ (-24)))))
      · exact zEq_trans (zMul_add (zOfNat l2) _ _) (zAdd_congr (scale_cost_dz l2 _ _ 24) (scale_cost_dz l2 _ _ (-24)))
    · refine zEq_trans (zMul_congr (zMul_ofNat _ _) (zEq_refl _)) (zEq_trans (zMul_ofNat _ _) ?_)
      dsimp [List.length]; rw [Nat.one_mul, assoc2 (num + bar) d.D d.D, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _

private theorem leafStage3_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden lSum : Nat} {k12 s012 s112 : Int} {a0 a1 p0 p1 s0 s1 : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hp1 : Enc ctx p1 (zOfNat (d.p1Num false true)) (zOfNat d.D))
    (hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D))
    (hs1 : Enc ctx s1 (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true))) (zOfNat d.D))
    (l3 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l3 0 then (true, a0, a1) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, a0.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (16 * (l3 : Int))),
           a1.add ((b2.add (a2.mul y0)).scaleInt ((-16) * (l3 : Int)))))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (lSum + l3) (k12 + 44 * (l3 : Int)) (s012 + 0 * (l3 : Int)) (s112 + (-16) * (l3 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have hD2pos : zLt (0, 0) (zOfNat (d.D ^ 2)) := zLt_ofNat_pos (zPow_pos d.D hv.1 2)
  have h1D : Enc ctx (SAa.pt S) (zOfNat d.D) (zOfNat d.D) := enc_p_1D hv
  cases hb3 : Nat.beq l3 0 with
  | true =>
    have hl3 : l3 = 0 := nat_eq_of_beq l3 0 hb3
    dsimp only; rw [hl3]; exact acc_skip_zero hprev
  | false =>
    have hl3 : 0 < l3 := nat_pos_of_beq_false hb3
    rw [hb3] at hok; dsimp only at hok ⊢
    obtain ⟨h1_0, h1_1⟩ := enc_aff1_false hp0 hs0
    obtain ⟨ha2, hb2_enc⟩ := enc_aff_step hv false h1_0 h1_1 hp0 hs0
    obtain ⟨ha3, hb3_enc⟩ := enc_aff_step hv true ha2 hb2_enc hp1 hs1
    let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
    let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
    obtain ⟨hinv3, hNpos, hy0⟩ := inv_cycle_enc hv [false, false, true] a3 b3 ha3 hb3_enc hok
    let num := (jdCycleWalk d true [false, false, true] 0 1).1
    let bar := (jdCycleWalk d true [false, false, true] 1 0).2.1
    let n1  := jdNextNum d false num bar
    let b1  := jdNextBar d false num bar
    let n2  := jdNextNum d false n1 b1
    let y0_aa := b3.mul (((SAa.pt S).sub a3).invPos).2
    have hdAd_pos : zLt (0, 0) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := zMul_pos_pos hNpos hD2pos
    have hy0_y1 : Enc ctx ((((SAa.pt S).sub s0).mul y0_aa).sub p0)
        (zSub (zMul (zOfNat (d.D ^ 2)) (zOfNat num)) (zMul (zOfNat d.D) (zOfNat n1)))
        (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
      have h1ms0 := enc_sub_same h1D hs0
      have hm := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul h1ms0 hy0)
      have hp0N := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hp0)
      have hdiff := enc_sub_same hm hp0N
      have hnum_eq : zEq (zSub (zMul (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false)))) (zOfNat num))
                               (zMul (zOfNat (d.p1Num false false)) (zOfNat (num + bar))))
                         (zSub (zMul (zOfNat d.D) (zOfNat num)) (zOfNat n1)) :=
        zEq_trans (zSub_congr (zSub_mul _ _ _) (zEq_refl _))
          (zEq_trans (zSub_sub_eq_sub_add_comm _ _ _) (zSub_congr (zEq_refl _) (zEq_symm (jdNextNum_Z d false num bar))))
      have hsc := enc_scale_rat hDpos (enc_congr hnum_eq (zEq_refl _) hdiff)
      refine enc_congr ?_ ?_ hsc
      · refine zEq_trans (zMul_sub (zOfNat d.D) _ _) (zSub_congr ?_ (zEq_refl _))
        refine zEq_trans (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat d.D) _)) (zMul_congr ?_ (zEq_refl _))
        refine zEq_trans (zMul_ofNat d.D d.D) ?_; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _
      · refine zEq_trans (zMul_comm (zOfNat d.D) _) (zEq_trans (zMul_assoc _ (zOfNat d.D) (zOfNat d.D)) (zMul_congr (zEq_refl _) ?_))
        refine zEq_trans (zMul_ofNat d.D d.D) ?_; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _
    have hy2 : Enc ctx (b2.add (a2.mul y0_aa)) (zOfNat n2) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
      have hb2N := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hb2_enc)
      have ha2y := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul ha2 hy0)
      have hadd := enc_add_same hb2N ha2y
      have hn2_eq : zEq (zOfNat n2)
          (zAdd (zMul (affFold d (1, 0) (0, 0) 1 [false, false]).2.1 (zOfNat (num + bar)))
                (zMul (affFold d (1, 0) (0, 0) 1 [false, false]).1 (zOfNat num))) :=
        affFold_walk d hv [false, false] true num bar (1, 0) (0, 0) 1 num bar
          (by rw [Nat.mul_one]) (zEq_init_aff num bar)
      exact enc_congr (zEq_symm hn2_eq) (zEq_refl _) hadd
    have hdA0 := enc_scaleInt (16 * (l3 : Int)) hy0_y1
    have hdA1 := enc_scaleInt ((-16) * (l3 : Int)) hy2
    refine acc_combine hprev hl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl
      hinv3 hdAd_pos
      (fun A0n Ad ha0 => enc_add_rat ha0 hdA0)
      (fun A1n Ad ha1 => enc_add_rat ha1 hdA1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hc3 := cost_c3 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l3 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l3) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l3)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l3) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 4 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l3)) hc3) ?_)
      refine zEq_trans (zMul_add (zOfNat l3) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l3) _ _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l3) _) (zEq_refl _))
            (zEq_trans (zMul_assoc _ (zOfNat l3) _) (zMul_congr (zEq_refl _) ?_)))
        refine zEq_trans (zMul_add (zOfNat l3) _ _) (zAdd_congr (scale_cost_toZ l3 _ 44) ?_)
        refine zEq_trans (scale_cost_toZ l3 _ (-16)) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (toZ_mul 0 (l3 : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zMul_zero_r _)) (zEq_refl _)) (zAdd_zero_l _))
      · exact zEq_trans (zMul_add (zOfNat l3) _ _) (zAdd_congr (scale_cost_dz l3 _ _ 16) (scale_cost_dz l3 _ _ (-16)))
    · refine zEq_trans (zMul_congr (zMul_ofNat _ _) (zEq_refl _)) (zEq_trans (zMul_ofNat _ _) ?_)
      dsimp [List.length]; rw [Nat.one_mul, assoc2 (num + bar) (d.D ^ 2) d.D, ← Nat.pow_succ]; exact zEq_refl _

private theorem leafStage4_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden lSum : Nat} {k12 s012 s112 : Int} {a0 a1 p0 p1 s0 s1 : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hp1 : Enc ctx p1 (zOfNat (d.p1Num false true)) (zOfNat d.D))
    (hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D))
    (hs1 : Enc ctx s1 (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true))) (zOfNat d.D))
    (l4 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l4 0 then (true, a0, a1) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, a0.add (y0.scaleInt (16 * (l4 : Int))),
           a1.add (((b2.sub p0).add ((a2.sub s0).mul y0)).scaleInt (16 * (l4 : Int)))))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (lSum + l4) (k12 + 28 * (l4 : Int)) (s012 + 16 * (l4 : Int)) (s112 + 0 * (l4 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have hD2pos : zLt (0, 0) (zOfNat (d.D ^ 2)) := zLt_ofNat_pos (zPow_pos d.D hv.1 2)
  cases hb4 : Nat.beq l4 0 with
  | true =>
    have hl4 : l4 = 0 := nat_eq_of_beq l4 0 hb4
    dsimp only; rw [hl4]; exact acc_skip_zero hprev
  | false =>
    have hl4 : 0 < l4 := nat_pos_of_beq_false hb4
    rw [hb4] at hok; dsimp only at hok ⊢
    obtain ⟨h1_0, h1_1⟩ := enc_aff1_false hp0 hs0
    obtain ⟨ha2, hb2_enc⟩ := enc_aff_step hv true h1_0 h1_1 hp1 hs1
    obtain ⟨ha3, hb3_enc⟩ := enc_aff_step hv true ha2 hb2_enc hp1 hs1
    let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
    let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
    obtain ⟨hinv4, hNpos, hy0⟩ := inv_cycle_enc hv [false, true, true] a3 b3 ha3 hb3_enc hok
    let num := (jdCycleWalk d true [false, true, true] 0 1).1
    let bar := (jdCycleWalk d true [false, true, true] 1 0).2.1
    let n1  := jdNextNum d false num bar
    let b1  := jdNextBar d false num bar
    let n2  := jdNextNum d true n1 b1
    let y0_aa := b3.mul (((SAa.pt S).sub a3).invPos).2
    have hdAd_pos : zLt (0, 0) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := zMul_pos_pos hNpos hD2pos
    have hy0_D2 : Enc ctx y0_aa (zMul (zOfNat (d.D ^ 2)) (zOfNat num)) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) :=
      enc_congr (zEq_refl _) (zMul_comm _ _) (enc_scale_rat hD2pos hy0)
    have hy2_y1 : Enc ctx ((b2.sub p0).add ((a2.sub s0).mul y0_aa))
        (zSub (zOfNat n2) (zMul (zOfNat d.D) (zOfNat n1)))
        (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2))) := by
      have hD2_eq : zEq (zMul (zOfNat d.D) (zOfNat d.D)) (zOfNat (d.D ^ 2)) := by
        refine zEq_trans (zMul_ofNat d.D d.D) ?_; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact zEq_refl _
      have hp0_D2 := enc_congr (zEq_refl _) hD2_eq (enc_scale_rat hDpos hp0)
      have hs0_D2 := enc_congr (zEq_refl _) hD2_eq (enc_scale_rat hDpos hs0)
      have hb_diff := enc_sub_same hb2_enc hp0_D2
      have ha_diff := enc_sub_same ha2 hs0_D2
      have hbN := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hb_diff)
      have hay := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul ha_diff hy0)
      have hadd := enc_add_same hbN hay
      have hn2_eq : zEq (zOfNat n2)
          (zAdd (zMul (affFold d (1, 0) (0, 0) 1 [false, true]).2.1 (zOfNat (num + bar)))
                (zMul (affFold d (1, 0) (0, 0) 1 [false, true]).1 (zOfNat num))) :=
        affFold_walk d hv [false, true] true num bar (1, 0) (0, 0) 1 num bar
          (by rw [Nat.mul_one]) (zEq_init_aff num bar)
      have hnum_eq : zEq (zAdd (zMul (zSub (affFold d (1, 0) (0, 0) 1 [false, true]).2.1 (zMul (zOfNat d.D) (zOfNat (d.p1Num false false)))) (zOfNat (num + bar)))
                               (zMul (zSub (affFold d (1, 0) (0, 0) 1 [false, true]).1 (zMul (zOfNat d.D) (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))))) (zOfNat num)))
                         (zSub (zOfNat n2) (zMul (zOfNat d.D) (zOfNat n1))) := by
        refine zEq_trans (zAdd_congr (zSub_mul _ _ _) (zSub_mul _ _ _)) ?_
        have hsw (u1 v1 u2 v2 : Z) : zEq (zAdd (zSub u1 v1) (zSub u2 v2)) (zSub (zAdd u1 u2) (zAdd v1 v2)) := by
          dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm u1.1 v1.2 u2.1 v2.2, Nat.add_add_add_comm u1.2 v1.1 u2.2 v2.1]
        refine zEq_trans (hsw _ _ _ _) (zSub_congr (zEq_symm hn2_eq) ?_)
        refine zEq_trans (zAdd_congr (zMul_assoc (zOfNat d.D) _ _) (zMul_assoc (zOfNat d.D) _ _)) ?_
        exact zEq_trans (zEq_symm (zMul_add (zOfNat d.D) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (jdNextNum_Z d false num bar)))
      exact enc_congr hnum_eq (zEq_refl _) hadd
    have hdA0 := enc_scaleInt (16 * (l4 : Int)) hy0_D2
    have hdA1 := enc_scaleInt (16 * (l4 : Int)) hy2_y1
    refine acc_combine hprev hl4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl
      hinv4 hdAd_pos
      (fun A0n Ad ha0 => enc_add_rat ha0 hdA0)
      (fun A1n Ad ha1 => enc_add_rat ha1 hdA1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hc4 := cost_c4 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l4 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l4) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l4)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l4) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 4 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l4)) hc4) ?_)
      refine zEq_trans (zMul_add (zOfNat l4) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l4) _ _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l4) _) (zEq_refl _))
            (zEq_trans (zMul_assoc _ (zOfNat l4) _) (zMul_congr (zEq_refl _) ?_)))
        refine zEq_trans (zMul_add (zOfNat l4) _ _) (zAdd_congr (scale_cost_toZ l4 _ 28) ?_)
        refine zEq_trans (scale_cost_toZ l4 _ 16) ?_
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (toZ_mul 0 (l4 : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zMul_zero_r _))) (zAdd_zero_r _))
      · exact zEq_trans (zMul_add (zOfNat l4) _ _) (zAdd_congr (scale_cost_dz l4 _ _ 16) (scale_cost_dz l4 _ _ 16))
    · refine zEq_trans (zMul_congr (zMul_ofNat _ _) (zEq_refl _)) (zEq_trans (zMul_ofNat _ _) ?_)
      dsimp [List.length]; rw [Nat.one_mul, assoc2 (num + bar) (d.D ^ 2) d.D, ← Nat.pow_succ]; exact zEq_refl _

private theorem leafStage5_sound {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d)
    {Tnum Tden lSum : Nat} {k12 s012 s112 : Int} {a0 a1 p0 p1 s0 s1 : SAa}
    (hprev : AccBound ctx d Tnum Tden lSum k12 s012 s112 a0 a1)
    (hp0 : Enc ctx p0 (zOfNat (d.p1Num false false)) (zOfNat d.D))
    (hp1 : Enc ctx p1 (zOfNat (d.p1Num false true)) (zOfNat d.D))
    (hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D))
    (hs1 : Enc ctx s1 (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true))) (zOfNat d.D))
    (l5 : Nat)
    (st : Bool × SAa × SAa)
    (hst : st = if Nat.beq l5 0 then (true, a0, a1) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let a4 := a3.mul s1; let b4 := p1.add (s1.mul b3)
      let (ok, inv) := ((SAa.pt S).sub a4).invPos
      let y0 := b4.mul inv
      (ok, a0.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (12 * (l5 : Int))),
           a1.add (((b3.sub b2).add ((a3.sub a2).mul y0)).scaleInt (12 * (l5 : Int)))))
    (hok : st.1 = true) :
    AccBound ctx d Tnum Tden (lSum + l5) (k12 + 36 * (l5 : Int)) (s012 + 0 * (l5 : Int)) (s112 + 0 * (l5 : Int)) st.2.1 st.2.2 := by
  subst hst
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have hD2pos : zLt (0, 0) (zOfNat (d.D ^ 2)) := zLt_ofNat_pos (zPow_pos d.D hv.1 2)
  have hD3pos : zLt (0, 0) (zOfNat (d.D ^ 3)) := zLt_ofNat_pos (zPow_pos d.D hv.1 3)
  have h1D : Enc ctx (SAa.pt S) (zOfNat d.D) (zOfNat d.D) := enc_p_1D hv
  cases hb5 : Nat.beq l5 0 with
  | true =>
    have hl5 : l5 = 0 := nat_eq_of_beq l5 0 hb5
    dsimp only; rw [hl5]; exact acc_skip_zero hprev
  | false =>
    have hl5 : 0 < l5 := nat_pos_of_beq_false hb5
    rw [hb5] at hok; dsimp only at hok ⊢
    obtain ⟨h1_0, h1_1⟩ := enc_aff1_false hp0 hs0
    obtain ⟨ha2, hb2_enc⟩ := enc_aff_step hv false h1_0 h1_1 hp0 hs0
    obtain ⟨ha3, hb3_enc⟩ := enc_aff_step hv true ha2 hb2_enc hp1 hs1
    obtain ⟨ha4, hb4_enc⟩ := enc_aff_step hv true ha3 hb3_enc hp1 hs1
    let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
    let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
    let a4 := a3.mul s1; let b4 := p1.add (s1.mul b3)
    obtain ⟨hinv5, hNpos, hy0⟩ := inv_cycle_enc hv [false, false, true, true] a4 b4 ha4 hb4_enc hok
    let num := (jdCycleWalk d true [false, false, true, true] 0 1).1
    let bar := (jdCycleWalk d true [false, false, true, true] 1 0).2.1
    let n1  := jdNextNum d false num bar
    let b1  := jdNextBar d false num bar
    let n2  := jdNextNum d false n1 b1
    let b2' := jdNextBar d false n1 b1
    let n3  := jdNextNum d true n2 b2'
    let y0_aa := b4.mul (((SAa.pt S).sub a4).invPos).2
    have hdAd_pos : zLt (0, 0) (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := zMul_pos_pos hNpos hD3pos
    have hy0_y1 : Enc ctx ((((SAa.pt S).sub s0).mul y0_aa).sub p0)
        (zSub (zMul (zOfNat (d.D ^ 3)) (zOfNat num)) (zMul (zOfNat (d.D ^ 2)) (zOfNat n1)))
        (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := by
      have h1ms0 := enc_sub_same h1D hs0
      have hm := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul h1ms0 hy0)
      have hp0N := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hp0)
      have hdiff := enc_sub_same hm hp0N
      have hnum_eq : zEq (zSub (zMul (zSub (zOfNat d.D) (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false)))) (zOfNat num))
                               (zMul (zOfNat (d.p1Num false false)) (zOfNat (num + bar))))
                         (zSub (zMul (zOfNat d.D) (zOfNat num)) (zOfNat n1)) :=
        zEq_trans (zSub_congr (zSub_mul _ _ _) (zEq_refl _))
          (zEq_trans (zSub_sub_eq_sub_add_comm _ _ _) (zSub_congr (zEq_refl _) (zEq_symm (jdNextNum_Z d false num bar))))
      have hsc := enc_scale_rat hD2pos (enc_congr hnum_eq (zEq_refl _) hdiff)
      refine enc_congr ?_ ?_ hsc
      · refine zEq_trans (zMul_sub (zOfNat (d.D ^ 2)) _ _) (zSub_congr ?_ (zEq_refl _))
        refine zEq_trans (zEq_symm (zMul_assoc (zOfNat (d.D ^ 2)) (zOfNat d.D) _)) (zMul_congr ?_ (zEq_refl _))
        refine zEq_trans (zMul_ofNat (d.D ^ 2) d.D) ?_; rw [← Nat.pow_succ]; exact zEq_refl _
      · refine zEq_trans (zMul_comm (zOfNat (d.D ^ 2)) _) (zEq_trans (zMul_assoc _ (zOfNat d.D) (zOfNat (d.D ^ 2))) (zMul_congr (zEq_refl _) ?_))
        refine zEq_trans (zMul_comm (zOfNat d.D) (zOfNat (d.D ^ 2))) (zEq_trans (zMul_ofNat (d.D ^ 2) d.D) ?_)
        rw [← Nat.pow_succ]; exact zEq_refl _
    have hy3_y2 : Enc ctx ((b3.sub b2).add ((a3.sub a2).mul y0_aa))
        (zSub (zOfNat n3) (zMul (zOfNat d.D) (zOfNat n2)))
        (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) := by
      have hD3_eq : zEq (zMul (zOfNat d.D) (zOfNat (d.D ^ 2))) (zOfNat (d.D ^ 3)) := by
        refine zEq_trans (zMul_comm _ _) (zEq_trans (zMul_ofNat (d.D ^ 2) d.D) ?_); rw [← Nat.pow_succ]; exact zEq_refl _
      have hb2_D3 := enc_congr (zEq_refl _) hD3_eq (enc_scale_rat hDpos hb2_enc)
      have ha2_D3 := enc_congr (zEq_refl _) hD3_eq (enc_scale_rat hDpos ha2)
      have hb_diff := enc_sub_same hb3_enc hb2_D3
      have ha_diff := enc_sub_same ha3 ha2_D3
      have hbN := enc_congr (zMul_comm _ _) (zEq_refl _) (enc_scale_rat hNpos hb_diff)
      have hay := enc_congr (zEq_refl _) (zMul_comm _ _) (enc_mul ha_diff hy0)
      have hadd := enc_add_same hbN hay
      have hn2_eq : zEq (zOfNat n2)
          (zAdd (zMul (affFold d (1, 0) (0, 0) 1 [false, false]).2.1 (zOfNat (num + bar)))
                (zMul (affFold d (1, 0) (0, 0) 1 [false, false]).1 (zOfNat num))) :=
        affFold_walk d hv [false, false] true num bar (1, 0) (0, 0) 1 num bar
          (by rw [Nat.mul_one]) (zEq_init_aff num bar)
      have hn3_eq : zEq (zOfNat n3)
          (zAdd (zMul (affFold d (1, 0) (0, 0) 1 [false, false, true]).2.1 (zOfNat (num + bar)))
                (zMul (affFold d (1, 0) (0, 0) 1 [false, false, true]).1 (zOfNat num))) :=
        affFold_walk d hv [false, false, true] true num bar (1, 0) (0, 0) 1 num bar
          (by rw [Nat.mul_one]) (zEq_init_aff num bar)
      have hnum_eq : zEq (zAdd (zMul (zSub (affFold d (1, 0) (0, 0) 1 [false, false, true]).2.1 (zMul (zOfNat d.D) (affFold d (1, 0) (0, 0) 1 [false, false]).2.1)) (zOfNat (num + bar)))
                               (zMul (zSub (affFold d (1, 0) (0, 0) 1 [false, false, true]).1 (zMul (zOfNat d.D) (affFold d (1, 0) (0, 0) 1 [false, false]).1)) (zOfNat num)))
                         (zSub (zOfNat n3) (zMul (zOfNat d.D) (zOfNat n2))) := by
        refine zEq_trans (zAdd_congr (zSub_mul _ _ _) (zSub_mul _ _ _)) ?_
        have hsw (u1 v1 u2 v2 : Z) : zEq (zAdd (zSub u1 v1) (zSub u2 v2)) (zSub (zAdd u1 u2) (zAdd v1 v2)) := by
          dsimp [zEq, zAdd, zSub]; rw [Nat.add_add_add_comm u1.1 v1.2 u2.1 v2.2, Nat.add_add_add_comm u1.2 v1.1 u2.2 v2.1]
        refine zEq_trans (hsw _ _ _ _) (zSub_congr (zEq_symm hn3_eq) ?_)
        refine zEq_trans (zAdd_congr (zMul_assoc (zOfNat d.D) _ _) (zMul_assoc (zOfNat d.D) _ _)) ?_
        exact zEq_trans (zEq_symm (zMul_add (zOfNat d.D) _ _)) (zMul_congr (zEq_refl _) (zEq_symm hn2_eq))
      exact enc_congr hnum_eq (zEq_refl _) hadd
    have hdA0 := enc_scaleInt (12 * (l5 : Int)) hy0_y1
    have hdA1 := enc_scaleInt (12 * (l5 : Int)) hy3_y2
    refine acc_combine hprev hl5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl
      hinv5 hdAd_pos
      (fun A0n Ad ha0 => enc_add_rat ha0 hdA0)
      (fun A1n Ad ha1 => enc_add_rat ha1 hdA1)
      ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · have hc5 := cost_c5 d hv num bar
      refine zEq_trans (zMul_congr (zEq_refl (1, 0)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat l5 _)))
        (zEq_trans (zEq_symm (zMul_assoc _ (zOfNat l5) _))
          (zEq_trans (zMul_congr (zMul_comm _ (zOfNat l5)) (zEq_refl _))
            (zEq_trans (zMul_assoc (zOfNat l5) _ _) (zMul_congr (zEq_refl _) (zMul_ofNat 3 _))))))) ?_
      refine zEq_trans (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl (zOfNat l5)) hc5) ?_)
      refine zEq_trans (zMul_add (zOfNat l5) _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc (zOfNat l5) _ _))
          (zEq_trans (zMul_congr (zMul_comm (zOfNat l5) _) (zEq_refl _))
            (zEq_trans (zMul_assoc _ (zOfNat l5) _) (zMul_congr (zEq_refl _) ?_)))
        refine zEq_trans (scale_cost_toZ l5 _ 36) ?_
        have hz0 (u : Z) : zEq (zMul u (toZ (0 * (l5 : Int)))) (0, 0) :=
          zEq_trans (zMul_congr (zEq_refl u) (zEq_trans (toZ_mul 0 (l5 : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zMul_zero_r u)
        exact zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))
      · exact zEq_trans (zMul_add (zOfNat l5) _ _) (zAdd_congr (scale_cost_dz l5 _ _ 12) (scale_cost_dz l5 _ _ 12))
    · refine zEq_trans (zMul_congr (zMul_ofNat _ _) (zEq_refl _)) (zEq_trans (zMul_ofNat _ _) ?_)
      dsimp [List.length]; rw [Nat.one_mul, assoc2 (num + bar) (d.D ^ 3) d.D, ← Nat.pow_succ]; exact zEq_refl _

private theorem verifyLeaf_sound (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d)
    (Tnum Tden : Nat) (tgt : Int)
    (htgt : zLe (zOfNat (Tnum * S_nat)) (zMul (zOfNat Tden) (toZ tgt)))
    (l0 l1 l2 l3 l4 l5 : Nat) (m0 m1 m2 m3 : Int)
    (hok : verifyLeaf b l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 tgt = true) :
    HasCycleGe d Tnum Tden := by
  dsimp [verifyLeaf] at hok
  cases hsum_eq : Nat.beq (l0 + l1 + l2 + l3 + l4 + l5) 1024 with
  | false => rw [hsum_eq] at hok; exact Bool.noConfusion hok
  | true =>
    rw [hsum_eq] at hok
    have hlSum_eq : l0 + l1 + l2 + l3 + l4 + l5 = 1024 := nat_eq_of_beq _ _ hsum_eq
    let ctx := b.toCtx d hv hbv hin
    obtain ⟨hp0, hp1, hp2, hp3⟩ := enc_p_var b d hv hbv hin
    let p0 : SAa := ⟨b.c0, b.r0, 0, 0, 0, 0⟩
    let p1 : SAa := ⟨b.c1, 0, b.r1, 0, 0, 0⟩
    let p2 : SAa := ⟨b.c2, 0, 0, b.r2, 0, 0⟩
    let p3 : SAa := ⟨b.c3, 0, 0, 0, b.r3, 0⟩
    let s0 := p2.sub p0
    let s1 := p3.sub p1
    have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
    have hs0 : Enc ctx s0 (zSub (zOfNat (d.p1Num true false)) (zOfNat (d.p1Num false false))) (zOfNat d.D) :=
      enc_sub_same hp2 hp0
    have hs1 : Enc ctx s1 (zSub (zOfNat (d.p1Num true true)) (zOfNat (d.p1Num false true))) (zOfNat d.D) :=
      enc_sub_same hp3 hp1
    let st0 := if Nat.beq l0 0 then (true, SAa.pt 0, SAa.pt 0) else
      let (ok, inv) := ((SAa.pt S).sub p2 |>.add p0).invPos
      (ok, (p0.mul inv).scaleInt ((-48) * (l0 : Int)), SAa.pt 0)
    let st1 := if Nat.beq l1 0 then (true, st0.2.1, st0.2.2) else
      let (ok, inv) := ((SAa.pt S).sub p3 |>.add p1).invPos
      (ok, st0.2.1, st0.2.2.add ((p1.mul inv).scaleInt (48 * (l1 : Int))))
    let st2 := if Nat.beq l2 0 then (true, st1.2.1, st1.2.2) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let (ok, inv) := ((SAa.pt S).sub a2).invPos
      let y0 := b2.mul inv
      (ok, st1.2.1.add (y0.scaleInt (24 * (l2 : Int))), st1.2.2.add ((p0.add (s0.mul y0)).scaleInt ((-24) * (l2 : Int))))
    let st3 := if Nat.beq l3 0 then (true, st2.2.1, st2.2.2) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, st2.2.1.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (16 * (l3 : Int))),
           st2.2.2.add ((b2.add (a2.mul y0)).scaleInt ((-16) * (l3 : Int))))
    let st4 := if Nat.beq l4 0 then (true, st3.2.1, st3.2.2) else
      let a2 := s0.mul s1; let b2 := p1.add (s1.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let (ok, inv) := ((SAa.pt S).sub a3).invPos
      let y0 := b3.mul inv
      (ok, st3.2.1.add (y0.scaleInt (16 * (l4 : Int))),
           st3.2.2.add (((b2.sub p0).add ((a2.sub s0).mul y0)).scaleInt (16 * (l4 : Int))))
    let st5 := if Nat.beq l5 0 then (true, st4.2.1, st4.2.2) else
      let a2 := s0.mul s0; let b2 := p0.add (s0.mul p0)
      let a3 := a2.mul s1; let b3 := p1.add (s1.mul b2)
      let a4 := a3.mul s1; let b4 := p1.add (s1.mul b3)
      let (ok, inv) := ((SAa.pt S).sub a4).invPos
      let y0 := b4.mul inv
      (ok, st4.2.1.add ((((SAa.pt S).sub s0).mul y0 |>.sub p0).scaleInt (12 * (l5 : Int))),
           st4.2.2.add (((b3.sub b2).add ((a3.sub a2).mul y0)).scaleInt (12 * (l5 : Int))))
    cases hall : (st0.1 && st1.1 && st2.1 && st3.1 && st4.1 && st5.1) with
    | false =>
      change (if !(st0.1 && st1.1 && st2.1 && st3.1 && st4.1 && st5.1) then false else _) = true at hok
      rw [hall] at hok; exact Bool.noConfusion hok
    | true =>
      change (if !(st0.1 && st1.1 && st2.1 && st3.1 && st4.1 && st5.1) then false else _) = true at hok
      rw [hall] at hok
      have hok_chk : check20 b
          ((60 * (l0 : Int) + 12 * (l1 : Int) + 36 * (l2 : Int) + 44 * (l3 : Int) + 28 * (l4 : Int) + 36 * (l5 : Int)) * SCALE_12L)
          (((-48) * (l0 : Int) + 24 * (l2 : Int) + 16 * (l4 : Int)) * SCALE_12L)
          ((48 * (l1 : Int) + (-24) * (l2 : Int) + (-16) * (l3 : Int)) * SCALE_12L)
          (st5.2.1.divPos (12 * L_SUM)) (st5.2.2.divPos (12 * L_SUM)) m0 m1 m2 m3 tgt = true := hok
      obtain ⟨h01234, hok5⟩ := bool_and_elim hall
      obtain ⟨h0123, hok4⟩ := bool_and_elim h01234
      obtain ⟨h012, hok3⟩ := bool_and_elim h0123
      obtain ⟨h01, hok2⟩ := bool_and_elim h012
      obtain ⟨hok0, hok1⟩ := bool_and_elim h01
      have hacc0 := @leafStage0_sound ctx d hv Tnum Tden p0 p2 hp0 hp2 l0 st0 rfl hok0
      have hacc1 := leafStage1_sound hv hacc0 hp1 hp3 l1 st1 rfl hok1
      have hacc2 := leafStage2_sound hv hacc1 hp0 hp1 hs0 hs1 l2 st2 rfl hok2
      have hacc3 := leafStage3_sound hv hacc2 hp0 hp1 hs0 hs1 l3 st3 rfl hok3
      have hacc4 := leafStage4_sound hv hacc3 hp0 hp1 hs0 hs1 l4 st4 rfl hok4
      have hacc5 := leafStage5_sound hv hacc4 hp0 hp1 hs0 hs1 l5 st5 rfl hok5
      -- Normalize accumulated k12, s012, s112 to match verifyLeaf's kS, s0S, s1S!
      have hdrop0_l (a : Int) : zEq (toZ (0 + a)) (toZ a) :=
        zEq_trans (toZ_add 0 a) (zAdd_zero_l (toZ a))
      have hdrop0_mul (a : Int) (l : Nat) : zEq (toZ (a + 0 * (l : Int))) (toZ a) :=
        zEq_trans (toZ_add a _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (toZ_mul 0 (l : Int)) (by dsimp [zEq, zMul, toZ]; rw [Nat.zero_add, Nat.zero_add]))) (zAdd_zero_r _))
      have hk_norm : zEq (toZ (0 + 60 * (l0 : Int) + 12 * (l1 : Int) + 36 * (l2 : Int) + 44 * (l3 : Int) + 28 * (l4 : Int) + 36 * (l5 : Int)))
                         (toZ (60 * (l0 : Int) + 12 * (l1 : Int) + 36 * (l2 : Int) + 44 * (l3 : Int) + 28 * (l4 : Int) + 36 * (l5 : Int))) := by
        have h1 := hdrop0_l (60 * (l0 : Int))
        have hstep (a b c : Int) (hab : zEq (toZ a) (toZ b)) : zEq (toZ (a + c)) (toZ (b + c)) :=
          zEq_trans (toZ_add a c) (zEq_trans (zAdd_congr hab (zEq_refl _)) (zEq_symm (toZ_add b c)))
        exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ h1))))
      have hs0_norm : zEq (toZ (0 + (-48) * (l0 : Int) + 0 * (l1 : Int) + 24 * (l2 : Int) + 0 * (l3 : Int) + 16 * (l4 : Int) + 0 * (l5 : Int)))
                          (toZ ((-48) * (l0 : Int) + 24 * (l2 : Int) + 16 * (l4 : Int))) := by
        have hstep (a b c : Int) (hab : zEq (toZ a) (toZ b)) : zEq (toZ (a + c)) (toZ (b + c)) :=
          zEq_trans (toZ_add a c) (zEq_trans (zAdd_congr hab (zEq_refl _)) (zEq_symm (toZ_add b c)))
        have h1 := hdrop0_l ((-48) * (l0 : Int))
        have h2 := zEq_trans (hstep _ _ _ h1) (hdrop0_mul _ l1)
        have h3 := hstep _ _ (24 * (l2 : Int)) h2
        have h4 := zEq_trans (hstep _ _ _ h3) (hdrop0_mul _ l3)
        have h5 := hstep _ _ (16 * (l4 : Int)) h4
        exact zEq_trans (hstep _ _ _ h5) (hdrop0_mul _ l5)
      have hs1_norm : zEq (toZ (0 + 0 * (l0 : Int) + 48 * (l1 : Int) + (-24) * (l2 : Int) + (-16) * (l3 : Int) + 0 * (l4 : Int) + 0 * (l5 : Int)))
                          (toZ (48 * (l1 : Int) + (-24) * (l2 : Int) + (-16) * (l3 : Int))) := by
        have hstep (a b c : Int) (hab : zEq (toZ a) (toZ b)) : zEq (toZ (a + c)) (toZ (b + c)) :=
          zEq_trans (toZ_add a c) (zEq_trans (zAdd_congr hab (zEq_refl _)) (zEq_symm (toZ_add b c)))
        have h1 := zEq_trans (hdrop0_mul 0 l0) (zEq_refl (toZ 0))
        have h2 := zEq_trans (hstep _ _ (48 * (l1 : Int)) h1) (hdrop0_l (48 * (l1 : Int)))
        have h3 := hstep _ _ ((-24) * (l2 : Int)) h2
        have h4 := hstep _ _ ((-16) * (l3 : Int)) h3
        have h5 := zEq_trans (hstep _ _ _ h4) (hdrop0_mul _ l4)
        exact zEq_trans (hstep _ _ _ h5) (hdrop0_mul _ l5)
      have hlSum_norm : 0 + l0 + l1 + l2 + l3 + l4 + l5 = 1024 := by
        rw [Nat.zero_add]; exact hlSum_eq
      have hacc_fin := acc_congr_params hlSum_norm hk_norm hs0_norm hs1_norm hacc5
      -- Now derive contradiction from hacc_fin and hok_chk!
      cases hacc_fin with
      | inl hwin => exact hwin
      | inr hacc =>
        obtain ⟨A0n, A1n, Ad, ha0, ha1, hkind⟩ := hacc
        cases hkind with
        | inl hzero => exact False.elim (Nat.noConfusion hzero.1)
        | inr hlt =>
          let k12 := 60 * (l0 : Int) + 12 * (l1 : Int) + 36 * (l2 : Int) + 44 * (l3 : Int) + 28 * (l4 : Int) + 36 * (l5 : Int)
          let s012 := (-48) * (l0 : Int) + 24 * (l2 : Int) + 16 * (l4 : Int)
          let s112 := 48 * (l1 : Int) + (-24) * (l2 : Int) + (-16) * (l3 : Int)
          have h12L_pos : zLt (0, 0) (toZ (12 * L_SUM)) := zLt_ofNat_pos (by decide)
          have ha0_div := enc_divPos (12 * L_SUM) h12L_pos ha0
          have ha1_div := enc_divPos (12 * L_SUM) h12L_pos ha1
          have hchk := check20_sound b d hv hbv hin (k12 * SCALE_12L) (s012 * SCALE_12L) (s112 * SCALE_12L)
            (st5.2.1.divPos (12 * L_SUM)) (st5.2.2.divPos (12 * L_SUM)) A0n A1n (zMul (toZ (12 * L_SUM)) Ad)
            ha0_div ha1_div m0 m1 m2 m3 tgt hok_chk
          -- Multiply hchk by Tden, combine with htgt, cancel S_nat > 0!
          have hTden_nn : zLe (0, 0) (zOfNat Tden) := by dsimp [zLe, zOfNat]; exact Nat.zero_le _
          have hAdD_nn : zLe (0, 0) (zMul Ad (zOfNat d.D)) := zMul_nonneg (zLe_of_zLt ha0.1) (zLe_of_zLt hDpos)
          have h12L_nn : zLe (0, 0) (toZ (12 * L_SUM)) := zLe_of_zLt h12L_pos
          have hL_le : zLe (zMul (zOfNat S_nat) (zMul (zOfNat (Tnum * (12 * 1024))) (zMul Ad (zOfNat d.D))))
                           (zMul (zOfNat Tden) (zMul (zMul (toZ (12 * L_SUM)) Ad) (zMul (zOfNat d.D) (toZ tgt)))) := by
            have h1 := zMul_le_mul_nonneg (zMul_nonneg h12L_nn hAdD_nn) htgt
            refine zLe_congr ?_ ?_ h1
            · have heq : zEq (zMul (zMul (toZ (12 * L_SUM)) (zMul Ad (zOfNat d.D))) (zOfNat (Tnum * S_nat)))
                             (zMul (zOfNat S_nat) (zMul (zOfNat (Tnum * (12 * 1024))) (zMul Ad (zOfNat d.D)))) := by
                have h12L_nat : zEq (toZ (12 * L_SUM)) (zOfNat (12 * 1024)) := rfl
                refine zEq_trans (zMul_congr (zMul_congr h12L_nat (zEq_refl _)) (zEq_refl _)) ?_
                refine zEq_trans (zMul_assoc (zOfNat (12 * 1024)) (zMul Ad (zOfNat d.D)) _) ?_
                refine zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (zMul Ad (zOfNat d.D)) _)) ?_
                refine zEq_trans (zEq_symm (zMul_assoc (zOfNat (12 * 1024)) (zOfNat (Tnum * S_nat)) _)) ?_
                refine zEq_trans (zMul_congr (zMul_ofNat _ _) (zEq_refl _)) ?_
                have hnat : 12 * 1024 * (Tnum * S_nat) = S_nat * (Tnum * (12 * 1024)) := by
                  rw [Nat.mul_comm (12 * 1024) (Tnum * S_nat), assoc2 Tnum S_nat (12 * 1024),
                      Nat.mul_comm S_nat (12 * 1024), ← assoc2 Tnum (12 * 1024) S_nat, Nat.mul_comm _ S_nat]
                rw [hnat]
                exact zEq_trans (zMul_congr (zEq_symm (zMul_ofNat S_nat _)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) _ _)
              exact heq
            · refine zEq_trans (zMul_comm _ (zMul (zOfNat Tden) (toZ tgt))) ?_
              refine zEq_trans (zMul_assoc (zOfNat Tden) (toZ tgt) _) (zMul_congr (zEq_refl _) ?_)
              refine zEq_trans (zMul_comm (toZ tgt) _) ?_
              exact zEq_trans (zMul_assoc (toZ (12 * L_SUM)) (zMul Ad (zOfNat d.D)) (toZ tgt))
                (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc Ad (zOfNat d.D) (toZ tgt)))
                  (zEq_symm (zMul_assoc (toZ (12 * L_SUM)) Ad (zMul (zOfNat d.D) (toZ tgt)))))
          have hR_eq : zEq (zMul (zOfNat Tden)
                              (zAdd (zMul (zMul (toZ (12 * L_SUM)) Ad)
                                      (zAdd (zMul (zOfNat d.D) (toZ (k12 * SCALE_12L)))
                                        (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (s012 * SCALE_12L)))
                                              (zMul (zOfNat (jdZNum d false true))  (toZ (s112 * SCALE_12L))))))
                                    (zMul (zOfNat S_nat)
                                      (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                            (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n)))))
                           (zMul (zOfNat S_nat)
                              (zMul (zOfNat Tden)
                                (zAdd (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ k12))
                                                 (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012))
                                                       (zMul (zOfNat (jdZNum d false true))  (toZ s112)))))
                                      (zAdd (zMul (zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))) A0n)
                                            (zMul (zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true)))  A1n))))) := by
            have hS_split : zEq (zMul (toZ (12 * L_SUM)) (toZ SCALE_12L)) (zOfNat S_nat) := rfl
            have hfac (u : Z) (c : Int) : zEq (zMul u (toZ (c * SCALE_12L))) (zMul (toZ SCALE_12L) (zMul u (toZ c))) :=
              zEq_trans (zMul_congr (zEq_refl u) (zEq_trans (toZ_mul c SCALE_12L) (zMul_comm (toZ c) (toZ SCALE_12L))))
                (zEq_trans (zEq_symm (zMul_assoc u (toZ SCALE_12L) (toZ c))) (zEq_trans (zMul_congr (zMul_comm u (toZ SCALE_12L)) (zEq_refl _)) (zMul_assoc (toZ SCALE_12L) u (toZ c))))
            have hfirst : zEq (zMul (zMul (toZ (12 * L_SUM)) Ad)
                                (zAdd (zMul (zOfNat d.D) (toZ (k12 * SCALE_12L)))
                                  (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ (s012 * SCALE_12L)))
                                        (zMul (zOfNat (jdZNum d false true))  (toZ (s112 * SCALE_12L))))))
                              (zMul (zOfNat S_nat)
                                (zMul Ad (zAdd (zMul (zOfNat d.D) (toZ k12))
                                           (zAdd (zMul (zOfNat (jdZNum d false false)) (toZ s012))
                                                 (zMul (zOfNat (jdZNum d false true))  (toZ s112)))))) := by
              refine zEq_trans (zMul_congr (zEq_refl _) (zAdd_congr (hfac _ k12) (zAdd_congr (hfac _ s012) (hfac _ s112)))) ?_
              refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ SCALE_12L) _ _))) (zEq_symm (zMul_add (toZ SCALE_12L) _ _)))) ?_
              refine zEq_trans (zMul_assoc (toZ (12 * L_SUM)) Ad _) ?_
              refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc Ad (toZ SCALE_12L) _)) (zEq_trans (zMul_congr (zMul_comm Ad (toZ SCALE_12L)) (zEq_refl _)) (zMul_assoc (toZ SCALE_12L) Ad _)))) ?_
              exact zEq_trans (zEq_symm (zMul_assoc (toZ (12 * L_SUM)) (toZ SCALE_12L) _)) (zMul_congr hS_split (zEq_refl _))
            refine zEq_trans (zMul_congr (zEq_refl (zOfNat Tden)) (zEq_trans (zAdd_congr hfirst (zEq_refl _)) (zEq_symm (zMul_add (zOfNat S_nat) _ _)))) ?_
            exact zEq_trans (zEq_symm (zMul_assoc (zOfNat Tden) (zOfNat S_nat) _))
              (zEq_trans (zMul_congr (zMul_comm (zOfNat Tden) (zOfNat S_nat)) (zEq_refl _)) (zMul_assoc (zOfNat S_nat) (zOfNat Tden) _))
          have hcomb := zLe_congr (zEq_refl _) hR_eq (zLe_trans hL_le (zMul_le_mul_nonneg hTden_nn hchk))
          have hge := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < S_nat)) hcomb
          exact False.elim (Nat.not_le_of_lt hlt hge)

/-! ### Box Bisection Cover, Symmetry Pruning & Tree Soundness -/

private theorem zLe_add_r (c : Z) {a b : Z} (h : zLe a b) : zLe (zAdd a c) (zAdd b c) :=
  zLe_add h (zLe_refl c)

private theorem zLt_of_le_of_lt {a b c : Z} (h1 : zLe a b) (h2 : zLt b c) : zLt a c := by
  dsimp [zLe, zLt] at h1 h2 ⊢
  have hm := Nat.add_lt_add_of_le_of_lt h1 h2
  have hL' : (a.1 + b.2) + (b.1 + c.2) = (a.1 + c.2) + (b.2 + b.1) := by
    rw [Nat.add_assoc a.1 b.2 (b.1 + c.2), ← Nat.add_assoc b.2 b.1 c.2, Nat.add_comm (b.2 + b.1) c.2, ← Nat.add_assoc a.1 c.2 (b.2 + b.1)]
  have hR' : (b.1 + a.2) + (c.1 + b.2) = (c.1 + a.2) + (b.2 + b.1) := by
    rw [Nat.add_comm b.1 a.2, Nat.add_assoc a.2 b.1 (c.1 + b.2), Nat.add_comm c.1 b.2, ← Nat.add_assoc b.1 b.2 c.1,
        Nat.add_comm (b.1 + b.2) c.1, ← Nat.add_assoc a.2 c.1 (b.1 + b.2), Nat.add_comm a.2 c.1, Nat.add_comm b.1 b.2]
  rw [hL', hR'] at hm
  exact Nat.lt_of_add_lt_add_right hm

private theorem zLt_of_lt_of_le {a b c : Z} (h1 : zLt a b) (h2 : zLe b c) : zLt a c := by
  dsimp [zLe, zLt] at h1 h2 ⊢
  have hm := Nat.add_lt_add_of_lt_of_le h1 h2
  have hL' : (a.1 + b.2) + (b.1 + c.2) = (a.1 + c.2) + (b.2 + b.1) := by
    rw [Nat.add_assoc a.1 b.2 (b.1 + c.2), ← Nat.add_assoc b.2 b.1 c.2, Nat.add_comm (b.2 + b.1) c.2, ← Nat.add_assoc a.1 c.2 (b.2 + b.1)]
  have hR' : (b.1 + a.2) + (c.1 + b.2) = (c.1 + a.2) + (b.2 + b.1) := by
    rw [Nat.add_comm b.1 a.2, Nat.add_assoc a.2 b.1 (c.1 + b.2), Nat.add_comm c.1 b.2, ← Nat.add_assoc b.1 b.2 c.1,
        Nat.add_comm (b.1 + b.2) c.1, ← Nat.add_assoc a.2 c.1 (b.1 + b.2), Nat.add_comm a.2 c.1, Nat.add_comm b.1 b.2]
  rw [hL', hR'] at hm
  exact Nat.lt_of_add_lt_add_right hm

private theorem interval_split_cover (c r hr : Int) (X D : Z)
    (hr_nn : zLe (0, 0) (toZ r))
    (h2hr : zEq (toZ (2 * hr)) (toZ r))
    (hin : zAbsLe (zSub X (zMul (toZ c) D)) (zMul (toZ r) D)) :
    zLe (0, 0) (toZ hr) ∧
    (zAbsLe (zSub X (zMul (toZ (c - hr)) D)) (zMul (toZ hr) D) ∨
     zAbsLe (zSub X (zMul (toZ (c + hr)) D)) (zMul (toZ hr) D)) := by
  have h2_eq : zEq (toZ r) (zMul (2, 0) (toZ hr)) :=
    zEq_trans (zEq_symm h2hr) (toZ_mul 2 hr)
  have hhr_nn : zLe (0, 0) (toZ hr) :=
    zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 2))
      (zLe_congr (by dsimp [zEq, zMul]) h2_eq hr_nn)
  have hrD_eq : zEq (zMul (toZ r) D) (zAdd (zMul (toZ hr) D) (zMul (toZ hr) D)) := by
    refine zEq_trans (zMul_congr h2_eq (zEq_refl D)) (zEq_trans (zMul_assoc (2, 0) (toZ hr) D) ?_)
    dsimp [zEq, zMul, zAdd]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
  refine ⟨hhr_nn, ?_⟩
  cases Nat.le_total (X.1 + (zMul (toZ c) D).2) ((zMul (toZ c) D).1 + X.2) with
  | inl hle =>
    left
    have hdiff_l : zEq (zSub X (zMul (toZ (c - hr)) D)) (zAdd (zSub X (zMul (toZ c) D)) (zMul (toZ hr) D)) := by
      have hc : zEq (zMul (toZ (c - hr)) D) (zSub (zMul (toZ c) D) (zMul (toZ hr) D)) :=
        zEq_trans (zMul_congr (toZ_sub c hr) (zEq_refl D)) (zSub_mul (toZ c) (toZ hr) D)
      refine zEq_trans (zSub_congr (zEq_refl X) hc) ?_
      dsimp [zEq, zAdd, zSub]
      rw [Nat.add_assoc X.1, Nat.add_assoc (zMul (toZ c) D).2, Nat.add_assoc X.1, Nat.add_assoc X.2,
          ← Nat.add_assoc (zMul (toZ c) D).2, ← Nat.add_assoc X.1]
    constructor
    · have hlo := zLe_congr (zNeg_congr hrD_eq) (zEq_refl _) hin.1
      have hlo2 := zLe_add_r (zMul (toZ hr) D) hlo
      refine zLe_congr ?_ (zEq_symm hdiff_l) hlo2
      dsimp [zEq, zAdd, zNeg]
      rw [Nat.add_assoc, Nat.add_comm _ (zMul (toZ hr) D).1, Nat.add_assoc, Nat.add_comm (zMul (toZ hr) D).2, Nat.add_assoc]
    · have hsub0 : zLe (zSub X (zMul (toZ c) D)) (0, 0) := by
        dsimp [zLe, zSub] at hle ⊢; rw [Nat.zero_add, Nat.add_comm X.2]; exact hle
      have hhi := zLe_add_r (zMul (toZ hr) D) hsub0
      exact zLe_congr (zEq_symm hdiff_l) (zAdd_zero_l _) hhi
  | inr hge =>
    right
    have hdiff_r : zEq (zSub X (zMul (toZ (c + hr)) D)) (zSub (zSub X (zMul (toZ c) D)) (zMul (toZ hr) D)) := by
      have hc : zEq (zMul (toZ (c + hr)) D) (zAdd (zMul (toZ c) D) (zMul (toZ hr) D)) :=
        zEq_trans (zMul_congr (toZ_add c hr) (zEq_refl D)) (zAdd_mul (toZ c) (toZ hr) D)
      refine zEq_trans (zSub_congr (zEq_refl X) hc) ?_
      dsimp [zEq, zAdd, zSub]
      rw [Nat.add_assoc X.1, Nat.add_assoc (zMul (toZ c) D).2, Nat.add_assoc X.1, Nat.add_assoc X.2,
          ← Nat.add_assoc (zMul (toZ c) D).2, ← Nat.add_assoc X.1]
    constructor
    · have hsub0 : zLe (0, 0) (zSub X (zMul (toZ c) D)) := by
        dsimp [zLe, zSub] at hge ⊢; rw [Nat.zero_add, Nat.add_comm X.2]; exact hge
      have hlo := zLe_add_r (zNeg (zMul (toZ hr) D)) hsub0
      refine zLe_congr (zAdd_zero_l _) (zEq_trans (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_symm hdiff_r)) hlo
    · have hhi := zLe_congr (zEq_refl _) hrD_eq hin.2
      have hhi2 := zLe_add_r (zNeg (zMul (toZ hr) D)) hhi
      refine zLe_congr (zEq_trans (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_symm hdiff_r)) ?_ hhi2
      dsimp [zEq, zAdd, zNeg]
      rw [Nat.add_assoc, Nat.add_comm _ (zMul (toZ hr) D).1, Nat.add_assoc, Nat.add_comm (zMul (toZ hr) D).2,
          Nat.add_comm ((zMul (toZ hr) D).2 + (zMul (toZ hr) D).2)]

theorem box_cover_sp0 (b : Box4) (d : JointDist) (hbv : b.valid) (hin : b.inBox d)
    (hr : Int) (h1 : iLe (2 * hr) b.r0 = true) (h2 : iLe b.r0 (2 * hr) = true) :
    let bl := { b with c0 := b.c0 - hr, r0 := hr }
    let br := { b with c0 := b.c0 + hr, r0 := hr }
    bl.valid ∧ br.valid ∧ (bl.inBox d ∨ br.inBox d) := by
  obtain ⟨hnn, hcov⟩ := interval_split_cover b.c0 b.r0 hr _ (zOfNat d.D) hbv.1 (zEq_of_iLe_both h1 h2) hin.1
  refine ⟨⟨hnn, hbv.2.1, hbv.2.2.1, hbv.2.2.2⟩, ⟨hnn, hbv.2.1, hbv.2.2.1, hbv.2.2.2⟩, ?_⟩
  cases hcov with
  | inl hl => exact Or.inl ⟨hl, hin.2.1, hin.2.2.1, hin.2.2.2⟩
  | inr hr' => exact Or.inr ⟨hr', hin.2.1, hin.2.2.1, hin.2.2.2⟩

theorem box_cover_sp1 (b : Box4) (d : JointDist) (hbv : b.valid) (hin : b.inBox d)
    (hr : Int) (h1 : iLe (2 * hr) b.r1 = true) (h2 : iLe b.r1 (2 * hr) = true) :
    let bl := { b with c1 := b.c1 - hr, r1 := hr }
    let br := { b with c1 := b.c1 + hr, r1 := hr }
    bl.valid ∧ br.valid ∧ (bl.inBox d ∨ br.inBox d) := by
  obtain ⟨hnn, hcov⟩ := interval_split_cover b.c1 b.r1 hr _ (zOfNat d.D) hbv.2.1 (zEq_of_iLe_both h1 h2) hin.2.1
  refine ⟨⟨hbv.1, hnn, hbv.2.2.1, hbv.2.2.2⟩, ⟨hbv.1, hnn, hbv.2.2.1, hbv.2.2.2⟩, ?_⟩
  cases hcov with
  | inl hl => exact Or.inl ⟨hin.1, hl, hin.2.2.1, hin.2.2.2⟩
  | inr hr' => exact Or.inr ⟨hin.1, hr', hin.2.2.1, hin.2.2.2⟩

theorem box_cover_sp2 (b : Box4) (d : JointDist) (hbv : b.valid) (hin : b.inBox d)
    (hr : Int) (h1 : iLe (2 * hr) b.r2 = true) (h2 : iLe b.r2 (2 * hr) = true) :
    let bl := { b with c2 := b.c2 - hr, r2 := hr }
    let br := { b with c2 := b.c2 + hr, r2 := hr }
    bl.valid ∧ br.valid ∧ (bl.inBox d ∨ br.inBox d) := by
  obtain ⟨hnn, hcov⟩ := interval_split_cover b.c2 b.r2 hr _ (zOfNat d.D) hbv.2.2.1 (zEq_of_iLe_both h1 h2) hin.2.2.1
  refine ⟨⟨hbv.1, hbv.2.1, hnn, hbv.2.2.2⟩, ⟨hbv.1, hbv.2.1, hnn, hbv.2.2.2⟩, ?_⟩
  cases hcov with
  | inl hl => exact Or.inl ⟨hin.1, hin.2.1, hl, hin.2.2.2⟩
  | inr hr' => exact Or.inr ⟨hin.1, hin.2.1, hr', hin.2.2.2⟩

theorem box_cover_sp3 (b : Box4) (d : JointDist) (hbv : b.valid) (hin : b.inBox d)
    (hr : Int) (h1 : iLe (2 * hr) b.r3 = true) (h2 : iLe b.r3 (2 * hr) = true) :
    let bl := { b with c3 := b.c3 - hr, r3 := hr }
    let br := { b with c3 := b.c3 + hr, r3 := hr }
    bl.valid ∧ br.valid ∧ (bl.inBox d ∨ br.inBox d) := by
  obtain ⟨hnn, hcov⟩ := interval_split_cover b.c3 b.r3 hr _ (zOfNat d.D) hbv.2.2.2 (zEq_of_iLe_both h1 h2) hin.2.2.2
  refine ⟨⟨hbv.1, hbv.2.1, hbv.2.2.1, hnn⟩, ⟨hbv.1, hbv.2.1, hbv.2.2.1, hnn⟩, ?_⟩
  cases hcov with
  | inl hl => exact Or.inl ⟨hin.1, hin.2.1, hin.2.2.1, hl⟩
  | inr hr' => exact Or.inr ⟨hin.1, hin.2.1, hin.2.2.1, hr'⟩

private theorem sym_prune_sound (b : Box4) (d : JointDist) (hv : jdValid d) (hin : b.inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D)
    (hok : (iLt ((b.c1 + b.r1) + (b.c3 + b.r3)) ((b.c0 - b.r0) + (b.c2 - b.r2)) ||
            iLt (2 * S) ((b.c0 - b.r0) + (b.c2 - b.r2) + (b.c1 - b.r1) + (b.c3 - b.r3))) = true) :
    False := by
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have hlo (c r : Int) (p : Nat) (h : zAbsLe (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))) (zMul (toZ r) (zOfNat d.D))) :
      zLe (zMul (toZ (c - r)) (zOfNat d.D)) (zOfNat (S_nat * p)) := by
    have h1 := zLe_add_r (zMul (toZ c) (zOfNat d.D)) h.1
    refine zLe_congr (zEq_symm ?_) (zAdd_sub_cancel _ _) h1
    refine zEq_trans (zMul_congr (toZ_sub c r) (zEq_refl _)) (zEq_trans (zSub_mul (toZ c) (toZ r) _) ?_)
    exact zEq_trans (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))) (zAdd_comm _ _)
  have hhi (c r : Int) (p : Nat) (h : zAbsLe (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))) (zMul (toZ r) (zOfNat d.D))) :
      zLe (zOfNat (S_nat * p)) (zMul (toZ (c + r)) (zOfNat d.D)) := by
    have h1 := zLe_add_r (zMul (toZ c) (zOfNat d.D)) h.2
    refine zLe_congr (zAdd_sub_cancel _ _) ?_ h1
    exact zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zAdd_mul (toZ c) (toZ r) _)) (zMul_congr (zEq_symm (toZ_add c r)) (zEq_refl _)))
  have hlo0 := hlo b.c0 b.r0 (d.p1Num false false) hin.1
  have hlo1 := hlo b.c1 b.r1 (d.p1Num false true)  hin.2.1
  have hlo2 := hlo b.c2 b.r2 (d.p1Num true  false) hin.2.2.1
  have hlo3 := hlo b.c3 b.r3 (d.p1Num true  true)  hin.2.2.2
  have hhi1 := hhi b.c1 b.r1 (d.p1Num false true)  hin.2.1
  have hhi3 := hhi b.c3 b.r3 (d.p1Num true  true)  hin.2.2.2
  have hS0_lo : zLe (zMul (toZ ((b.c0 - b.r0) + (b.c2 - b.r2))) (zOfNat d.D)) (zOfNat (S_nat * jdS0 d)) := by
    refine zLe_congr (zEq_symm (zEq_trans (zMul_congr (toZ_add _ _) (zEq_refl _)) (zAdd_mul _ _ _))) ?_ (zLe_add hlo0 hlo2)
    dsimp [jdS0]; rw [Nat.mul_add]; exact zEq_refl _
  cases hcase : iLt ((b.c1 + b.r1) + (b.c3 + b.r3)) ((b.c0 - b.r0) + (b.c2 - b.r2)) with
  | true =>
    have hlt := zLt_of_iLt _ _ hcase
    have hltD := zLt_congr (zMul_comm (zOfNat d.D) _) (zMul_comm (zOfNat d.D) _) (zMul_lt_mul_pos hDpos hlt)
    have hS1_hi : zLe (zOfNat (S_nat * jdS1 d)) (zMul (toZ ((b.c1 + b.r1) + (b.c3 + b.r3))) (zOfNat d.D)) := by
      refine zLe_congr ?_ (zEq_symm (zEq_trans (zMul_congr (toZ_add _ _) (zEq_refl _)) (zAdd_mul _ _ _))) (zLe_add hhi1 hhi3)
      dsimp [jdS1]; rw [Nat.mul_add]; exact zEq_refl _
    have hS01 : zLe (zOfNat (S_nat * jdS0 d)) (zOfNat (S_nat * jdS1 d)) := by
      dsimp [zLe, zOfNat]; exact Nat.mul_le_mul_left S_nat hs01
    have h2 : zLt (zOfNat (S_nat * jdS1 d)) (zOfNat (S_nat * jdS0 d)) :=
      zLt_of_lt_of_le (zLt_of_le_of_lt hS1_hi hltD) hS0_lo
    exact Nat.not_le_of_lt h2 hS01
  | false =>
    rw [hcase] at hok; dsimp [or] at hok
    have hlt := zLt_of_iLt _ _ hok
    have hltD := zLt_congr (zMul_comm (zOfNat d.D) _) (zMul_comm (zOfNat d.D) _) (zMul_lt_mul_pos hDpos hlt)
    have hS1_lo : zLe (zMul (toZ ((b.c1 - b.r1) + (b.c3 - b.r3))) (zOfNat d.D)) (zOfNat (S_nat * jdS1 d)) := by
      refine zLe_congr (zEq_symm (zEq_trans (zMul_congr (toZ_add _ _) (zEq_refl _)) (zAdd_mul _ _ _))) ?_ (zLe_add hlo1 hlo3)
      dsimp [jdS1]; rw [Nat.mul_add]; exact zEq_refl _
    have hAll_lo : zLe (zMul (toZ ((b.c0 - b.r0) + (b.c2 - b.r2) + (b.c1 - b.r1) + (b.c3 - b.r3))) (zOfNat d.D))
                       (zOfNat (S_nat * (jdS0 d + jdS1 d))) := by
      have hsum_add := zLe_add hS0_lo hS1_lo
      refine zLe_congr (zEq_symm ?_) ?_ hsum_add
      · refine zEq_trans (zMul_congr ?_ (zEq_refl _)) (zAdd_mul _ _ _)
        refine zEq_trans (toZ_add _ _) (zEq_trans (zAdd_congr (toZ_add _ _) (zEq_refl _)) ?_)
        exact zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_symm (toZ_add _ _)))
      · dsimp [zEq, zAdd, zOfNat]; rw [Nat.mul_add]
    have h2SD : zEq (zMul (toZ (2 * S)) (zOfNat d.D)) (zOfNat (S_nat * (2 * d.D))) := by
      have h2S : zEq (toZ (2 * S)) (zOfNat (2 * S_nat)) := rfl
      refine zEq_trans (zMul_congr h2S (zEq_refl _)) (zEq_trans (zMul_ofNat _ _) ?_)
      rw [Nat.mul_comm 2 S_nat, assoc2 S_nat 2 d.D]; exact zEq_refl _
    have hlt' := zLt_congr h2SD (zEq_refl _) hltD
    have hbad : zLt (zOfNat (S_nat * (2 * d.D))) (zOfNat (S_nat * (jdS0 d + jdS1 d))) :=
      zLt_of_lt_of_le hlt' hAll_lo
    have hle_sum : zLe (zOfNat (S_nat * (jdS0 d + jdS1 d))) (zOfNat (S_nat * (2 * d.D))) := by
      dsimp [zLe, zOfNat]; exact Nat.mul_le_mul_left S_nat hsum
    exact Nat.not_le_of_lt hbad hle_sum

theorem rootBox_valid : rootBox.valid :=
  ⟨by dsimp [rootBox, zLe, toZ]; exact Nat.zero_le _,
   by dsimp [rootBox, zLe, toZ]; exact Nat.zero_le _,
   by dsimp [rootBox, zLe, toZ]; exact Nat.zero_le _,
   by dsimp [rootBox, zLe, toZ]; exact Nat.zero_le _⟩

theorem rootBox_inBox (d : JointDist) (hv : jdValid d) : rootBox.inBox d := by
  have haxis (q x : Bool) :
      zAbsLe (zSub (zOfNat (S_nat * d.p1Num q x)) (zMul (toZ 614400) (zOfNat d.D))) (zMul (toZ 614400) (zOfNat d.D)) := by
    have hp : d.p1Num q x ≤ d.D := jd_p1_le_D d hv q x
    have h2 : S_nat * d.p1Num q x ≤ 2 * (614400 * d.D) := by
      have hS : S_nat = 2 * 614400 := rfl
      rw [hS, ← assoc2 2 614400 d.D]
      exact Nat.mul_le_mul_left (2 * 614400) hp
    constructor
    · dsimp [zLe, zSub, zNeg, zMul, toZ, zOfNat]; rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.zero_add, Nat.zero_add]; exact Nat.le_add_left _ _
    · dsimp [zLe, zSub, zMul, toZ, zOfNat]
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, ← Nat.two_mul]
      exact h2
  exact ⟨haxis false false, haxis false true, haxis true false, haxis true true⟩

theorem verifyTree_sound (t : CertTree) (b : Box4) (d : JointDist) (hv : jdValid d)
    (hbv : b.valid) (hin : b.inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D)
    (Tnum Tden : Nat) (tgt : Int)
    (htgt : zLe (zOfNat (Tnum * S_nat)) (zMul (zOfNat Tden) (toZ tgt)))
    (hok : verifyTree b t tgt = true) :
    HasCycleGe d Tnum Tden := by
  induction t generalizing b with
  | sym => exact False.elim (sym_prune_sound b d hv hin hs01 hsum hok)
  | lf l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 =>
    exact verifyLeaf_sound b d hv hbv hin Tnum Tden tgt htgt l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 hok
  | lf01 m00 m01 m02 m03 m10 m11 m12 m13 =>
    exact verifyLeaf01_sound b d hv hbv hin Tnum Tden tgt htgt m00 m01 m02 m03 m10 m11 m12 m13 hok
  | sp dim l r ihl ihr =>
    dsimp [verifyTree] at hok
    cases dim with
    | zero =>
      cases hguard : (iLe (2 * Int.tdiv b.r0 2) b.r0 && iLe b.r0 (2 * Int.tdiv b.r0 2)) with
      | false => rw [hguard] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hguard] at hok
        obtain ⟨hg1, hg2⟩ := bool_and_elim hguard
        obtain ⟨hokl, hokr⟩ := bool_and_elim hok
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 b d hbv hin (Int.tdiv b.r0 2) hg1 hg2
        cases hcov with
        | inl hinl => exact ihl _ hvl hinl hokl
        | inr hinr => exact ihr _ hvr hinr hokr
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hguard : (iLe (2 * Int.tdiv b.r1 2) b.r1 && iLe b.r1 (2 * Int.tdiv b.r1 2)) with
        | false => rw [hguard] at hok; exact Bool.noConfusion hok
        | true =>
          rw [hguard] at hok
          obtain ⟨hg1, hg2⟩ := bool_and_elim hguard
          obtain ⟨hokl, hokr⟩ := bool_and_elim hok
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 b d hbv hin (Int.tdiv b.r1 2) hg1 hg2
          cases hcov with
          | inl hinl => exact ihl _ hvl hinl hokl
          | inr hinr => exact ihr _ hvr hinr hokr
      | succ d2 =>
        cases d2 with
        | zero =>
          cases hguard : (iLe (2 * Int.tdiv b.r2 2) b.r2 && iLe b.r2 (2 * Int.tdiv b.r2 2)) with
          | false => rw [hguard] at hok; exact Bool.noConfusion hok
          | true =>
            rw [hguard] at hok
            obtain ⟨hg1, hg2⟩ := bool_and_elim hguard
            obtain ⟨hokl, hokr⟩ := bool_and_elim hok
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 b d hbv hin (Int.tdiv b.r2 2) hg1 hg2
            cases hcov with
            | inl hinl => exact ihl _ hvl hinl hokl
            | inr hinr => exact ihr _ hvr hinr hokr
        | succ _ =>
          cases hguard : (iLe (2 * Int.tdiv b.r3 2) b.r3 && iLe b.r3 (2 * Int.tdiv b.r3 2)) with
          | false => rw [hguard] at hok; exact Bool.noConfusion hok
          | true =>
            rw [hguard] at hok
            obtain ⟨hg1, hg2⟩ := bool_and_elim hguard
            obtain ⟨hokl, hokr⟩ := bool_and_elim hok
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 b d hbv hin (Int.tdiv b.r3 2) hg1 hg2
            cases hcov with
            | inl hinl => exact ihl _ hvl hinl hokl
            | inr hinr => exact ihr _ hvr hinr hokr

theorem verifyTree_global_sound (t : CertTree) (Tnum Tden : Nat) (tgt : Int)
    (htgt : zLe (zOfNat (Tnum * S_nat)) (zMul (zOfNat Tden) (toZ tgt)))
    (hok : verifyTree rootBox t tgt = true) :
    ∀ d : JointDist, jdValid d → HasCycleGe d Tnum Tden :=
  reduce_to_fundamental_domain Tnum Tden fun d hv hs01 hsum =>
    verifyTree_sound t rootBox d hv rootBox_valid (rootBox_inBox d hv) hs01 hsum Tnum Tden tgt htgt hok

end Track1RandomLowerBound
