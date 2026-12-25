import Track1RandomPareto
import Track1RandomLowerBound

/-!
# Track 1 · Tier 3 Exact Global Lower Bound Engine: `W_obliv* ≥ 2√3 - 1` (0 Axioms)

Mechanically establishes the **exact irrational global lower bound**
`W_obliv* ≥ 2√3 - 1 ≈ 2.4641016151377544...` over ALL Tier 3 randomized 2-state
Moore controllers (`Track1RandomPareto.JointDist`) in pure `Nat`/`Int` arithmetic
with **ZERO axioms** on both Lean 4.16.0 and Lean 4.33.1 (no `Real`, no `sqrt`,
no `Mathlib`, no `native_decide`, no `propext`, no `Classical.choice`).

## Pure `Nat` Exact Statement
For every valid `d : JointDist`, there exists a cycle `seq ∈ Σ₆` and exact rational
invariant belief `(num, bar)` (`IsInvCycle d seq num bar`) such that:
```
  12 * (den * den) ≤ (cost + den) * (cost + den)
```
where `den = seq.length * (num + bar) * d.D ^ seq.length` and
`cost = (jdCycleWalk d (lastBit seq) seq num bar).2.2`.
Since `cost, den ≥ 0`, this is algebraically identical to `cost / den ≥ 2√3 - 1`.

## Two-Stage Proof Architecture
1. **Part A — Exact Local `ℤ[√3]` 4-Quadrant Polynomial SOS on `B_loc`** (`r = 1/128`):
   Around the unique equalizer `p* = (0, (3-√3)/2, 1-1/√3, (3-√3)/2)` on the
   fundamental domain, the 4 zero-bias cycle combinations
   - `F_A = (1/4)C_0 + (1/4)C_1 + (1/2)C_{01}` (`W1 ≥ 0, W2 ≤ 0`)
   - `F_B = (1/4)C_1 + (3/4)C_{001}` (`W1 ≥ 0, W2 ≥ 0`)
   - `F_C = (1/4)C_0 + (3/4)C_{011}` (`W1 ≤ 0, W2 ≤ 0`)
   - `F_D = C_{0011}` (`W1 ≤ 0, W2 ≥ 0`)
   have exact cleared numerators `N_i(W0, W1, W2, WT) ∈ ℤ[√3][W0, W1, W2, WT]`
   whose constant and linear-`WT` terms vanish identically, factoring as
   `N_i = W0·R_{i,0} + (s1·W1)·R_{i,1} + (s2·W2)·R_{i,2} + WT²·R_{i,T}`
   with every residual `R_{i,k} > 0` strictly on `B_loc` (77%–99.5% margin).
2. **Part B — 2nd-Order Taylor Model (`Tm2`) + 1st-Order AA Exterior Verifier**:
   On `[0, 1]^4 \ B_loc`, exact integer 2nd-order Taylor Models (`Tm2`, scale
   `S2 = 16·S = 19,660,800`, separable diagonal-quadratic bound `loSep`) plus
   fast 1st-order AA leaves certify `W_obliv(d) ≥ 3027889 / 1228800 > 2√3 - 1`.
-/

set_option autoImplicit false

namespace Track1ExactLowerBound

open Track1RandomPareto
open Track1RandomLowerBound

/-! ## Section 1: Exact `2√3 - 1` Statement, Rational Bridge & `ℤ₂ × ℤ₂` Symmetry Reduction -/

/-- Exact rational exterior target `3027889 / 1228800 = 2.4641023763... > 2√3 - 1`. -/
def EXACT_TNUM : Nat := 3027889
def EXACT_TDEN : Nat := 1228800
def EXACT_TGT  : Int := 3027889

/-- Exact irrational cycle lower bound `cost / den ≥ 2√3 - 1`, stated purely in `Nat`:
    `12 · den² ≤ (cost + den)²` (algebraically equivalent since `cost, den ≥ 0`). -/
def CycleCostGe2Sqrt3Sub1 (d : JointDist) (seq : List Bool) (num bar : Nat) : Prop :=
  let den := seq.length * (num + bar) * d.D ^ seq.length
  let cost := (jdCycleWalk d (lastBit seq) seq num bar).2.2
  12 * (den * den) ≤ (cost + den) * (cost + den)

/-- Existence of a cycle in `Σ₆` and exact invariant belief with stationary cost `≥ 2√3 - 1`. -/
def HasCycleGe2Sqrt3Sub1 (d : JointDist) : Prop :=
  ∃ seq, seq ∈ sig6 ∧ ∃ num bar, IsInvCycle d seq num bar ∧ CycleCostGe2Sqrt3Sub1 d seq num bar

/-- Any rational lower bound `Tnum / Tden` with `12·Tden² ≤ (Tnum + Tden)²` implies `≥ 2√3 - 1`. -/
theorem cycleCostGe2Sqrt3Sub1_of_rat (d : JointDist) (seq : List Bool) (num bar Tnum Tden : Nat)
    (hTden : 0 < Tden)
    (hrat : 12 * (Tden * Tden) ≤ (Tnum + Tden) * (Tnum + Tden))
    (hcost : CycleCostGe d seq num bar Tnum Tden) :
    CycleCostGe2Sqrt3Sub1 d seq num bar := by
  dsimp [CycleCostGe] at hcost
  dsimp [CycleCostGe2Sqrt3Sub1]
  let den := seq.length * (num + bar) * d.D ^ seq.length
  let cost := (jdCycleWalk d (lastBit seq) seq num bar).2.2
  have hstep1 : (Tnum + Tden) * den ≤ Tden * (cost + den) := by
    rw [dist2 Tnum Tden den, Nat.mul_add Tden cost den]
    exact Nat.add_le_add_right hcost (Tden * den)
  have hsq : ((Tnum + Tden) * den) * ((Tnum + Tden) * den) ≤
             (Tden * (cost + den)) * (Tden * (cost + den)) :=
    Nat.mul_le_mul hstep1 hstep1
  have hL : ((Tnum + Tden) * den) * ((Tnum + Tden) * den) =
            ((Tnum + Tden) * (Tnum + Tden)) * (den * den) := by
    rw [assoc2 (Tnum + Tden) den ((Tnum + Tden) * den),
        ← assoc2 den (Tnum + Tden) den, Nat.mul_comm den (Tnum + Tden),
        assoc2 (Tnum + Tden) den den, ← assoc2 (Tnum + Tden) (Tnum + Tden) (den * den)]
  have hR : (Tden * (cost + den)) * (Tden * (cost + den)) =
            (Tden * Tden) * ((cost + den) * (cost + den)) := by
    rw [assoc2 Tden (cost + den) (Tden * (cost + den)),
        ← assoc2 (cost + den) Tden (cost + den), Nat.mul_comm (cost + den) Tden,
        assoc2 Tden (cost + den) (cost + den), ← assoc2 Tden Tden ((cost + den) * (cost + den))]
  rw [hL, hR] at hsq
  have hmul : (Tden * Tden) * (12 * (den * den)) ≤ (Tden * Tden) * ((cost + den) * (cost + den)) := by
    have h1 : (12 * (Tden * Tden)) * (den * den) ≤ ((Tnum + Tden) * (Tnum + Tden)) * (den * den) :=
      Nat.mul_le_mul_right (den * den) hrat
    have h2 : (Tden * Tden) * (12 * (den * den)) = (12 * (Tden * Tden)) * (den * den) := by
      rw [← assoc2 (Tden * Tden) 12 (den * den), Nat.mul_comm (Tden * Tden) 12]
    rw [h2]
    exact Nat.le_trans h1 hsq
  exact le_of_mul_le_mul_l (mul_pos2 hTden hTden) hmul

/-- Lifting `HasCycleGe d EXACT_TNUM EXACT_TDEN` (`3027889 / 1228800`) to `HasCycleGe2Sqrt3Sub1 d`. -/
theorem hasCycleGe2Sqrt3Sub1_of_exact_rat (d : JointDist)
    (h : HasCycleGe d EXACT_TNUM EXACT_TDEN) : HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨seq, hmem, num, bar, hinv, hcost⟩ := h
  exact ⟨seq, hmem, num, bar, hinv,
    cycleCostGe2Sqrt3Sub1_of_rat d seq num bar EXACT_TNUM EXACT_TDEN (by decide) (by decide) hcost⟩

private theorem cycle_rotate_inv_exact (d : JointDist) (hv : jdValid d) (x : Bool) (xs : List Bool)
    (hxs : xs ≠ []) (num bar : Nat)
    (hinv : IsInvCycle d (x :: xs) num bar)
    (hcost : CycleCostGe2Sqrt3Sub1 d (x :: xs) num bar) :
    IsInvCycle d (xs ++ [x]) (jdNextNum d x num bar) (jdNextBar d x num bar) ∧
    CycleCostGe2Sqrt3Sub1 d (xs ++ [x]) (jdNextNum d x num bar) (jdNextBar d x num bar) := by
  let den0 := (x :: xs).length * (num + bar) * d.D ^ (x :: xs).length
  let cost0 := (jdCycleWalk d (lastBit (x :: xs)) (x :: xs) num bar).2.2
  have hrefl : CycleCostGe d (x :: xs) num bar cost0 den0 := by
    dsimp [CycleCostGe, den0, cost0]; rw [Nat.mul_comm]; exact Nat.le_refl _
  obtain ⟨hinv', hge'⟩ := cycle_rotate_inv d hv x xs hxs num bar cost0 den0 hinv hrefl
  have hden0_pos : 0 < den0 := by
    dsimp [den0, List.length]
    exact mul_pos2 (mul_pos2 (Nat.succ_pos _) hinv.1) (pow_pos2 hv.1 _)
  exact ⟨hinv', cycleCostGe2Sqrt3Sub1_of_rat d (xs ++ [x]) _ _ cost0 den0 hden0_pos hcost hge'⟩

private theorem hasCycleGe2Sqrt3Sub1_of_flipState (d : JointDist) (hv : jdValid d)
    (h : HasCycleGe2Sqrt3Sub1 (jdFlipState d)) : HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨seq, hmem, num, bar, hinv, hcost⟩ := h
  refine ⟨seq, hmem, bar, num, ?_, ?_⟩
  · have hbar := inv_bar_of_inv (jdFlipState d) (flipState_valid d hv) seq num bar hinv
    dsimp [IsInvCycle] at hinv ⊢
    rw [Nat.add_comm bar num]
    refine ⟨hinv.1, ?_⟩
    have hfl := flipState_cycleWalk d (lastBit seq) seq num bar
    rw [hfl] at hbar
    exact hbar
  · dsimp [CycleCostGe2Sqrt3Sub1] at hcost ⊢
    rw [Nat.add_comm bar num]
    have hfl := flipState_cycleWalk d (lastBit seq) seq num bar
    rw [hfl] at hcost
    exact hcost

private theorem hasCycleGe2Sqrt3Sub1_of_flipInput (d : JointDist) (hv : jdValid d)
    (h : HasCycleGe2Sqrt3Sub1 (jdFlipInput d)) : HasCycleGe2Sqrt3Sub1 d := by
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
      IsInvCycle d (s.map (!·)) num bar ∧ CycleCostGe2Sqrt3Sub1 d (s.map (!·)) num bar := by
    rw [hs] at hinv hcost
    have hlb : lastBit (s.map (!·)) = !(lastBit s) := lastBit_map_not s hne
    have hinv' : IsInvCycle d (s.map (!·)) num bar := by
      dsimp [IsInvCycle] at hinv ⊢
      rw [flipInput_cycleWalk] at hinv
      rw [hlb, len_map2]; exact hinv
    have hcost' : CycleCostGe2Sqrt3Sub1 d (s.map (!·)) num bar := by
      dsimp [CycleCostGe2Sqrt3Sub1] at hcost ⊢
      rw [flipInput_cycleWalk] at hcost
      rw [hlb, len_map2]; exact hcost
    exact ⟨hinv', hcost'⟩
  rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hi, hc⟩ := liftMap [false] (fun h => by cases h) rfl
    exact ⟨[true], List.Mem.tail _ (List.Mem.head _), num, bar, hi, hc⟩
  · obtain ⟨hi, hc⟩ := liftMap [true] (fun h => by cases h) rfl
    exact ⟨[false], List.Mem.head _, num, bar, hi, hc⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv_exact d hv true [false] (fun h => by cases h) num bar hi hc
    exact ⟨[false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, _, hi1, hc1⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, false, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv_exact d hv true [true, false] (fun h => by cases h) num bar hi hc
    obtain ⟨hi2, hc2⟩ := cycle_rotate_inv_exact d hv true [false, true] (fun h => by cases h) _ _ hi1 hc1
    exact ⟨[false, true, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, _, hi2, hc2⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, true, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv_exact d hv true [false, false] (fun h => by cases h) num bar hi hc
    exact ⟨[false, false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, _, hi1, hc1⟩
  · obtain ⟨hi, hc⟩ := liftMap [false, false, true, true] (fun h => by cases h) rfl
    obtain ⟨hi1, hc1⟩ := cycle_rotate_inv_exact d hv true [true, false, false] (fun h => by cases h) num bar hi hc
    obtain ⟨hi2, hc2⟩ := cycle_rotate_inv_exact d hv true [false, false, true] (fun h => by cases h) _ _ hi1 hc1
    exact ⟨[false, false, true, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), _, _, hi2, hc2⟩

/-- Exact 4× Symmetry Reduction for the irrational bound `2√3 - 1`. -/
theorem reduce_exact_to_fundamental_domain
    (hfund : ∀ d : JointDist, jdValid d → jdS0 d ≤ jdS1 d → jdS0 d + jdS1 d ≤ 2 * d.D → HasCycleGe2Sqrt3Sub1 d) :
    ∀ d : JointDist, jdValid d → HasCycleGe2Sqrt3Sub1 d := by
  intro d hv
  suffices hhalf : ∀ d' : JointDist, jdValid d' → jdS0 d' + jdS1 d' ≤ 2 * d'.D → HasCycleGe2Sqrt3Sub1 d' by
    cases Nat.le_total (jdS0 d + jdS1 d) (2 * d.D) with
    | inl hle => exact hhalf d hv hle
    | inr hge =>
      apply hasCycleGe2Sqrt3Sub1_of_flipState d hv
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
    apply hasCycleGe2Sqrt3Sub1_of_flipInput d' hv'
    obtain ⟨h0, h1⟩ := flipInput_s0_s1 d'
    exact hfund (jdFlipInput d') (flipInput_valid d' hv') (by rw [h0, h1]; exact hge)
      (by rw [h0, h1, Nat.add_comm]; exact hsum')

/-! ## Section 2: Reusable `Z` Linear Identities, Fréchet–Hoeffding Coupling & `F_A..F_D` -/

private theorem zEq_add_sub_cancel_pairs (A B X : Z) : zEq (zAdd (zSub A X) (zAdd B X)) (zAdd A B) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_add_add_comm A.1 X.2 B.1 X.1, Nat.add_add_add_comm A.2 X.1 B.2 X.2,
      Nat.add_comm X.2 X.1, Nat.add_assoc (A.1 + B.1), Nat.add_comm (X.1 + X.2) (A.2 + B.2)]

private theorem zEq_sub_sub_same (A B X : Z) : zEq (zSub (zSub A X) (zSub B X)) (zSub A B) := by
  dsimp [zEq, zSub]
  rw [Nat.add_add_add_comm A.1 X.2 B.2 X.1, Nat.add_add_add_comm A.2 X.1 B.1 X.2,
      Nat.add_comm X.2 X.1, Nat.add_assoc (A.1 + B.2), Nat.add_comm (X.1 + X.2) (A.2 + B.1)]

private theorem zEq_sub_add_same_r (U V X : Z) : zEq (zSub (zAdd U X) (zAdd V X)) (zSub U V) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_add_add_comm U.1 X.1 V.2 X.2, Nat.add_add_add_comm U.2 X.2 V.1 X.1,
      Nat.add_comm X.2 X.1, Nat.add_assoc (U.1 + V.2), Nat.add_comm (X.1 + X.2) (U.2 + V.1)]

private theorem zEq_sub_add_same_m (u v w : Z) : zEq (zSub (zAdd u v) (zAdd v w)) (zSub u w) :=
  zEq_trans (zSub_congr (zEq_refl _) (zAdd_comm v w)) (zEq_sub_add_same_r u w v)

private theorem zEq_add_add_sub_cancel (A L X : Z) : zEq (zAdd (zAdd A L) (zSub X L)) (zAdd A X) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_add_add_comm A.1 L.1 X.1 L.2, Nat.add_add_add_comm A.2 L.2 X.2 L.1,
      Nat.add_comm L.2 L.1, Nat.add_assoc (A.1 + X.1), Nat.add_comm (L.1 + L.2) (A.2 + X.2)]

private theorem zEq_add_sub_sub_cancel (A H X : Z) : zEq (zAdd (zSub A H) (zSub H X)) (zSub A X) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_comm H.1 X.2, Nat.add_comm H.2 X.1,
      Nat.add_add_add_comm A.1 H.2 X.2 H.1, Nat.add_add_add_comm A.2 H.1 X.1 H.2,
      Nat.add_comm H.2 H.1, Nat.add_assoc (A.1 + X.2), Nat.add_comm (H.1 + H.2) (A.2 + X.1)]

private theorem zEq_add_neg_add_cancel (a b : Z) : zEq (zAdd (zNeg (zAdd a b)) b) (zNeg a) := by
  dsimp [zEq, zAdd, zNeg]
  rw [Nat.add_assoc a.2 b.2 b.1, Nat.add_assoc a.2 (b.2 + b.1) a.1, Nat.add_comm (b.2 + b.1) a.1,
      Nat.add_comm b.2 b.1, ← Nat.add_assoc a.1 b.1 b.2]

private theorem zEq_sub_add_self (p q : Z) : zEq (zSub p (zAdd p q)) (zNeg q) := by
  dsimp [zEq, zSub, zAdd, zNeg]
  rw [← Nat.add_assoc p.1 p.2 q.2, Nat.add_comm p.1 p.2, Nat.add_assoc (p.2 + p.1) q.2 q.1,
      Nat.add_comm (p.2 + p.1) (q.2 + q.1), Nat.add_assoc q.2 q.1 (p.2 + p.1),
      Nat.add_comm q.1 (p.2 + p.1), Nat.add_assoc p.2 p.1 q.1]

private theorem zEq_add_add_sub_pair (U V : Z) : zEq (zAdd (zAdd U V) (zSub U V)) (zAdd U U) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_add_add_comm U.1 V.1 U.1 V.2, Nat.add_add_add_comm U.2 V.2 U.2 V.1,
      Nat.add_comm V.2 V.1, Nat.add_assoc (U.1 + U.1), Nat.add_comm (V.1 + V.2) (U.2 + U.2)]

private theorem zEq_sub_add_rearr (A X Y : Z) : zEq (zSub (zAdd A Y) X) (zSub A (zSub X Y)) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_assoc A.1 Y.1 X.2, Nat.add_comm Y.1 X.2,
      Nat.add_assoc A.2 Y.2 X.1, Nat.add_comm Y.2 X.1]

private theorem zEq_sub_add_assoc (a b c : Z) : zEq (zSub a (zAdd b c)) (zSub (zSub a b) c) := by
  dsimp [zEq, zSub, zAdd]
  rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_assoc a.2 b.1 c.1]

private theorem zEq_sub_sub_to_sub_add (A B C : Z) : zEq (zSub A (zSub B C)) (zSub (zAdd A C) B) :=
  zEq_symm (zEq_sub_add_rearr A B C)

private theorem zEq_add_sub_sub (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zSub (zAdd a c) (zAdd b d)) := by
  dsimp [zEq, zAdd, zSub]
  rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_add_add_comm a.2 b.1 c.2 d.1]

private theorem zEq_sub_sub_eq (a b c d : Z) : zEq (zSub (zSub a b) (zSub c d)) (zSub (zAdd a d) (zAdd b c)) := by
  dsimp [zEq, zAdd, zSub]
  have h1 : a.1 + b.2 + (c.2 + d.1) = a.1 + d.1 + (b.2 + c.2) := by
    rw [Nat.add_comm c.2 d.1, Nat.add_add_add_comm]
  have h2 : a.2 + b.1 + (c.1 + d.2) = a.2 + d.2 + (b.1 + c.1) := by
    rw [Nat.add_comm c.1 d.2, Nat.add_add_add_comm]
  rw [h1, h2]

private theorem zEq_add_sub_swap (a b c d : Z) : zEq (zAdd (zSub a b) (zSub c d)) (zAdd (zSub a d) (zSub c b)) := by
  dsimp [zEq, zAdd, zSub]
  have h1 : a.1 + b.2 + (c.1 + d.2) = a.1 + d.2 + (c.1 + b.2) := by
    rw [Nat.add_add_add_comm a.1 b.2 c.1 d.2, Nat.add_comm b.2 d.2, ← Nat.add_add_add_comm a.1 d.2 c.1 b.2]
  have h2 : a.2 + b.1 + (c.2 + d.1) = a.2 + d.1 + (c.2 + b.1) := by
    rw [Nat.add_add_add_comm a.2 b.1 c.2 d.1, Nat.add_comm b.1 d.1, ← Nat.add_add_add_comm a.2 d.1 c.2 b.1]
  rw [h1, h2]

private theorem zEq_sub_add_add (a b c d : Z) : zEq (zSub (zAdd a b) (zAdd c d)) (zSub (zSub a d) (zSub c b)) := by
  dsimp [zEq, zAdd, zSub]
  have h1 : a.1 + b.1 + (c.2 + d.2) = a.1 + d.2 + (c.2 + b.1) := by
    rw [Nat.add_comm c.2 d.2, Nat.add_add_add_comm a.1 b.1 d.2 c.2, Nat.add_comm b.1 c.2]
  have h2 : a.2 + b.2 + (c.1 + d.1) = a.2 + d.1 + (c.1 + b.2) := by
    rw [Nat.add_comm c.1 d.1, Nat.add_add_add_comm a.2 b.2 d.1 c.1, Nat.add_comm b.2 c.1]
  rw [h1, h2]

private theorem zAbsLe_sub_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    zAbsLe (zSub (zOfNat a) (zOfNat b)) (zOfNat c) := by
  dsimp [zAbsLe, zLe, zNeg, zSub, zOfNat]
  rw [Nat.zero_add, Nat.zero_add]
  exact ⟨Nat.le_trans hb (Nat.le_add_left c a), Nat.le_trans ha (Nat.le_add_right c b)⟩

private theorem zAbsLe_sub_self_nat (a c : Nat) :
    zAbsLe (zSub (zOfNat a) (zOfNat a)) (zOfNat c) := by
  dsimp [zAbsLe, zLe, zNeg, zSub, zOfNat]
  rw [Nat.zero_add, Nat.zero_add]
  exact ⟨Nat.le_add_right a c, Nat.le_add_left a c⟩

/-- Single-list Fréchet–Hoeffding bound: for any mixture of pure Moore tables,
    `|z_{1,x} - z_{0,x}| ≤ p_{0,x} + p_{1,x}` and `|z_{1,x} - z_{0,x}| ≤ (1-p_{0,x}) + (1-p_{1,x})`. -/
private theorem dz_abs_le_sums (x : Bool) : ∀ (ts : List (Nat × PureMooreTable)),
    zAbsLe (zSub (zOfNat (jdZSum true x ts)) (zOfNat (jdZSum false x ts)))
           (zOfNat (JointDist.p1Sum false x ts + JointDist.p1Sum true x ts)) ∧
    zAbsLe (zSub (zOfNat (jdZSum true x ts)) (zOfNat (jdZSum false x ts)))
           (zOfNat (JointDist.p0Sum false x ts + JointDist.p0Sum true x ts))
  | [] => ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  | (w, t) :: ts => by
    obtain ⟨ih1, ih0⟩ := dz_abs_le_sums x ts
    dsimp [jdZSum, JointDist.p1Sum, JointDist.p0Sum]
    have hle_if (b : Bool) : (if b then w else 0) ≤ w := by
      cases b with
      | false => exact Nat.zero_le w
      | true => exact Nat.le_refl w
    have hstep :
        zAbsLe (zSub (zOfNat (if routeIsZero (t.read (t.upd true x)) then w else 0))
                     (zOfNat (if routeIsZero (t.read (t.upd false x)) then w else 0)))
               (zOfNat ((if t.upd false x then w else 0) + (if t.upd true x then w else 0))) ∧
        zAbsLe (zSub (zOfNat (if routeIsZero (t.read (t.upd true x)) then w else 0))
                     (zOfNat (if routeIsZero (t.read (t.upd false x)) then w else 0)))
               (zOfNat ((if t.upd false x then 0 else w) + (if t.upd true x then 0 else w))) := by
      cases h0 : t.upd false x <;> cases h1 : t.upd true x
      · exact ⟨zAbsLe_sub_self_nat _ _, zAbsLe_sub_self_nat _ _⟩
      · exact ⟨zAbsLe_sub_of_le (by show _ ≤ 0 + w; rw [Nat.zero_add]; exact hle_if _) (by show _ ≤ 0 + w; rw [Nat.zero_add]; exact hle_if _),
               zAbsLe_sub_of_le (by show _ ≤ w + 0; exact hle_if _) (by show _ ≤ w + 0; exact hle_if _)⟩
      · exact ⟨zAbsLe_sub_of_le (by show _ ≤ w + 0; exact hle_if _) (by show _ ≤ w + 0; exact hle_if _),
               zAbsLe_sub_of_le (by show _ ≤ 0 + w; rw [Nat.zero_add]; exact hle_if _) (by show _ ≤ 0 + w; rw [Nat.zero_add]; exact hle_if _)⟩
      · exact ⟨zAbsLe_sub_self_nat _ _, zAbsLe_sub_self_nat _ _⟩
    have hsplit (a b c e : Nat) :
        zEq (zAdd (zSub (zOfNat a) (zOfNat b)) (zSub (zOfNat c) (zOfNat e)))
            (zSub (zOfNat (a + c)) (zOfNat (b + e))) := by
      dsimp [zEq, zAdd, zSub, zOfNat]
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    have hsum_add (a b c e : Nat) :
        zEq (zAdd (zOfNat (a + b)) (zOfNat (c + e))) (zOfNat ((a + c) + (b + e))) := by
      dsimp [zEq, zAdd, zOfNat]; rw [Nat.add_add_add_comm]
    exact ⟨zAbsLe_congr (hsplit _ _ _ _) (hsum_add _ _ _ _) (zAbsLe_add hstep.1 ih1),
           zAbsLe_congr (hsplit _ _ _ _) (hsum_add _ _ _ _) (zAbsLe_add hstep.2 ih0)⟩

theorem jd_dz_abs_le_p1 (d : JointDist) (x : Bool) :
    zAbsLe (zSub (zOfNat (jdZNum d true x)) (zOfNat (jdZNum d false x)))
           (zOfNat (d.p1Num false x + d.p1Num true x)) :=
  (dz_abs_le_sums x d.tables).1

theorem jd_dz_abs_le_p0 (d : JointDist) (hv : jdValid d) (x : Bool) :
    zAbsLe (zSub (zOfNat (jdZNum d true x)) (zOfNat (jdZNum d false x)))
           (zSub (zMul (2, 0) (zOfNat d.D)) (zOfNat (d.p1Num false x + d.p1Num true x))) := by
  have h := (dz_abs_le_sums x d.tables).2
  have heq : zEq (zOfNat (d.p0Num false x + d.p0Num true x))
                 (zSub (zMul (2, 0) (zOfNat d.D)) (zOfNat (d.p1Num false x + d.p1Num true x))) := by
    have h0 := jd_p0_add_p1 d hv false x
    have h1 := jd_p0_add_p1 d hv true x
    dsimp [zEq, zSub, zMul, zOfNat]
    rw [Nat.zero_mul, Nat.zero_add, Nat.two_mul, Nat.add_add_add_comm, h0, h1]
  exact zAbsLe_congr (zEq_refl _) heq h

/-- Exact algebraic shorthand for a `JointDist` in `Z`. -/
def jdP0 (d : JointDist) : Z := zOfNat (d.p1Num false false)
def jdP1 (d : JointDist) : Z := zOfNat (d.p1Num false true)
def jdP2 (d : JointDist) : Z := zOfNat (d.p1Num true false)
def jdP3 (d : JointDist) : Z := zOfNat (d.p1Num true true)
def jdD  (d : JointDist) : Z := zOfNat d.D
def jdSl0 (d : JointDist) : Z := zSub (jdP2 d) (jdP0 d)
def jdSl1 (d : JointDist) : Z := zSub (jdP3 d) (jdP1 d)
def jdDz0 (d : JointDist) : Z := zSub (zOfNat (jdZNum d true false)) (zOfNat (jdZNum d false false))
def jdDz1 (d : JointDist) : Z := zSub (zOfNat (jdZNum d true true))  (zOfNat (jdZNum d false true))
def jdZ00 (d : JointDist) : Z := zOfNat (jdZNum d false false)
def jdZ01 (d : JointDist) : Z := zOfNat (jdZNum d false true)

-- Primitive cycle denominators:
def cycDen0 (d : JointDist) : Z := zSub (jdD d) (jdSl0 d)
def cycDen1 (d : JointDist) : Z := zSub (jdD d) (jdSl1 d)
def cycDen2 (d : JointDist) : Z := zSub (zMul (jdD d) (jdD d)) (zMul (jdSl0 d) (jdSl1 d))
def cycDen3 (d : JointDist) : Z :=
  zSub (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdSl1 d))
def cycDen4 (d : JointDist) : Z :=
  zSub (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (jdSl0 d) (zMul (jdSl1 d) (jdSl1 d)))
def cycDen5 (d : JointDist) : Z :=
  zSub (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)))
       (zMul (zMul (jdSl0 d) (jdSl0 d)) (zMul (jdSl1 d) (jdSl1 d)))

-- Exact numerators of `a0_i, a1_i` and common denominators `Den_i` for `F_A, F_B, F_C, F_D`:
def numY01 (d : JointDist) : Z := zAdd (zMul (jdD d) (jdP1 d)) (zMul (jdSl1 d) (jdP0 d))
def numZ01 (d : JointDist) : Z := zAdd (zMul (jdD d) (jdP0 d)) (zMul (jdSl0 d) (jdP1 d))
def denA   (d : JointDist) : Z := zMul (cycDen0 d) (zMul (cycDen1 d) (cycDen2 d))
def numA0A (d : JointDist) : Z :=
  zMul (cycDen1 d) (zSub (zMul (numY01 d) (cycDen0 d)) (zMul (jdP0 d) (cycDen2 d)))
def numA1A (d : JointDist) : Z :=
  zMul (cycDen0 d) (zSub (zMul (jdP1 d) (cycDen2 d)) (zMul (numZ01 d) (cycDen1 d)))

def b2B    (d : JointDist) : Z := zMul (jdP0 d) (zAdd (jdD d) (jdSl0 d))
def numYB  (d : JointDist) : Z := zAdd (zMul (zMul (jdD d) (jdD d)) (jdP1 d)) (zMul (jdSl1 d) (b2B d))
def numZB  (d : JointDist) : Z := zAdd (zMul (jdD d) (b2B d)) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdP1 d))
def denB   (d : JointDist) : Z := zMul (jdD d) (zMul (cycDen1 d) (cycDen3 d))
def numA0B (d : JointDist) : Z :=
  zMul (cycDen1 d) (zSub (zMul (cycDen0 d) (numYB d)) (zMul (jdP0 d) (cycDen3 d)))
def numA1B (d : JointDist) : Z :=
  zMul (jdD d) (zSub (zMul (jdP1 d) (cycDen3 d)) (zMul (numZB d) (cycDen1 d)))

def numYC  (d : JointDist) : Z := zAdd (zMul (zMul (jdD d) (jdD d)) (jdP1 d)) (zMul (jdSl1 d) (numY01 d))
def numZC  (d : JointDist) : Z := zSub (zMul (jdP1 d) (cycDen0 d)) (zMul (jdP0 d) (cycDen1 d))
def denC   (d : JointDist) : Z := zMul (cycDen0 d) (cycDen4 d)
def numA0C (d : JointDist) : Z := zSub (zMul (numYC d) (cycDen0 d)) (zMul (jdP0 d) (cycDen4 d))
def numA1C (d : JointDist) : Z := zMul (jdD d) (zMul (numZC d) (cycDen0 d))

def numYD  (d : JointDist) : Z :=
  zAdd (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdP1 d)) (zMul (jdSl1 d) (numYB d))
def numZD  (d : JointDist) : Z :=
  zSub (zMul (jdP1 d) (zSub (zMul (jdD d) (jdD d)) (zMul (jdSl0 d) (jdSl0 d))))
       (zMul (b2B d) (cycDen1 d))
def denD   (d : JointDist) : Z := zMul (jdD d) (cycDen5 d)
def numA0D (d : JointDist) : Z := zSub (zMul (cycDen0 d) (numYD d)) (zMul (jdP0 d) (cycDen5 d))
def numA1D (d : JointDist) : Z := zMul (zMul (jdD d) (jdD d)) (numZD d)

-- Small `Z` ring helpers for clean algebraic cancellation proofs:
private theorem zAdd_swap4 (a b c e : Z) :
    zEq (zAdd (zAdd a b) (zAdd c e)) (zAdd (zAdd a c) (zAdd b e)) := by
  dsimp [zEq, zAdd]
  rw [Nat.add_add_add_comm a.1 b.1 c.1 e.1, Nat.add_add_add_comm a.2 b.2 c.2 e.2]

private theorem zMul_one_r (x : Z) : zEq (zMul x (1, 0)) x :=
  zEq_trans (zMul_comm x (1, 0)) (zMul_one_l x)

private theorem zMul_zero_l (x : Z) : zEq (zMul (0, 0) x) (0, 0) :=
  zEq_trans (zMul_comm (0, 0) x) (zMul_zero_r x)

private theorem zMul_swap_mid (a b c : Z) : zEq (zMul a (zMul b c)) (zMul b (zMul a c)) :=
  zEq_trans (zEq_symm (zMul_assoc a b c))
    (zEq_trans (zMul_congr (zMul_comm a b) (zEq_refl c)) (zMul_assoc b a c))

private theorem zSub_eq_add_neg (a b : Z) : zEq (zSub a b) (zAdd a (zNeg b)) := rfl

private theorem zNeg_add (a b : Z) : zEq (zNeg (zAdd a b)) (zAdd (zNeg a) (zNeg b)) := rfl

private theorem zSub_add_cancel_r (a b : Z) : zEq (zSub (zAdd a b) b) a :=
  zEq_trans (zSub_congr (zAdd_comm a b) (zEq_refl b)) (zSub_add_cancel_l b a)

private theorem zPow_D2 (d : JointDist) : zEq (zOfNat (d.D ^ 2)) (zMul (jdD d) (jdD d)) := by
  have hp : d.D ^ 2 = d.D * d.D := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hp]; exact zEq_symm (zMul_ofNat d.D d.D)

private theorem zPow_D3 (d : JointDist) : zEq (zOfNat (d.D ^ 3)) (zMul (jdD d) (zMul (jdD d) (jdD d))) := by
  have hp : d.D ^ 3 = d.D * (d.D * d.D) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm]
  rw [hp]
  exact zEq_trans (zEq_symm (zMul_ofNat d.D (d.D * d.D)))
    (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat d.D d.D)))

private theorem zPow_D4 (d : JointDist) :
    zEq (zOfNat (d.D ^ 4)) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))) := by
  have hp : d.D ^ 4 = (d.D * d.D) * (d.D * d.D) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, assoc2]
  rw [hp]
  exact zEq_trans (zEq_symm (zMul_ofNat (d.D * d.D) (d.D * d.D)))
    (zMul_congr (zEq_symm (zMul_ofNat d.D d.D)) (zEq_symm (zMul_ofNat d.D d.D)))

/-- Exact stationary cycle evaluation helper: given `seq ∈ Σ₆` and positivity of its
    affine denominator `D^L - a`, constructs `num, bar` with `IsInvCycle d seq num bar`
    and exact `Z` identities for `num`, `num + bar`. -/
private theorem inv_cycle_from_den (d : JointDist) (hv : jdValid d) (seq : List Bool)
    (denZ : Z) (hden_pos : zLt (0, 0) denZ)
    (hden_eq : zEq (zSub (zOfNat (d.D ^ seq.length)) (affFold d (1, 0) (0, 0) 1 seq).1) denZ) :
    let w0 := jdCycleWalk d (lastBit seq) seq 0 1
    let w1 := jdCycleWalk d (lastBit seq) seq 1 0
    IsInvCycle d seq w0.1 w1.2.1 ∧
    zEq (zOfNat w0.1) (affFold d (1, 0) (0, 0) 1 seq).2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) denZ := by
  dsimp only
  obtain ⟨hw0, hwsum⟩ := walk_aff_den d hv seq
  have hsum_eq : zEq (zOfNat ((jdCycleWalk d (lastBit seq) seq 0 1).1 +
                              (jdCycleWalk d (lastBit seq) seq 1 0).2.1)) denZ :=
    zEq_trans hwsum hden_eq
  have hpos : 0 < (jdCycleWalk d (lastBit seq) seq 0 1).1 + (jdCycleWalk d (lastBit seq) seq 1 0).2.1 :=
    nat_pos_of_zLt_zero (zLt_congr (zEq_refl _) (zEq_symm hsum_eq) hden_pos)
  exact ⟨isInv_of_walk01 d hv seq hpos, hw0, hsum_eq⟩

/-! ### Exact Single-Cycle Stationary Cost Identities (Cycles 0..5) -/

private theorem inv_c0_cost (d : JointDist) (hv : jdValid d) (h0 : zLt (0, 0) (cycDen0 d)) :
    let w0 := jdCycleWalk d false [false] 0 1
    let w1 := jdCycleWalk d false [false] 1 0
    IsInvCycle d [false] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen0 d) ∧
    zEq (zOfNat (12 * (jdCycleWalk d false [false] w0.1 w1.2.1).2.2))
        (zAdd (zMul (cycDen0 d) (zAdd (zMul (jdD d) (toZ 60)) (zMul (jdZ00 d) (toZ (-48)))))
              (zMul (jdDz0 d) (zMul (toZ (-48)) (jdP0 d)))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [false]).1 (jdSl0 d) := by
    dsimp [affFold, jdSl0, jdP2, jdP0]; exact zMul_one_r _
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [false]).2.1 (jdP0 d) := by
    dsimp [affFold, jdP0]
    exact zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)
  have hden : zEq (zSub (zOfNat (d.D ^ [false].length)) (affFold d (1, 0) (0, 0) 1 [false]).1) (cycDen0 d) := by
    dsimp [List.length, cycDen0, jdD]
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact zSub_congr (zEq_refl _) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [false] (cycDen0 d) h0 hden
  have hnum' : zEq (zOfNat (jdCycleWalk d false [false] 0 1).1) (jdP0 d) := zEq_trans hnum haff_b
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c0 d hv (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1
  exact zEq_trans hc (zAdd_congr (zMul_congr hN (zEq_refl _)) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) hnum')))

private theorem inv_c1_cost (d : JointDist) (hv : jdValid d) (h1 : zLt (0, 0) (cycDen1 d)) :
    let w0 := jdCycleWalk d true [true] 0 1
    let w1 := jdCycleWalk d true [true] 1 0
    IsInvCycle d [true] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen1 d) ∧
    zEq (zOfNat (12 * (jdCycleWalk d true [true] w0.1 w1.2.1).2.2))
        (zAdd (zMul (cycDen1 d) (zAdd (zMul (jdD d) (toZ 12)) (zMul (jdZ01 d) (toZ 48))))
              (zMul (jdDz1 d) (zMul (toZ 48) (jdP1 d)))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [true]).1 (jdSl1 d) := by
    dsimp [affFold, jdSl1, jdP3, jdP1]; exact zMul_one_r _
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [true]).2.1 (jdP1 d) := by
    dsimp [affFold, jdP1]
    exact zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)
  have hden : zEq (zSub (zOfNat (d.D ^ [true].length)) (affFold d (1, 0) (0, 0) 1 [true]).1) (cycDen1 d) := by
    dsimp [List.length, cycDen1, jdD]
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact zSub_congr (zEq_refl _) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [true] (cycDen1 d) h1 hden
  have hnum' : zEq (zOfNat (jdCycleWalk d true [true] 0 1).1) (jdP1 d) := zEq_trans hnum haff_b
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c1 d hv (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1
  exact zEq_trans hc (zAdd_congr (zMul_congr hN (zEq_refl _)) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) hnum')))

private theorem inv_c2_cost (d : JointDist) (hv : jdValid d) (h2 : zLt (0, 0) (cycDen2 d)) :
    let w0 := jdCycleWalk d true [false, true] 0 1
    let w1 := jdCycleWalk d true [false, true] 1 0
    IsInvCycle d [false, true] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen2 d) ∧
    zEq (zOfNat (6 * (jdCycleWalk d true [false, true] w0.1 w1.2.1).2.2))
        (zMul (jdD d)
          (zAdd (zMul (cycDen2 d) (zAdd (zMul (jdD d) (toZ 36))
                                   (zAdd (zMul (jdZ00 d) (toZ 24)) (zMul (jdZ01 d) (toZ (-24))))))
                (zAdd (zMul (jdDz0 d) (zMul (toZ 24) (numY01 d)))
                      (zMul (jdDz1 d) (zMul (toZ (-24)) (numZ01 d)))))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [false, true]).1 (zMul (jdSl0 d) (jdSl1 d)) := by
    dsimp [affFold, jdSl0, jdSl1, jdP0, jdP1, jdP2, jdP3]
    exact zEq_trans (zMul_congr (zEq_refl _) (zMul_one_r _)) (zMul_comm _ _)
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [false, true]).2.1 (numY01 d) := by
    dsimp [affFold, numY01, jdD, jdP0, jdP1, jdSl1, jdP3]
    rw [Nat.one_mul]
    exact zAdd_congr (zMul_comm _ _)
      (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)))
  have hden : zEq (zSub (zOfNat (d.D ^ [false, true].length)) (affFold d (1, 0) (0, 0) 1 [false, true]).1) (cycDen2 d) := by
    dsimp [List.length, cycDen2]
    exact zSub_congr (zPow_D2 d) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [false, true] (cycDen2 d) h2 hden
  have hnum' : zEq (zOfNat (jdCycleWalk d true [false, true] 0 1).1) (numY01 d) := zEq_trans hnum haff_b
  -- Exact algebraic cancellation: n1 = P0*(D^2 - S0*S1) + S0*(D*P1 + S1*P0) = D * (D*P0 + S0*P1) = D * numZ01!
  let num := (jdCycleWalk d true [false, true] 0 1).1
  let bar := (jdCycleWalk d true [false, true] 1 0).2.1
  have hn1 : zEq (zOfNat (jdNextNum d false num bar)) (zMul (jdD d) (numZ01 d)) := by
    have hstep := jdNextNum_Z d false num bar
    have h1 := zEq_trans hstep (zAdd_congr (zMul_congr (zEq_refl _) hN) (zMul_congr (zEq_refl _) hnum'))
    -- P0*(D*D - S0*S1) + S0*(D*P1 + S1*P0) = D*(D*P0 + S0*P1)
    have hL : zEq (zMul (jdP0 d) (cycDen2 d))
                  (zSub (zMul (jdD d) (zMul (jdD d) (jdP0 d))) (zMul (jdP0 d) (zMul (jdSl0 d) (jdSl1 d)))) :=
      zEq_trans (zMul_sub (jdP0 d) _ _)
        (zSub_congr (zEq_trans (zMul_comm (jdP0 d) _) (zMul_assoc (jdD d) (jdD d) (jdP0 d))) (zEq_refl _))
    have hR : zEq (zMul (jdSl0 d) (numY01 d))
                  (zAdd (zMul (jdD d) (zMul (jdSl0 d) (jdP1 d))) (zMul (jdP0 d) (zMul (jdSl0 d) (jdSl1 d)))) := by
      refine zEq_trans (zMul_add (jdSl0 d) _ _) (zAdd_congr ?_ ?_)
      · exact zMul_swap_mid (jdSl0 d) (jdD d) (jdP1 d)
      · exact zEq_trans (zEq_symm (zMul_assoc (jdSl0 d) (jdSl1 d) (jdP0 d))) (zMul_comm _ (jdP0 d))
    refine zEq_trans h1 (zEq_trans (zAdd_congr hL hR) ?_)
    exact zEq_trans (zEq_add_sub_cancel_pairs _ _ _) (zEq_symm (zMul_add (jdD d) _ _))
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c2 d hv num bar
  refine zEq_trans hc ?_
  have h1 : zEq (zMul (zMul (zOfNat (num + bar)) (jdD d))
                      (zAdd (zMul (jdD d) (toZ 36)) (zAdd (zMul (jdZ00 d) (toZ 24)) (zMul (jdZ01 d) (toZ (-24))))))
                (zMul (jdD d) (zMul (cycDen2 d)
                      (zAdd (zMul (jdD d) (toZ 36)) (zAdd (zMul (jdZ00 d) (toZ 24)) (zMul (jdZ01 d) (toZ (-24))))))) :=
    zEq_trans (zMul_congr (zEq_trans (zMul_congr hN (zEq_refl _)) (zMul_comm _ _)) (zEq_refl _)) (zMul_assoc _ _ _)
  have h2 : zEq (zMul (jdDz0 d) (zMul (toZ 24) (zMul (jdD d) (zOfNat num))))
                (zMul (jdD d) (zMul (jdDz0 d) (zMul (toZ 24) (numY01 d)))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) hnum')) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  have h3 : zEq (zMul (jdDz1 d) (zMul (toZ (-24)) (zOfNat (jdNextNum d false num bar))))
                (zMul (jdD d) (zMul (jdDz1 d) (zMul (toZ (-24)) (numZ01 d)))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hn1) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  exact zEq_trans (zAdd_congr h1 (zAdd_congr h2 h3))
    (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (jdD d) _ _))) (zEq_symm (zMul_add (jdD d) _ _)))

private theorem zAdd_sub_cancel_pairs (A B X : Z) : zEq (zAdd (zSub A X) (zAdd B X)) (zAdd A B) :=
  zEq_add_sub_cancel_pairs A B X

private theorem inv_c3_cost (d : JointDist) (hv : jdValid d) (h3 : zLt (0, 0) (cycDen3 d)) :
    let w0 := jdCycleWalk d true [false, false, true] 0 1
    let w1 := jdCycleWalk d true [false, false, true] 1 0
    IsInvCycle d [false, false, true] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen3 d) ∧
    zEq (zOfNat (4 * (jdCycleWalk d true [false, false, true] w0.1 w1.2.1).2.2))
        (zMul (jdD d)
          (zAdd (zMul (zMul (jdD d) (cycDen3 d)) (zAdd (zMul (jdD d) (toZ 44)) (zMul (jdZ01 d) (toZ (-16)))))
                (zAdd (zMul (jdDz0 d) (zMul (toZ 16) (zSub (zMul (cycDen0 d) (numYB d)) (zMul (jdP0 d) (cycDen3 d)))))
                      (zMul (jdDz1 d) (zMul (toZ (-16)) (zMul (jdD d) (numZB d))))))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [false, false, true]).1 (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdSl1 d)) := by
    dsimp [affFold, jdSl0, jdSl1, jdP0, jdP1, jdP2, jdP3]
    exact zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _))) (zMul_comm _ _)
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [false, false, true]).2.1 (numYB d) := by
    dsimp [affFold, numYB, b2B, jdD, jdP0, jdP1, jdSl0, jdSl1, jdP2, jdP3]
    rw [Nat.one_mul]
    have hD2 : zEq (zOfNat (d.D * d.D)) (zMul (jdD d) (jdD d)) := zEq_symm (zMul_ofNat d.D d.D)
    have hb2 : zEq (zAdd (zMul (jdP0 d) (jdD d)) (zMul (jdSl0 d) (zAdd (zMul (jdP0 d) (1, 0)) (zMul (jdSl0 d) (0, 0)))))
                   (b2B d) := by
      refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)))) ?_
      exact zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_add (jdP0 d) (jdD d) (jdSl0 d)))
    exact zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hD2) (zMul_comm _ _)) (zMul_congr (zEq_refl _) hb2)
  have hden : zEq (zSub (zOfNat (d.D ^ [false, false, true].length)) (affFold d (1, 0) (0, 0) 1 [false, false, true]).1) (cycDen3 d) := by
    dsimp [List.length, cycDen3]
    exact zSub_congr (zPow_D3 d) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [false, false, true] (cycDen3 d) h3 hden
  let num := (jdCycleWalk d true [false, false, true] 0 1).1
  let bar := (jdCycleWalk d true [false, false, true] 1 0).2.1
  have hnum' : zEq (zOfNat num) (numYB d) := zEq_trans hnum haff_b
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d false n1 b1
  have hn1 : zEq (zOfNat n1) (zAdd (zMul (jdP0 d) (cycDen3 d)) (zMul (jdSl0 d) (numYB d))) :=
    zEq_trans (jdNextNum_Z d false num bar) (zAdd_congr (zMul_congr (zEq_refl _) hN) (zMul_congr (zEq_refl _) hnum'))
  have hdz0_term : zEq (zSub (zMul (zOfNat (d.D ^ 2)) (zOfNat num)) (zMul (jdD d) (zOfNat n1)))
                       (zMul (jdD d) (zSub (zMul (cycDen0 d) (numYB d)) (zMul (jdP0 d) (cycDen3 d)))) := by
    have h1 : zEq (zMul (zOfNat (d.D ^ 2)) (zOfNat num)) (zMul (jdD d) (zMul (jdD d) (numYB d))) :=
      zEq_trans (zMul_congr (zPow_D2 d) hnum') (zMul_assoc _ _ _)
    refine zEq_trans (zSub_congr h1 (zMul_congr (zEq_refl _) hn1)) (zEq_trans (zEq_symm (zMul_sub (jdD d) _ _)) (zMul_congr (zEq_refl _) ?_))
    -- D*numYB - (P0*cycDen3 + S0*numYB) = (D - S0)*numYB - P0*cycDen3
    have hsub_add (a b c : Z) : zEq (zSub a (zAdd b c)) (zSub (zSub a c) b) := by
      dsimp [zEq, zSub, zAdd]
      rw [Nat.add_assoc a.1 c.2 b.2, Nat.add_comm c.2 b.2, Nat.add_assoc a.2 c.1 b.1, Nat.add_comm c.1 b.1]
    exact zEq_trans (hsub_add _ _ _) (zSub_congr (zEq_symm (zSub_mul (jdD d) (jdSl0 d) (numYB d))) (zEq_refl _))
  -- Exact D^2 cancellation for n2: n2 = D^2 * (D*b2B + S0^2*P1) = D^2 * numZB!
  have hn2 : zEq (zOfNat n2) (zMul (jdD d) (zMul (jdD d) (numZB d))) := by
    have hstep := jdNextNum_Z d false n1 b1
    have hsum1 : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
    rw [hsum1] at hstep
    have hDN : zEq (zOfNat (d.D * (num + bar))) (zMul (jdD d) (cycDen3 d)) :=
      zEq_trans (zEq_symm (zMul_ofNat d.D (num + bar))) (zMul_congr (zEq_refl _) hN)
    have h2_1 : zEq (zOfNat n2)
                    (zAdd (zMul (b2B d) (cycDen3 d)) (zMul (zMul (jdSl0 d) (jdSl0 d)) (numYB d))) := by
      refine zEq_trans hstep (zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) hDN) (zMul_congr (zEq_refl _) hn1)) ?_)
      refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_add (jdSl0 d) _ _)) (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr ?_ (zEq_symm (zMul_assoc _ _ _))))
      have ha : zEq (zMul (jdP0 d) (zMul (jdD d) (cycDen3 d))) (zMul (zMul (jdP0 d) (jdD d)) (cycDen3 d)) :=
        zEq_symm (zMul_assoc _ _ _)
      have hb : zEq (zMul (jdSl0 d) (zMul (jdP0 d) (cycDen3 d))) (zMul (zMul (jdP0 d) (jdSl0 d)) (cycDen3 d)) :=
        zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_comm _ _) (zEq_refl _))
      exact zEq_trans (zAdd_congr ha hb) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (zEq_symm (zMul_add _ _ _)) (zEq_refl _)))
    -- b2B*(D^3 - S0^2*S1) + S0^2*(D^2*P1 + S1*b2B) = D^2*(D*b2B + S0^2*P1)!
    have hL : zEq (zMul (b2B d) (cycDen3 d))
                  (zSub (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (b2B d)))
                        (zMul (b2B d) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdSl1 d)))) := by
      refine zEq_trans (zMul_sub (b2B d) _ _) (zSub_congr ?_ (zEq_refl _))
      refine zEq_trans (zMul_comm (b2B d) _) ?_
      refine zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) ?_
      exact zMul_assoc (zMul (jdD d) (jdD d)) (jdD d) (b2B d)
    have hR : zEq (zMul (zMul (jdSl0 d) (jdSl0 d)) (numYB d))
                  (zAdd (zMul (zMul (jdD d) (jdD d)) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdP1 d)))
                        (zMul (b2B d) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdSl1 d)))) := by
      refine zEq_trans (zMul_add (zMul (jdSl0 d) (jdSl0 d)) _ _) (zAdd_congr ?_ ?_)
      · exact zMul_swap_mid _ (zMul (jdD d) (jdD d)) (jdP1 d)
      · exact zEq_trans (zEq_symm (zMul_assoc _ (jdSl1 d) (b2B d))) (zMul_comm _ (b2B d))
    refine zEq_trans h2_1 (zEq_trans (zAdd_congr hL hR) (zEq_trans (zAdd_sub_cancel_pairs _ _ _) ?_))
    exact zEq_trans (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)) (zMul_assoc (jdD d) (jdD d) (numZB d))
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c3 d hv num bar
  refine zEq_trans hc ?_
  have hND2 : zEq (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2)))
                  (zMul (jdD d) (zMul (jdD d) (cycDen3 d))) :=
    zEq_trans (zMul_congr hN (zPow_D2 d))
      (zEq_trans (zMul_comm _ _) (zMul_assoc (jdD d) (jdD d) (cycDen3 d)))
  have h1 : zEq (zMul (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2)))
                      (zAdd (zMul (jdD d) (toZ 44)) (zMul (jdZ01 d) (toZ (-16)))))
                (zMul (jdD d) (zMul (zMul (jdD d) (cycDen3 d))
                      (zAdd (zMul (jdD d) (toZ 44)) (zMul (jdZ01 d) (toZ (-16)))))) :=
    zEq_trans (zMul_congr hND2 (zEq_refl _)) (zMul_assoc (jdD d) (zMul (jdD d) (cycDen3 d)) _)
  have h2 : zEq (zMul (jdDz0 d) (zMul (toZ 16) (zSub (zMul (zOfNat (d.D ^ 2)) (zOfNat num)) (zMul (jdD d) (zOfNat n1)))))
                (zMul (jdD d) (zMul (jdDz0 d) (zMul (toZ 16) (zSub (zMul (cycDen0 d) (numYB d)) (zMul (jdP0 d) (cycDen3 d)))))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hdz0_term) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  have h3 : zEq (zMul (jdDz1 d) (zMul (toZ (-16)) (zOfNat n2)))
                (zMul (jdD d) (zMul (jdDz1 d) (zMul (toZ (-16)) (zMul (jdD d) (numZB d))))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hn2) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  exact zEq_trans (zAdd_congr h1 (zAdd_congr h2 h3))
    (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (jdD d) _ _))) (zEq_symm (zMul_add (jdD d) _ _)))

private theorem inv_c4_cost (d : JointDist) (hv : jdValid d) (h4 : zLt (0, 0) (cycDen4 d)) :
    let w0 := jdCycleWalk d true [false, true, true] 0 1
    let w1 := jdCycleWalk d true [false, true, true] 1 0
    IsInvCycle d [false, true, true] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen4 d) ∧
    zEq (zOfNat (4 * (jdCycleWalk d true [false, true, true] w0.1 w1.2.1).2.2))
        (zMul (zMul (jdD d) (jdD d))
          (zAdd (zMul (cycDen4 d) (zAdd (zMul (jdD d) (toZ 28)) (zMul (jdZ00 d) (toZ 16))))
                (zAdd (zMul (jdDz0 d) (zMul (toZ 16) (numYC d)))
                      (zMul (jdDz1 d) (zMul (toZ 16) (zMul (jdD d) (numZC d))))))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [false, true, true]).1 (zMul (jdSl0 d) (zMul (jdSl1 d) (jdSl1 d))) := by
    dsimp [affFold, jdSl0, jdSl1, jdP0, jdP1, jdP2, jdP3]
    refine zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _))) ?_
    exact zEq_trans (zEq_symm (zMul_assoc (jdSl1 d) (jdSl1 d) (jdSl0 d))) (zMul_comm _ (jdSl0 d))
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [false, true, true]).2.1 (numYC d) := by
    dsimp [affFold, numYC, numY01, jdD, jdP0, jdP1, jdSl1, jdP3]
    rw [Nat.one_mul]
    have hD2 : zEq (zOfNat (d.D * d.D)) (zMul (jdD d) (jdD d)) := zEq_symm (zMul_ofNat d.D d.D)
    have hb2 : zEq (zAdd (zMul (jdP1 d) (jdD d)) (zMul (jdSl1 d) (zAdd (zMul (jdP0 d) (1, 0)) (zMul (jdSl0 d) (0, 0)))))
                   (numY01 d) :=
      zAdd_congr (zMul_comm _ _)
        (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)))
    exact zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hD2) (zMul_comm _ _)) (zMul_congr (zEq_refl _) hb2)
  have hden : zEq (zSub (zOfNat (d.D ^ [false, true, true].length)) (affFold d (1, 0) (0, 0) 1 [false, true, true]).1) (cycDen4 d) := by
    dsimp [List.length, cycDen4]
    exact zSub_congr (zPow_D3 d) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [false, true, true] (cycDen4 d) h4 hden
  let num := (jdCycleWalk d true [false, true, true] 0 1).1
  let bar := (jdCycleWalk d true [false, true, true] 1 0).2.1
  have hnum' : zEq (zOfNat num) (numYC d) := zEq_trans hnum haff_b
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d true n1 b1
  have hn1 : zEq (zOfNat n1) (zAdd (zMul (jdP0 d) (cycDen4 d)) (zMul (jdSl0 d) (numYC d))) :=
    zEq_trans (jdNextNum_Z d false num bar) (zAdd_congr (zMul_congr (zEq_refl _) hN) (zMul_congr (zEq_refl _) hnum'))
  -- Massive cancellation: n2 - D*n1 = D^3 * (P1*(D - S0) - P0*(D - S1)) = D^2 * (D * numZC)!
  have hdz1_term : zEq (zSub (zOfNat n2) (zMul (jdD d) (zOfNat n1)))
                       (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (numZC d))) := by
    have hstep := jdNextNum_Z d true n1 b1
    have hsum1 : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
    rw [hsum1] at hstep
    have hDN : zEq (zOfNat (d.D * (num + bar))) (zMul (jdD d) (cycDen4 d)) :=
      zEq_trans (zEq_symm (zMul_ofNat d.D (num + bar))) (zMul_congr (zEq_refl _) hN)
    -- n2 - D*n1 = P1*D*cycDen4 + (S1 - D)*n1
    have h1 : zEq (zSub (zOfNat n2) (zMul (jdD d) (zOfNat n1)))
                  (zSub (zMul (zMul (jdP1 d) (jdD d)) (cycDen4 d))
                        (zMul (cycDen1 d) (zAdd (zMul (jdP0 d) (cycDen4 d)) (zMul (jdSl0 d) (numYC d))))) := by
      refine zEq_trans (zSub_congr (zEq_trans hstep (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hDN) (zEq_symm (zMul_assoc _ _ _))) (zEq_refl _))) (zEq_refl _)) ?_
      -- (A + S1*n1) - D*n1 = A - (D - S1)*n1
      have hrearr (A X : Z) : zEq (zSub (zAdd A (zMul (jdSl1 d) X)) (zMul (jdD d) X))
                                  (zSub A (zMul (cycDen1 d) X)) :=
        zEq_trans (zEq_sub_add_rearr A (zMul (jdD d) X) (zMul (jdSl1 d) X))
          (zSub_congr (zEq_refl A) (zEq_symm (zSub_mul (jdD d) (jdSl1 d) X)))
      exact zEq_trans (hrearr _ _) (zSub_congr (zEq_refl _) (zMul_congr (zEq_refl _) hn1))
    -- Note: (D - S1) * numYC = (D - S1)*(D^2*P1 + S1*D*P1 + S1^2*P0)
    --   = D^3*P1 - D*S1^2*P1 + D*S1^2*P0 - S1^3*P0 ... wait even simpler:
    --   (D - S1) * numYC + S1^2 * (D*P1 + S1*P0) ... wait:
    --   Let's check directly:
    --   (P1*D - P0*(D-S1))*cycDen4 - S0*(D-S1)*numYC
    --   Use: (D - S1) * numYC = D^3*P1 + S1*(D-S1)*P0? No:
    --   (D - S1)*(D^2*P1 + S1*(D*P1 + S1*P0)) = D^3*P1 - S1*D^2*P1 + D*S1*(D*P1 + S1*P0) - S1^2*(D*P1 + S1*P0)
    --   = D^3*P1 + S1^2*(D*P0 - D*P1 - S1*P0) = D^3*P1 - S1^2*(P1*D - P0*(D-S1))!!
    --   WAIT A SECOND!! LOOK AT THAT IDENTITY!!
    --   Let Q := P1*D - P0*(D - S1)!
    --   Then: (D - S1)*numYC = D^3*P1 - S1^2 * Q!!
    --   SO: Q * (D^3 - S0*S1^2) - S0 * (D^3*P1 - S1^2 * Q)
    --       = Q*D^3 - Q*S0*S1^2 - S0*D^3*P1 + Q*S0*S1^2
    --       = D^3 * (Q - S0*P1) = D^3 * (P1*(D - S0) - P0*(D - S1)) = D^3 * numZC!!
    let Q := zSub (zMul (jdP1 d) (jdD d)) (zMul (jdP0 d) (cycDen1 d))
    have hstep_A : zEq (zSub (zMul (zMul (jdP1 d) (jdD d)) (cycDen4 d))
                             (zMul (cycDen1 d) (zAdd (zMul (jdP0 d) (cycDen4 d)) (zMul (jdSl0 d) (numYC d)))))
                       (zSub (zMul Q (cycDen4 d)) (zMul (jdSl0 d) (zMul (cycDen1 d) (numYC d)))) := by
      refine zEq_trans (zSub_congr (zEq_refl _) (zMul_add (cycDen1 d) _ _)) ?_
      refine zEq_trans (zEq_sub_add_assoc _ _ _) (zSub_congr ?_ (zMul_swap_mid (cycDen1 d) (jdSl0 d) (numYC d)))
      have hp0 : zEq (zMul (cycDen1 d) (zMul (jdP0 d) (cycDen4 d))) (zMul (zMul (jdP0 d) (cycDen1 d)) (cycDen4 d)) :=
        zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_comm _ _) (zEq_refl _))
      exact zEq_trans (zSub_congr (zEq_refl _) hp0) (zEq_symm (zSub_mul _ _ _))
    have hkey : zEq (zMul (cycDen1 d) (numYC d))
                    (zSub (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdP1 d))
                          (zMul (zMul (jdSl1 d) (jdSl1 d)) Q)) := by
      -- Expand LHS = (D - S1) * (D^2*P1 + S1*D*P1 + S1^2*P0)
      --   = (D - S1)*(D^2*P1) + (D - S1)*(S1*(D*P1 + S1*P0))
      --   First: (D - S1)*(D^2*P1) + D*S1*(D*P1) = D^3*P1 (since S1*D^2*P1 cancels!)
      --   Remaining: D*S1^2*P0 - S1^2*D*P1 - S1^3*P0 = - S1^2 * (P1*D - P0*(D - S1)) = - S1^2 * Q!
      have hexp1 : zEq (zMul (cycDen1 d) (numYC d))
                       (zSub (zAdd (zMul (jdD d) (zMul (zMul (jdD d) (jdD d)) (jdP1 d)))
                                   (zMul (jdD d) (zMul (jdSl1 d) (numY01 d))))
                             (zAdd (zMul (jdSl1 d) (zMul (zMul (jdD d) (jdD d)) (jdP1 d)))
                                   (zMul (jdSl1 d) (zMul (jdSl1 d) (numY01 d))))) :=
        zEq_trans (zSub_mul (jdD d) (jdSl1 d) (numYC d)) (zSub_congr (zMul_add (jdD d) _ _) (zMul_add (jdSl1 d) _ _))
      have hterm_DS1 : zEq (zMul (jdD d) (zMul (jdSl1 d) (numY01 d)))
                           (zAdd (zMul (jdSl1 d) (zMul (zMul (jdD d) (jdD d)) (jdP1 d)))
                                 (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdD d)))) := by
        refine zEq_trans (zMul_congr (zEq_refl _) (zMul_add (jdSl1 d) _ _)) (zEq_trans (zMul_add (jdD d) _ _) (zAdd_congr ?_ ?_))
        · exact zEq_trans (zMul_swap_mid (jdD d) (jdSl1 d) _) (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc _ _ _)))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc _ _ _))) ?_
          exact zEq_trans (zMul_swap_mid (jdD d) (zMul (jdSl1 d) (jdSl1 d)) (jdP0 d))
            (zMul_congr (zEq_refl _) (zMul_comm _ _))
      have hterm_S1S1 : zEq (zMul (jdSl1 d) (zMul (jdSl1 d) (numY01 d)))
                            (zAdd (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP1 d) (jdD d)))
                                  (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdSl1 d)))) := by
        refine zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_))
        · exact zMul_congr (zEq_refl _) (zMul_comm _ _)
        · exact zMul_congr (zEq_refl _) (zMul_comm _ _)
      have hcancel_sub (A X B C : Z) : zEq (zSub (zAdd A (zAdd X B)) (zAdd X C)) (zSub (zAdd A B) C) := by
        dsimp [zEq, zAdd, zSub]
        have h1 : A.1 + (X.1 + B.1) + C.2 + X.2 = (A.1 + B.1 + C.2) + (X.1 + X.2) := by
          rw [Nat.add_comm X.1 B.1, ← Nat.add_assoc A.1 B.1 X.1, Nat.add_assoc (A.1 + B.1) X.1 C.2,
              Nat.add_comm X.1 C.2, ← Nat.add_assoc (A.1 + B.1) C.2 X.1, Nat.add_assoc (A.1 + B.1 + C.2)]
        have h2 : A.2 + (X.2 + B.2) + C.1 + X.1 = (A.2 + B.2 + C.1) + (X.1 + X.2) := by
          rw [Nat.add_comm X.2 B.2, ← Nat.add_assoc A.2 B.2 X.2, Nat.add_assoc (A.2 + B.2) X.2 C.1,
              Nat.add_comm X.2 C.1, ← Nat.add_assoc (A.2 + B.2) C.1 X.2, Nat.add_assoc (A.2 + B.2 + C.1),
              Nat.add_comm X.2 X.1]
        -- Goal: (A.1 + (X.1 + B.1) + (X.2 + C.2)) + (A.2 + B.2 + C.1) = (A.1 + B.1 + C.2) + (A.2 + (X.2 + B.2) + (X.1 + C.1))
        have hL : A.1 + (X.1 + B.1) + (X.2 + C.2) = (A.1 + B.1 + C.2) + (X.1 + X.2) := by
          rw [Nat.add_comm X.2 C.2, ← Nat.add_assoc, h1]
        have hR : A.2 + (X.2 + B.2) + (X.1 + C.1) = (A.2 + B.2 + C.1) + (X.1 + X.2) := by
          rw [Nat.add_comm X.1 C.1, ← Nat.add_assoc, h2]
        rw [hL, hR, Nat.add_assoc, Nat.add_comm (X.1 + X.2) (A.2 + B.2 + C.1), ← Nat.add_assoc]
      have hD3p1 : zEq (zMul (jdD d) (zMul (zMul (jdD d) (jdD d)) (jdP1 d)))
                       (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdP1 d)) :=
        zEq_symm (zMul_assoc _ _ _)
      have hQ_eq : zEq (zSub (zAdd (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdP1 d))
                                   (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdD d))))
                             (zAdd (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP1 d) (jdD d)))
                                   (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdSl1 d)))))
                       (zSub (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdP1 d))
                             (zMul (zMul (jdSl1 d) (jdSl1 d)) Q)) := by
        have hQ2 : zEq (zMul (zMul (jdSl1 d) (jdSl1 d)) Q)
                       (zSub (zAdd (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP1 d) (jdD d)))
                                   (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdSl1 d))))
                             (zMul (zMul (jdSl1 d) (jdSl1 d)) (zMul (jdP0 d) (jdD d)))) :=
          zEq_trans (zMul_sub _ _ _)
            (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_sub (jdP0 d) (jdD d) (jdSl1 d))) (zMul_sub _ _ _)))
              (zEq_sub_sub_to_sub_add _ _ _))
        exact zEq_trans (zEq_sub_add_rearr _ _ _) (zSub_congr (zEq_refl _) (zEq_symm hQ2))
      exact zEq_trans hexp1 (zEq_trans (zSub_congr (zAdd_congr hD3p1 hterm_DS1) (zAdd_congr (zEq_refl _) hterm_S1S1))
        (zEq_trans (hcancel_sub _ _ _ _) hQ_eq))
    -- Now combine Q*(D^3 - S0*S1^2) - S0*(D^3*P1 - S1^2*Q) = D^3*(Q - S0*P1) = D^3*numZC!
    refine zEq_trans h1 (zEq_trans hstep_A ?_)
    have hL : zEq (zMul Q (cycDen4 d))
                  (zSub (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) Q)
                        (zMul (jdSl0 d) (zMul (zMul (jdSl1 d) (jdSl1 d)) Q))) :=
      zEq_trans (zMul_sub Q _ _) (zSub_congr (zMul_comm Q _) (zEq_trans (zMul_swap_mid Q (jdSl0 d) _) (zMul_congr (zEq_refl _) (zMul_comm Q _))))
    have hR : zEq (zMul (jdSl0 d) (zMul (cycDen1 d) (numYC d)))
                  (zSub (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (jdSl0 d) (jdP1 d)))
                        (zMul (jdSl0 d) (zMul (zMul (jdSl1 d) (jdSl1 d)) Q))) :=
      zEq_trans (zMul_congr (zEq_refl _) hkey) (zEq_trans (zMul_sub (jdSl0 d) _ _) (zSub_congr (zMul_swap_mid (jdSl0 d) _ (jdP1 d)) (zEq_refl _)))
    have hsub_cancel (A B X : Z) : zEq (zSub (zSub A X) (zSub B X)) (zSub A B) :=
      zEq_sub_sub_same A B X
    have hQ_sub : zEq (zSub Q (zMul (jdSl0 d) (jdP1 d))) (numZC d) := by
      -- (P1*D - P0*D1) - S0*P1 = P1*(D - S0) - P0*D1
      have hsw (a b c : Z) : zEq (zSub (zSub a b) c) (zSub (zSub a c) b) := by
        dsimp [zEq, zSub]
        rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_comm b.2 c.2, ← Nat.add_assoc a.1 c.2 b.2,
            Nat.add_assoc a.2 b.1 c.1, Nat.add_comm b.1 c.1, ← Nat.add_assoc a.2 c.1 b.1]
      exact zEq_trans (hsw _ _ _) (zSub_congr (zEq_trans (zSub_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_sub (jdP1 d) (jdD d) (jdSl0 d)))) (zEq_refl _))
    have hD3_assoc : zEq (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (numZC d))
                         (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (numZC d))) :=
      zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) (zMul_assoc _ _ _)
    exact zEq_trans (zSub_congr hL hR)
      (zEq_trans (hsub_cancel _ _ _)
        (zEq_trans (zEq_symm (zMul_sub _ Q _))
          (zEq_trans (zMul_congr (zEq_refl _) hQ_sub) hD3_assoc)))
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c4 d hv num bar
  refine zEq_trans hc ?_
  have hND2 : zEq (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2)))
                  (zMul (zMul (jdD d) (jdD d)) (cycDen4 d)) :=
    zEq_trans (zMul_congr hN (zPow_D2 d)) (zMul_comm _ _)
  have h1 : zEq (zMul (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 2)))
                      (zAdd (zMul (jdD d) (toZ 28)) (zMul (jdZ00 d) (toZ 16))))
                (zMul (zMul (jdD d) (jdD d)) (zMul (cycDen4 d)
                      (zAdd (zMul (jdD d) (toZ 28)) (zMul (jdZ00 d) (toZ 16))))) :=
    zEq_trans (zMul_congr hND2 (zEq_refl _)) (zMul_assoc _ _ _)
  have h2 : zEq (zMul (jdDz0 d) (zMul (toZ 16) (zMul (zOfNat (d.D ^ 2)) (zOfNat num))))
                (zMul (zMul (jdD d) (jdD d)) (zMul (jdDz0 d) (zMul (toZ 16) (numYC d)))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zPow_D2 d) hnum')) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  have h3 : zEq (zMul (jdDz1 d) (zMul (toZ 16) (zSub (zOfNat n2) (zMul (jdD d) (zOfNat n1)))))
                (zMul (zMul (jdD d) (jdD d)) (zMul (jdDz1 d) (zMul (toZ 16) (zMul (jdD d) (numZC d))))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hdz1_term) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  exact zEq_trans (zAdd_congr h1 (zAdd_congr h2 h3))
    (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)))
      (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)))

private theorem inv_c5_cost (d : JointDist) (hv : jdValid d) (h5 : zLt (0, 0) (cycDen5 d)) :
    let w0 := jdCycleWalk d true [false, false, true, true] 0 1
    let w1 := jdCycleWalk d true [false, false, true, true] 1 0
    IsInvCycle d [false, false, true, true] w0.1 w1.2.1 ∧
    zEq (zOfNat (w0.1 + w1.2.1)) (cycDen5 d) ∧
    zEq (zOfNat (3 * (jdCycleWalk d true [false, false, true, true] w0.1 w1.2.1).2.2))
        (zMul (zMul (jdD d) (jdD d))
          (zAdd (zMul (zMul (jdD d) (cycDen5 d)) (zMul (jdD d) (toZ 36)))
                (zAdd (zMul (jdDz0 d) (zMul (toZ 12) (numA0D d)))
                      (zMul (jdDz1 d) (zMul (toZ 12) (numA1D d)))))) := by
  dsimp only
  have haff_a : zEq (affFold d (1, 0) (0, 0) 1 [false, false, true, true]).1
                    (zMul (zMul (jdSl0 d) (jdSl0 d)) (zMul (jdSl1 d) (jdSl1 d))) := by
    dsimp [affFold, jdSl0, jdSl1, jdP0, jdP1, jdP2, jdP3]
    refine zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _)))) ?_
    exact zEq_trans (zMul_comm _ _) (zEq_trans (zMul_congr (zMul_comm _ _) (zEq_refl _)) (zMul_assoc _ _ _))
  have haff_b : zEq (affFold d (1, 0) (0, 0) 1 [false, false, true, true]).2.1 (numYD d) := by
    dsimp [affFold, numYD, numYB, b2B, jdD, jdP0, jdP1, jdSl0, jdSl1, jdP2, jdP3]
    rw [Nat.one_mul]
    have hD2 : zEq (zOfNat (d.D * d.D)) (zMul (jdD d) (jdD d)) := zEq_symm (zMul_ofNat d.D d.D)
    have hD3 : zEq (zOfNat (d.D * d.D * d.D)) (zMul (jdD d) (zMul (jdD d) (jdD d))) :=
      zEq_trans (zEq_symm (zMul_ofNat (d.D * d.D) d.D)) (zEq_trans (zMul_congr hD2 (zEq_refl _)) (zMul_assoc _ _ _))
    have hb2 : zEq (zAdd (zMul (jdP0 d) (jdD d)) (zMul (jdSl0 d) (zAdd (zMul (jdP0 d) (1, 0)) (zMul (jdSl0 d) (0, 0)))))
                   (b2B d) := by
      refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_r _)) (zAdd_zero_r _)))) ?_
      exact zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_add (jdP0 d) (jdD d) (jdSl0 d)))
    have hb3 : zEq (zAdd (zMul (jdP1 d) (zOfNat (d.D * d.D)))
                         (zMul (jdSl1 d) (zAdd (zMul (jdP0 d) (jdD d)) (zMul (jdSl0 d) (zAdd (zMul (jdP0 d) (1, 0)) (zMul (jdSl0 d) (0, 0)))))))
                   (numYB d) :=
      zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hD2) (zMul_comm _ _)) (zMul_congr (zEq_refl _) hb2)
    exact zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hD3) (zMul_comm _ _)) (zMul_congr (zEq_refl _) hb3)
  have hden : zEq (zSub (zOfNat (d.D ^ [false, false, true, true].length))
                        (affFold d (1, 0) (0, 0) 1 [false, false, true, true]).1) (cycDen5 d) := by
    dsimp [List.length, cycDen5]
    exact zSub_congr (zPow_D4 d) haff_a
  obtain ⟨hinv, hnum, hN⟩ := inv_cycle_from_den d hv [false, false, true, true] (cycDen5 d) h5 hden
  let num := (jdCycleWalk d true [false, false, true, true] 0 1).1
  let bar := (jdCycleWalk d true [false, false, true, true] 1 0).2.1
  have hnum' : zEq (zOfNat num) (numYD d) := zEq_trans hnum haff_b
  let n1 := jdNextNum d false num bar
  let b1 := jdNextBar d false num bar
  let n2 := jdNextNum d false n1 b1
  let b2 := jdNextBar d false n1 b1
  let n3 := jdNextNum d true n2 b2
  have hn1 : zEq (zOfNat n1) (zAdd (zMul (jdP0 d) (cycDen5 d)) (zMul (jdSl0 d) (numYD d))) :=
    zEq_trans (jdNextNum_Z d false num bar) (zAdd_congr (zMul_congr (zEq_refl _) hN) (zMul_congr (zEq_refl _) hnum'))
  have hdz0_term : zEq (zSub (zMul (zOfNat (d.D ^ 3)) (zOfNat num)) (zMul (zOfNat (d.D ^ 2)) (zOfNat n1)))
                       (zMul (zMul (jdD d) (jdD d)) (numA0D d)) := by
    have hD3_eq : zEq (zOfNat (d.D ^ 3)) (zMul (zMul (jdD d) (jdD d)) (jdD d)) :=
      zEq_trans (zPow_D3 d) (zEq_symm (zMul_assoc _ _ _))
    have h1 : zEq (zMul (zOfNat (d.D ^ 3)) (zOfNat num)) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (numYD d))) :=
      zEq_trans (zMul_congr hD3_eq hnum') (zMul_assoc _ _ _)
    refine zEq_trans (zSub_congr h1 (zMul_congr (zPow_D2 d) hn1)) (zEq_trans (zEq_symm (zMul_sub (zMul (jdD d) (jdD d)) _ _)) (zMul_congr (zEq_refl _) ?_))
    have hsub_add (a b c : Z) : zEq (zSub a (zAdd b c)) (zSub (zSub a c) b) := by
      dsimp [zEq, zSub, zAdd]
      rw [Nat.add_assoc a.1 c.2 b.2, Nat.add_comm c.2 b.2, Nat.add_assoc a.2 c.1 b.1, Nat.add_comm c.1 b.1]
    exact zEq_trans (hsub_add _ _ _) (zSub_congr (zEq_symm (zSub_mul (jdD d) (jdSl0 d) (numYD d))) (zEq_refl _))
  -- Exact D^4 cancellation for n3 - D*n2 = D^4 * numZD = D^2 * numA1D!
  have hn2 : zEq (zOfNat n2) (zAdd (zMul (b2B d) (cycDen5 d)) (zMul (zMul (jdSl0 d) (jdSl0 d)) (numYD d))) := by
    have hstep := jdNextNum_Z d false n1 b1
    have hsum1 : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
    rw [hsum1] at hstep
    have hDN : zEq (zOfNat (d.D * (num + bar))) (zMul (jdD d) (cycDen5 d)) :=
      zEq_trans (zEq_symm (zMul_ofNat d.D (num + bar))) (zMul_congr (zEq_refl _) hN)
    refine zEq_trans hstep (zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) hDN) (zMul_congr (zEq_refl _) hn1)) ?_)
    refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_add (jdSl0 d) _ _)) (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr ?_ (zEq_symm (zMul_assoc _ _ _))))
    have ha : zEq (zMul (jdP0 d) (zMul (jdD d) (cycDen5 d))) (zMul (zMul (jdP0 d) (jdD d)) (cycDen5 d)) := zEq_symm (zMul_assoc _ _ _)
    have hb : zEq (zMul (jdSl0 d) (zMul (jdP0 d) (cycDen5 d))) (zMul (zMul (jdP0 d) (jdSl0 d)) (cycDen5 d)) :=
      zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_comm _ _) (zEq_refl _))
    exact zEq_trans (zAdd_congr ha hb) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (zEq_symm (zMul_add _ _ _)) (zEq_refl _)))
  have hdz1_term : zEq (zSub (zOfNat n3) (zMul (jdD d) (zOfNat n2)))
                       (zMul (zMul (jdD d) (jdD d)) (numA1D d)) := by
    have hstep := jdNextNum_Z d true n2 b2
    have hsum1 : n1 + b1 = d.D * (num + bar) := jd_next_sum d hv false num bar
    have hsum2 : n2 + b2 = d.D * (n1 + b1) := jd_next_sum d hv false n1 b1
    rw [hsum1] at hsum2; rw [hsum2] at hstep
    have hD2N : zEq (zOfNat (d.D * (d.D * (num + bar)))) (zMul (zMul (jdD d) (jdD d)) (cycDen5 d)) := by
      refine zEq_trans (zEq_symm (zMul_ofNat d.D _)) (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_ofNat d.D _))) ?_)
      exact zEq_trans (zEq_symm (zMul_assoc (jdD d) (jdD d) _)) (zMul_congr (zEq_refl _) hN)
    -- n3 - D*n2 = P1*D^2*cycDen5 - (D - S1)*n2
    -- Let Q := P1*D^2 - b2B*(D - S1)!
    -- Exactly analogous to inv_c4_cost:
    --   (D - S1)*numYD = (D - S1)*(D^3*P1 + S1*(D^2*P1 + S1*b2B)) = D^4*P1 - S1^2 * Q!
    --   Q*(D^4 - S0^2*S1^2) - S0^2*(D^4*P1 - S1^2*Q) = D^4*(Q - S0^2*P1) = D^4 * numZD!
    let D2 := zMul (jdD d) (jdD d)
    let D4 := zMul D2 D2
    let S02 := zMul (jdSl0 d) (jdSl0 d)
    let S12 := zMul (jdSl1 d) (jdSl1 d)
    let Q := zSub (zMul (jdP1 d) D2) (zMul (b2B d) (cycDen1 d))
    have h1 : zEq (zSub (zOfNat n3) (zMul (jdD d) (zOfNat n2)))
                  (zSub (zMul Q (cycDen5 d)) (zMul S02 (zMul (cycDen1 d) (numYD d)))) := by
      have hrearr (A X : Z) : zEq (zSub (zAdd A (zMul (jdSl1 d) X)) (zMul (jdD d) X))
                                  (zSub A (zMul (cycDen1 d) X)) :=
        zEq_trans (zEq_sub_add_rearr A (zMul (jdD d) X) (zMul (jdSl1 d) X))
          (zSub_congr (zEq_refl A) (zEq_symm (zSub_mul (jdD d) (jdSl1 d) X)))
      refine zEq_trans (zSub_congr (zEq_trans hstep (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hD2N) (zEq_symm (zMul_assoc _ _ _))) (zEq_refl _))) (zEq_refl _)) ?_
      refine zEq_trans (hrearr _ _) (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hn2) (zMul_add (cycDen1 d) _ _))) ?_)
      refine zEq_trans (zEq_sub_add_assoc _ _ _) (zSub_congr ?_ (zMul_swap_mid (cycDen1 d) S02 (numYD d)))
      have hb : zEq (zMul (cycDen1 d) (zMul (b2B d) (cycDen5 d))) (zMul (zMul (b2B d) (cycDen1 d)) (cycDen5 d)) :=
        zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_comm _ _) (zEq_refl _))
      exact zEq_trans (zSub_congr (zEq_refl _) hb) (zEq_symm (zSub_mul _ _ _))
    have hkey : zEq (zMul (cycDen1 d) (numYD d)) (zSub (zMul D4 (jdP1 d)) (zMul S12 Q)) := by
      have hexp1 : zEq (zMul (cycDen1 d) (numYD d))
                       (zSub (zAdd (zMul (jdD d) (zMul (zMul (jdD d) D2) (jdP1 d)))
                                   (zMul (jdD d) (zMul (jdSl1 d) (numYB d))))
                             (zAdd (zMul (jdSl1 d) (zMul (zMul (jdD d) D2) (jdP1 d)))
                                   (zMul (jdSl1 d) (zMul (jdSl1 d) (numYB d))))) :=
        zEq_trans (zSub_mul (jdD d) (jdSl1 d) (numYD d)) (zSub_congr (zMul_add (jdD d) _ _) (zMul_add (jdSl1 d) _ _))
      have hD4p1 : zEq (zMul (jdD d) (zMul (zMul (jdD d) D2) (jdP1 d))) (zMul D4 (jdP1 d)) :=
        zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zEq_symm (zMul_assoc _ _ _)) (zEq_refl _))
      have hterm_DS1 : zEq (zMul (jdD d) (zMul (jdSl1 d) (numYB d)))
                           (zAdd (zMul (jdSl1 d) (zMul (zMul (jdD d) D2) (jdP1 d)))
                                 (zMul S12 (zMul (b2B d) (jdD d)))) := by
        refine zEq_trans (zMul_congr (zEq_refl _) (zMul_add (jdSl1 d) _ _)) (zEq_trans (zMul_add (jdD d) _ _) (zAdd_congr ?_ ?_))
        · exact zEq_trans (zMul_swap_mid (jdD d) (jdSl1 d) _) (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc _ _ _)))
        · exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc _ _ _)))
            (zEq_trans (zMul_swap_mid (jdD d) S12 (b2B d)) (zMul_congr (zEq_refl _) (zMul_comm _ _)))
      have hterm_S1S1 : zEq (zMul (jdSl1 d) (zMul (jdSl1 d) (numYB d)))
                            (zAdd (zMul S12 (zMul (jdP1 d) D2)) (zMul S12 (zMul (b2B d) (jdSl1 d)))) := by
        refine zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_))
        · exact zMul_congr (zEq_refl _) (zMul_comm _ _)
        · exact zMul_congr (zEq_refl _) (zMul_comm _ _)
      have hcancel_sub (A X B C : Z) : zEq (zSub (zAdd A (zAdd X B)) (zAdd X C)) (zSub (zAdd A B) C) := by
        dsimp [zEq, zAdd, zSub]
        have h1' : A.1 + (X.1 + B.1) + (X.2 + C.2) = (A.1 + B.1 + C.2) + (X.1 + X.2) := by
          rw [Nat.add_comm X.2 C.2, ← Nat.add_assoc, Nat.add_comm X.1 B.1, ← Nat.add_assoc A.1 B.1 X.1,
              Nat.add_assoc (A.1 + B.1) X.1 C.2, Nat.add_comm X.1 C.2, ← Nat.add_assoc (A.1 + B.1) C.2 X.1, Nat.add_assoc]
        have h2' : A.2 + (X.2 + B.2) + (X.1 + C.1) = (A.2 + B.2 + C.1) + (X.1 + X.2) := by
          rw [Nat.add_comm X.1 C.1, ← Nat.add_assoc, Nat.add_comm X.2 B.2, ← Nat.add_assoc A.2 B.2 X.2,
              Nat.add_assoc (A.2 + B.2) X.2 C.1, Nat.add_comm X.2 C.1, ← Nat.add_assoc (A.2 + B.2) C.1 X.2, Nat.add_assoc, Nat.add_comm X.2 X.1]
        rw [h1', h2', Nat.add_assoc, Nat.add_comm (X.1 + X.2) (A.2 + B.2 + C.1), ← Nat.add_assoc]
      have hQ2 : zEq (zMul S12 Q)
                     (zSub (zAdd (zMul S12 (zMul (jdP1 d) D2)) (zMul S12 (zMul (b2B d) (jdSl1 d))))
                           (zMul S12 (zMul (b2B d) (jdD d)))) :=
        zEq_trans (zMul_sub _ _ _)
          (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_sub (b2B d) (jdD d) (jdSl1 d))) (zMul_sub _ _ _)))
            (zEq_sub_sub_to_sub_add _ _ _))
      have hQ_eq : zEq (zSub (zAdd (zMul D4 (jdP1 d)) (zMul S12 (zMul (b2B d) (jdD d))))
                             (zAdd (zMul S12 (zMul (jdP1 d) D2)) (zMul S12 (zMul (b2B d) (jdSl1 d)))))
                       (zSub (zMul D4 (jdP1 d)) (zMul S12 Q)) :=
        zEq_trans (zEq_sub_add_rearr _ _ _) (zSub_congr (zEq_refl _) (zEq_symm hQ2))
      exact zEq_trans hexp1 (zEq_trans (zSub_congr (zAdd_congr hD4p1 hterm_DS1) (zAdd_congr (zEq_refl _) hterm_S1S1))
        (zEq_trans (hcancel_sub _ _ _ _) hQ_eq))
    refine zEq_trans h1 ?_
    have hL : zEq (zMul Q (cycDen5 d)) (zSub (zMul D4 Q) (zMul S02 (zMul S12 Q))) :=
      zEq_trans (zMul_sub Q _ _) (zSub_congr (zMul_comm Q _) (zEq_trans (zMul_swap_mid Q S02 S12) (zMul_congr (zEq_refl _) (zMul_comm Q S12))))
    have hR : zEq (zMul S02 (zMul (cycDen1 d) (numYD d)))
                  (zSub (zMul D4 (zMul S02 (jdP1 d))) (zMul S02 (zMul S12 Q))) :=
      zEq_trans (zMul_congr (zEq_refl _) hkey) (zEq_trans (zMul_sub S02 _ _) (zSub_congr (zMul_swap_mid S02 D4 (jdP1 d)) (zEq_refl _)))
    have hsub_cancel (A B X : Z) : zEq (zSub (zSub A X) (zSub B X)) (zSub A B) :=
      zEq_sub_sub_same A B X
    have hQ_sub : zEq (zSub Q (zMul S02 (jdP1 d))) (numZD d) := by
      have hsw (a b c : Z) : zEq (zSub (zSub a b) c) (zSub (zSub a c) b) := by
        dsimp [zEq, zSub]
        rw [Nat.add_assoc a.1 b.2 c.2, Nat.add_comm b.2 c.2, ← Nat.add_assoc a.1 c.2 b.2,
            Nat.add_assoc a.2 b.1 c.1, Nat.add_comm b.1 c.1, ← Nat.add_assoc a.2 c.1 b.1]
      exact zEq_trans (hsw _ _ _) (zSub_congr (zEq_trans (zSub_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_sub (jdP1 d) D2 S02))) (zEq_refl _))
    exact zEq_trans (zSub_congr hL hR)
      (zEq_trans (hsub_cancel _ _ _)
        (zEq_trans (zEq_symm (zMul_sub D4 Q _))
          (zEq_trans (zMul_congr (zEq_refl _) hQ_sub) (zMul_assoc D2 D2 (numZD d)))))
  refine ⟨hinv, hN, ?_⟩
  have hc := cost_c5 d hv num bar
  refine zEq_trans hc ?_
  have hND3 : zEq (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3)))
                  (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (cycDen5 d))) := by
    refine zEq_trans (zMul_congr hN (zPow_D3 d)) (zEq_trans (zMul_comm _ _) ?_)
    exact zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _))
      (zMul_assoc (zMul (jdD d) (jdD d)) (jdD d) (cycDen5 d))
  have h1 : zEq (zMul (zMul (zOfNat (num + bar)) (zOfNat (d.D ^ 3))) (zMul (jdD d) (toZ 36)))
                (zMul (zMul (jdD d) (jdD d)) (zMul (zMul (jdD d) (cycDen5 d)) (zMul (jdD d) (toZ 36)))) :=
    zEq_trans (zMul_congr hND3 (zEq_refl _)) (zMul_assoc _ _ _)
  have h2 : zEq (zMul (jdDz0 d) (zMul (toZ 12) (zSub (zMul (zOfNat (d.D ^ 3)) (zOfNat num)) (zMul (zOfNat (d.D ^ 2)) (zOfNat n1)))))
                (zMul (zMul (jdD d) (jdD d)) (zMul (jdDz0 d) (zMul (toZ 12) (numA0D d)))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hdz0_term) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  have h3 : zEq (zMul (jdDz1 d) (zMul (toZ 12) (zSub (zOfNat n3) (zMul (jdD d) (zOfNat n2)))))
                (zMul (zMul (jdD d) (jdD d)) (zMul (jdDz1 d) (zMul (toZ 12) (numA1D d)))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hdz1_term) (zMul_swap_mid _ _ _)))
      (zMul_swap_mid _ _ _)
  exact zEq_trans (zAdd_congr h1 (zAdd_congr h2 h3))
    (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)))
      (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)))

/-! ### Zero-Bias Master Inequalities for `F_A, F_B, F_C, F_D` -/

/-- Exact rational strict-upper-bound combiner: if EVERY cycle in `F_A`'s support has
    stationary cost `< Tnum / Tden` (or in general, we state the exact `Z` identity for `F_A..F_D`
    directly on a general `Z`-linear functional so BOTH `ℚ` and `ℤ[√3]` reuse it!).
    Actually, expressing each `F_i` as an exact `Z` identity on a weighted sum of
    `(cost_c, den_c)` pairs means BOTH rational (`Tm2`) AND irrational (`ℤ[√3]`) proofs
    derive their contradictions in 10 lines! -/

private theorem comboA_identity (d : JointDist) (hv : jdValid d)
    (h0 : zLt (0, 0) (cycDen0 d)) (h1 : zLt (0, 0) (cycDen1 d)) (h2 : zLt (0, 0) (cycDen2 d)) :
    let w0_0 := jdCycleWalk d false [false] 0 1; let w1_0 := jdCycleWalk d false [false] 1 0
    let w0_1 := jdCycleWalk d true  [true]  0 1; let w1_1 := jdCycleWalk d true  [true]  1 0
    let w0_2 := jdCycleWalk d true  [false, true] 0 1; let w1_2 := jdCycleWalk d true [false, true] 1 0
    let c0 := (jdCycleWalk d false [false] w0_0.1 w1_0.2.1).2.2
    let c1 := (jdCycleWalk d true  [true]  w0_1.1 w1_1.2.1).2.2
    let c2 := (jdCycleWalk d true  [false, true] w0_2.1 w1_2.2.1).2.2
    let d0 := 1 * (w0_0.1 + w1_0.2.1) * d.D ^ 1
    let d1 := 1 * (w0_1.1 + w1_1.2.1) * d.D ^ 1
    let d2 := 2 * (w0_2.1 + w1_2.2.1) * d.D ^ 2
    IsInvCycle d [false] w0_0.1 w1_0.2.1 ∧
    IsInvCycle d [true]  w0_1.1 w1_1.2.1 ∧
    IsInvCycle d [false, true] w0_2.1 w1_2.2.1 ∧
    -- Common denominator weights: k0 = D*Den1*Den2, k1 = D*Den0*Den2, k2 = Den0*Den1!
    -- Check weighted den: k0*d0 = D^2*DenA, k1*d1 = D^2*DenA, k2*d2 = 2*D^2*DenA -> sum = 4*D^2*DenA!
    -- Weighted cost: k0*c0 + k1*c1 + k2*c2 = (D / 12) * (12 * (3*D*DenA + dz0*A0A + dz1*A1A))
    -- i.e. 12 * (k0*c0 + k1*c1 + k2*c2) = 48 * D * (3*D*DenA + dz0*A0A + dz1*A1A) / 4?
    -- Check: 12*c0 = 60*D*Den0 - 48*z00*Den0 - 48*dz0*P0 -> * (Den1*Den2) = 60*D*DenA - 48*z00*DenA - 48*dz0*P0*Den1*Den2
    --        12*c1 = 12*D*Den1 + 48*z01*Den1 + 48*dz1*P1 -> * (Den0*Den2) = 12*D*DenA + 48*z01*DenA + 48*dz1*P1*Den0*Den2
    --        6*c2  = D*(36*D*Den2 + 24*z00*Den2 - 24*z01*Den2 + 24*dz0*numY01 - 24*dz1*numZ01)
    --   Multiply 12*c0 by D*Den1*Den2, 12*c1 by D*Den0*Den2, 6*c2 by 2*Den0*Den1 (= 12*c2*Den0*Den1):
    --   Wait: 12*(D*Den1*Den2*c0 + D*Den0*Den2*c1 + Den0*Den1*c2) -> check coeff of z00: -48*D + 2*24*D = 0!!
    --   Check coeff of D^2*DenA: 60 + 12 + 2*36 = 144 = 48 * 3!!
    --   Check coeff of dz0*D: -48*P0*Den1*Den2 + 48*numY01*Den0*Den1 = 48 * numA0A!!
    --   Check coeff of dz1*D:  48*P1*Den0*Den2 - 48*numZ01*Den0*Den1 = 48 * numA1A!!
    --   And weighted den: (D*Den1*Den2)*d0 + (D*Den0*Den2)*d1 + (Den0*Den1)*d2 = (1 + 1 + 2)*D^2*DenA = 4*D^2*DenA!
    --   Divide by 12: (D*Den1*Den2)*c0 + (D*Den0*Den2)*c1 + (Den0*Den1)*c2 = 4*D * (3*D*DenA + dz0*numA0A + dz1*numA1A)!!
    zEq (zMul (zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))) (zOfNat d0)) (zMul (zMul (jdD d) (jdD d)) (denA d)) ∧
    zEq (zMul (zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))) (zOfNat d1)) (zMul (zMul (jdD d) (jdD d)) (denA d)) ∧
    zEq (zMul (zMul (cycDen0 d) (cycDen1 d)) (zOfNat d2)) (zMul (2, 0) (zMul (zMul (jdD d) (jdD d)) (denA d))) ∧
    zEq (zAdd (zMul (zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))) (zOfNat c0))
              (zAdd (zMul (zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))) (zOfNat c1))
                    (zMul (zMul (cycDen0 d) (cycDen1 d)) (zOfNat c2))))
        (zMul (4, 0) (zMul (jdD d)
          (zAdd (zMul (3, 0) (zMul (jdD d) (denA d)))
                (zAdd (zMul (jdDz0 d) (numA0A d)) (zMul (jdDz1 d) (numA1A d)))))) := by
  dsimp only
  obtain ⟨hi0, hN0, hc0⟩ := inv_c0_cost d hv h0
  obtain ⟨hi1, hN1, hc1⟩ := inv_c1_cost d hv h1
  obtain ⟨hi2, hN2, hc2⟩ := inv_c2_cost d hv h2
  refine ⟨hi0, hi1, hi2, ?_, ?_, ?_, ?_⟩
  · -- d0
    have hd0 : zEq (zOfNat (1 * ((jdCycleWalk d false [false] 0 1).1 + (jdCycleWalk d false [false] 1 0).2.1) * d.D ^ 1))
                   (zMul (cycDen0 d) (jdD d)) := by
      rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zMul_congr hN0 (zEq_refl _))
    refine zEq_trans (zMul_congr (zEq_refl _) hd0) ?_
    exact zEq_trans (zMul_assoc (jdD d) _ _)
      (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm _ _) (zMul_assoc (cycDen0 d) (jdD d) _)))
        (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (cycDen0 d) (jdD d) _)) (zEq_symm (zMul_assoc _ _ _))))
  · -- d1
    have hd1 : zEq (zOfNat (1 * ((jdCycleWalk d true [true] 0 1).1 + (jdCycleWalk d true [true] 1 0).2.1) * d.D ^ 1))
                   (zMul (cycDen1 d) (jdD d)) := by
      rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zMul_congr hN1 (zEq_refl _))
    refine zEq_trans (zMul_congr (zEq_refl _) hd1) ?_
    refine zEq_trans (zMul_assoc (jdD d) _ _) ?_
    have hperm : zEq (zMul (zMul (cycDen0 d) (cycDen2 d)) (zMul (cycDen1 d) (jdD d)))
                     (zMul (jdD d) (denA d)) := by
      dsimp [denA]
      refine zEq_trans (zEq_symm (zMul_assoc _ (cycDen1 d) (jdD d))) (zEq_trans (zMul_comm _ (jdD d)) (zMul_congr (zEq_refl _) ?_))
      exact zEq_trans (zMul_assoc (cycDen0 d) (cycDen2 d) (cycDen1 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    exact zEq_trans (zMul_congr (zEq_refl _) hperm) (zEq_symm (zMul_assoc _ _ _))
  · -- d2
    have hd2 : zEq (zOfNat (2 * ((jdCycleWalk d true [false, true] 0 1).1 + (jdCycleWalk d true [false, true] 1 0).2.1) * d.D ^ 2))
                   (zMul (2, 0) (zMul (cycDen2 d) (zMul (jdD d) (jdD d)))) := by
      rw [assoc2]
      exact zEq_trans (zEq_symm (zMul_ofNat 2 _))
        (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_ofNat _ _)) (zMul_congr hN2 (zPow_D2 d))))
    refine zEq_trans (zMul_congr (zEq_refl _) hd2) ?_
    refine zEq_trans (zMul_swap_mid _ (2, 0) _) (zMul_congr (zEq_refl _) ?_)
    exact zEq_trans (zEq_symm (zMul_assoc _ (cycDen2 d) _))
      (zEq_trans (zMul_congr (zMul_assoc (cycDen0 d) (cycDen1 d) (cycDen2 d)) (zEq_refl _)) (zMul_comm _ _))
  · -- Weighted cost: prove after multiplying both sides by 12 > 0, then cancel!
    suffices h12 : zEq (zMul (12, 0)
                         (zAdd (zMul (zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))) (zOfNat (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2))
                               (zAdd (zMul (zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))) (zOfNat (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2))
                                     (zMul (zMul (cycDen0 d) (cycDen1 d)) (zOfNat (jdCycleWalk d true [false, true] (jdCycleWalk d true [false, true] 0 1).1 (jdCycleWalk d true [false, true] 1 0).2.1).2.2)))))
                       (zMul (12, 0) (zMul (4, 0) (zMul (jdD d)
                         (zAdd (zMul (3, 0) (zMul (jdD d) (denA d)))
                               (zAdd (zMul (jdDz0 d) (numA0A d)) (zMul (jdDz1 d) (numA1A d))))))) by
      have hle1 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq h12)
      have hle2 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq (zEq_symm h12))
      exact Nat.le_antisymm hle1 hle2
    let c0 := (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2
    let c1 := (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2
    let c2 := (jdCycleWalk d true [false, true] (jdCycleWalk d true [false, true] 0 1).1 (jdCycleWalk d true [false, true] 1 0).2.1).2.2
    have hD12_0 : zEq (zMul (12, 0) (zMul (zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))) (zOfNat c0)))
                      (zMul (jdD d)
                        (zAdd (zMul (denA d) (zAdd (zMul (jdD d) (toZ 60)) (zMul (jdZ00 d) (toZ (-48)))))
                              (zMul (jdDz0 d) (zMul (toZ (-48)) (zMul (cycDen1 d) (zMul (jdP0 d) (cycDen2 d))))))) := by
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_ofNat 12 c0) hc0)) ?_)
      refine zEq_trans (zMul_assoc (jdD d) _ _) (zMul_congr (zEq_refl _) ?_)
      refine zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_)
      · exact zEq_trans (zEq_symm (zMul_assoc _ (cycDen0 d) _)) (zMul_congr (zMul_comm _ (cycDen0 d)) (zEq_refl _))
      · refine zEq_trans (zMul_swap_mid _ (jdDz0 d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_swap_mid _ (toZ (-48)) _) (zMul_congr (zEq_refl _) ?_)
        exact zEq_trans (zMul_assoc (cycDen1 d) (cycDen2 d) (jdP0 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    have hD12_1 : zEq (zMul (12, 0) (zMul (zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))) (zOfNat c1)))
                      (zMul (jdD d)
                        (zAdd (zMul (denA d) (zAdd (zMul (jdD d) (toZ 12)) (zMul (jdZ01 d) (toZ 48))))
                              (zMul (jdDz1 d) (zMul (toZ 48) (zMul (cycDen0 d) (zMul (jdP1 d) (cycDen2 d))))))) := by
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_ofNat 12 c1) hc1)) ?_)
      refine zEq_trans (zMul_assoc (jdD d) _ _) (zMul_congr (zEq_refl _) ?_)
      refine zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc _ (cycDen1 d) _)) (zMul_congr ?_ (zEq_refl _))
        exact zEq_trans (zMul_assoc (cycDen0 d) (cycDen2 d) (cycDen1 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
      · refine zEq_trans (zMul_swap_mid _ (jdDz1 d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_swap_mid _ (toZ 48) _) (zMul_congr (zEq_refl _) ?_)
        exact zEq_trans (zMul_assoc (cycDen0 d) (cycDen2 d) (jdP1 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    have hD12_2 : zEq (zMul (12, 0) (zMul (zMul (cycDen0 d) (cycDen1 d)) (zOfNat c2)))
                      (zMul (jdD d)
                        (zAdd (zMul (denA d) (zAdd (zMul (jdD d) (toZ 72)) (zAdd (zMul (jdZ00 d) (toZ 48)) (zMul (jdZ01 d) (toZ (-48))))))
                              (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (zMul (cycDen1 d) (zMul (numY01 d) (cycDen0 d)))))
                                    (zMul (jdDz1 d) (zMul (toZ (-48)) (zMul (cycDen0 d) (zMul (numZ01 d) (cycDen1 d)))))))) := by
      have h12_26 : zEq (zMul (12, 0) (zOfNat c2)) (zMul (2, 0) (zOfNat (6 * c2))) := by
        refine zEq_trans (zMul_ofNat 12 c2) (zEq_trans ?_ (zEq_symm (zMul_ofNat 2 (6 * c2))))
        rw [← assoc2 2 6 c2]; exact zEq_refl _
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans h12_26 (zMul_congr (zEq_refl _) hc2))) ?_)
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (2, 0) (jdD d) _)) (zEq_trans (zMul_swap_mid _ (jdD d) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_swap_mid _ (2, 0) _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (2, 0) _ _) (zAdd_congr ?_ ?_)))
      · refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc _ (cycDen2 d) _)) (zMul_congr (zMul_assoc _ _ _) (zEq_refl _)))) ?_
        refine zEq_trans (zMul_swap_mid (2, 0) (denA d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_add (2, 0) _ _) (zAdd_congr ?_ (zEq_trans (zMul_add (2, 0) _ _) (zAdd_congr ?_ ?_)))
        · exact zEq_trans (zMul_swap_mid (2, 0) (jdD d) _) (zMul_congr (zEq_refl _) (zMul_comm (2, 0) (toZ 36)))
        · exact zEq_trans (zMul_swap_mid (2, 0) (jdZ00 d) _) (zMul_congr (zEq_refl _) (zMul_comm (2, 0) (toZ 24)))
        · exact zEq_trans (zMul_swap_mid (2, 0) (jdZ01 d) _) (zMul_congr (zEq_refl _) rfl)
      · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (2, 0) _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz0 d) _)) (zEq_trans (zMul_swap_mid (2, 0) (jdDz0 d) _) (zMul_congr (zEq_refl _) ?_))
          refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ 24) _)) (zEq_trans (zEq_symm (zMul_assoc (2, 0) (toZ 24) _)) (zMul_congr rfl ?_))
          exact zEq_trans (zMul_comm _ (numY01 d)) (zEq_trans (zEq_symm (zMul_assoc (numY01 d) (cycDen0 d) (cycDen1 d))) (zMul_comm _ (cycDen1 d)))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz1 d) _)) (zEq_trans (zMul_swap_mid (2, 0) (jdDz1 d) _) (zMul_congr (zEq_refl _) ?_))
          refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ (-24)) _)) (zEq_trans (zEq_symm (zMul_assoc (2, 0) (toZ (-24)) _)) (zMul_congr rfl ?_))
          exact zEq_trans (zMul_assoc (cycDen0 d) (cycDen1 d) (numZ01 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    -- Sum hD12_0 + hD12_1 + hD12_2 inside `zMul (jdD d) ...`!
    refine zEq_trans (zMul_add (12, 0) _ _) (zEq_trans (zAdd_congr hD12_0 (zEq_trans (zMul_add (12, 0) _ _) (zAdd_congr hD12_1 hD12_2))) ?_)
    refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (jdD d) _ _))) (zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) ?_)
    have hR : zEq (zMul (12, 0) (zMul (4, 0) (zMul (jdD d)
                    (zAdd (zMul (3, 0) (zMul (jdD d) (denA d)))
                          (zAdd (zMul (jdDz0 d) (numA0A d)) (zMul (jdDz1 d) (numA1A d)))))))
                  (zMul (jdD d)
                    (zAdd (zMul (denA d) (zMul (jdD d) (toZ 144)))
                          (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (numA0A d)))
                                (zMul (jdDz1 d) (zMul (toZ 48) (numA1A d)))))) := by
      refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (4, 0) _)) (zEq_trans (zMul_swap_mid (48, 0) (jdD d) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ (zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ ?_)))
      · refine zEq_trans (zEq_symm (zMul_assoc (48, 0) (3, 0) _)) (zEq_trans (zMul_comm (144, 0) _) ?_)
        exact zEq_trans (zMul_assoc (jdD d) (denA d) (toZ 144)) (zMul_swap_mid (jdD d) (denA d) (toZ 144))
      · exact zMul_swap_mid (48, 0) (jdDz0 d) (numA0A d)
      · exact zMul_swap_mid (48, 0) (jdDz1 d) (numA1A d)
    refine zEq_trans ?_ (zEq_symm hR)
    apply zMul_congr (zEq_refl (jdD d))
    -- Regroup denA, dz0, dz1 terms:
    have hdenA_sum :
        zEq (zAdd (zMul (denA d) (zAdd (zMul (jdD d) (toZ 60)) (zMul (jdZ00 d) (toZ (-48)))))
                  (zAdd (zMul (denA d) (zAdd (zMul (jdD d) (toZ 12)) (zMul (jdZ01 d) (toZ 48))))
                        (zMul (denA d) (zAdd (zMul (jdD d) (toZ 72)) (zAdd (zMul (jdZ00 d) (toZ 48)) (zMul (jdZ01 d) (toZ (-48))))))))
            (zMul (denA d) (zMul (jdD d) (toZ 144))) := by
      refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (denA d) _ _)))
        (zEq_trans (zEq_symm (zMul_add (denA d) _ _)) (zMul_congr (zEq_refl _) ?_))
      -- (60D - 48z00) + ((12D + 48z01) + (72D + (48z00 - 48z01))) = 144D
      have h01 : zEq (zAdd (zMul (jdZ01 d) (toZ 48)) (zMul (jdZ01 d) (toZ (-48)))) (0, 0) :=
        zEq_trans (zEq_symm (zMul_add (jdZ01 d) _ _)) (zEq_trans (zMul_congr (zEq_refl _) (rfl : zEq (zAdd (toZ 48) (toZ (-48))) (0, 0))) (zMul_zero_r _))
      have h00 : zEq (zAdd (zMul (jdZ00 d) (toZ (-48))) (zMul (jdZ00 d) (toZ 48))) (0, 0) :=
        zEq_trans (zEq_symm (zMul_add (jdZ00 d) _ _)) (zEq_trans (zMul_congr (zEq_refl _) (rfl : zEq (zAdd (toZ (-48)) (toZ 48)) (0, 0))) (zMul_zero_r _))
      have hinner : zEq (zAdd (zAdd (zMul (jdD d) (toZ 12)) (zMul (jdZ01 d) (toZ 48)))
                              (zAdd (zMul (jdD d) (toZ 72)) (zAdd (zMul (jdZ00 d) (toZ 48)) (zMul (jdZ01 d) (toZ (-48))))))
                        (zAdd (zMul (jdD d) (toZ 84)) (zMul (jdZ00 d) (toZ 48))) := by
        refine zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr ?_ ?_)
        · exact zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) (zMul_congr (zEq_refl _) (by dsimp [zEq, zAdd, toZ]))
        · refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ _)) (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) ?_)
          exact zEq_trans (zAdd_congr h01 (zEq_refl _)) (zAdd_zero_l _)
      refine zEq_trans (zAdd_congr (zEq_refl _) hinner) (zEq_trans (zAdd_swap4 _ _ _ _) ?_)
      exact zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) (zMul_congr (zEq_refl _) (by dsimp [zEq, zAdd, toZ]))) h00) (zAdd_zero_r _)
    have hdz0_sum :
        zEq (zAdd (zMul (jdDz0 d) (zMul (toZ (-48)) (zMul (cycDen1 d) (zMul (jdP0 d) (cycDen2 d)))))
                  (zMul (jdDz0 d) (zMul (toZ 48) (zMul (cycDen1 d) (zMul (numY01 d) (cycDen0 d))))))
            (zMul (jdDz0 d) (zMul (toZ 48) (numA0A d))) := by
      refine zEq_trans (zEq_symm (zMul_add (jdDz0 d) _ _)) (zMul_congr (zEq_refl _) ?_)
      have hneg : zEq (zMul (toZ (-48)) (zMul (cycDen1 d) (zMul (jdP0 d) (cycDen2 d))))
                      (zNeg (zMul (toZ 48) (zMul (cycDen1 d) (zMul (jdP0 d) (cycDen2 d))))) :=
        zEq_trans (zMul_congr (rfl : zEq (toZ (-48)) (zNeg (toZ 48))) (zEq_refl _)) (zMul_neg_l (toZ 48) _)
      refine zEq_trans (zAdd_congr hneg (zEq_refl _)) (zEq_trans (zAdd_comm _ _) ?_)
      exact zEq_trans (zEq_symm (zMul_sub (toZ 48) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (zMul_sub (cycDen1 d) _ _)))
    have hdz1_sum :
        zEq (zAdd (zMul (jdDz1 d) (zMul (toZ 48) (zMul (cycDen0 d) (zMul (jdP1 d) (cycDen2 d)))))
                  (zMul (jdDz1 d) (zMul (toZ (-48)) (zMul (cycDen0 d) (zMul (numZ01 d) (cycDen1 d))))))
            (zMul (jdDz1 d) (zMul (toZ 48) (numA1A d))) := by
      refine zEq_trans (zEq_symm (zMul_add (jdDz1 d) _ _)) (zMul_congr (zEq_refl _) ?_)
      have hneg : zEq (zMul (toZ (-48)) (zMul (cycDen0 d) (zMul (numZ01 d) (cycDen1 d))))
                      (zNeg (zMul (toZ 48) (zMul (cycDen0 d) (zMul (numZ01 d) (cycDen1 d))))) :=
        zEq_trans (zMul_congr (rfl : zEq (toZ (-48)) (zNeg (toZ 48))) (zEq_refl _)) (zMul_neg_l (toZ 48) _)
      refine zEq_trans (zAdd_congr (zEq_refl _) hneg) ?_
      exact zEq_trans (zEq_symm (zMul_sub (toZ 48) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (zMul_sub (cycDen0 d) _ _)))
    -- Regroup (a0 + x0) + ((a1 + y1) + (a2 + (x2 + y2))) = (a0 + (a1 + a2)) + ((x0 + x2) + (y1 + y2))
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)) (zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr hdenA_sum ?_))
    have hsw3 (x0 y1 x2 y2 : Z) : zEq (zAdd x0 (zAdd y1 (zAdd x2 y2))) (zAdd (zAdd x0 x2) (zAdd y1 y2)) := by
      refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr (zAdd_comm y1 x2) (zEq_refl _)))) ?_
      exact zEq_trans (zAdd_congr (zEq_refl _) (zAdd_assoc x2 y1 y2)) (zEq_symm (zAdd_assoc x0 x2 _))
    exact zEq_trans (hsw3 _ _ _ _) (zAdd_congr hdz0_sum hdz1_sum)

private theorem comboB_identity (d : JointDist) (hv : jdValid d)
    (h1 : zLt (0, 0) (cycDen1 d)) (h3 : zLt (0, 0) (cycDen3 d)) :
    let w0_1 := jdCycleWalk d true [true] 0 1; let w1_1 := jdCycleWalk d true [true] 1 0
    let w0_3 := jdCycleWalk d true [false, false, true] 0 1; let w1_3 := jdCycleWalk d true [false, false, true] 1 0
    let c1 := (jdCycleWalk d true [true] w0_1.1 w1_1.2.1).2.2
    let c3 := (jdCycleWalk d true [false, false, true] w0_3.1 w1_3.2.1).2.2
    let d1 := 1 * (w0_1.1 + w1_1.2.1) * d.D ^ 1
    let d3 := 3 * (w0_3.1 + w1_3.2.1) * d.D ^ 3
    -- Weights: k1 = D^2 * Den3, k3 = Den1!
    -- k1*d1 = D^3*Den1*Den3 = D^2*denB, k3*d3 = 3*D^3*Den1*Den3 = 3*D^2*denB -> sum = 4*D^2*denB!
    -- k1*c1 + k3*c3 = 4*D * (3*D*denB + dz0*numA0B + dz1*numA1B)!
    IsInvCycle d [true] w0_1.1 w1_1.2.1 ∧
    IsInvCycle d [false, false, true] w0_3.1 w1_3.2.1 ∧
    zEq (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen3 d)) (zOfNat d1)) (zMul (zMul (jdD d) (jdD d)) (denB d)) ∧
    zEq (zMul (cycDen1 d) (zOfNat d3)) (zMul (3, 0) (zMul (zMul (jdD d) (jdD d)) (denB d))) ∧
    zEq (zAdd (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen3 d)) (zOfNat c1))
              (zMul (cycDen1 d) (zOfNat c3)))
        (zMul (4, 0) (zMul (jdD d)
          (zAdd (zMul (3, 0) (zMul (jdD d) (denB d)))
                (zAdd (zMul (jdDz0 d) (numA0B d)) (zMul (jdDz1 d) (numA1B d)))))) := by
  dsimp only
  obtain ⟨hi1, hN1, hc1⟩ := inv_c1_cost d hv h1
  obtain ⟨hi3, hN3, hc3⟩ := inv_c3_cost d hv h3
  refine ⟨hi1, hi3, ?_, ?_, ?_⟩
  · have hd1 : zEq (zOfNat (1 * ((jdCycleWalk d true [true] 0 1).1 + (jdCycleWalk d true [true] 1 0).2.1) * d.D ^ 1))
                   (zMul (cycDen1 d) (jdD d)) := by
      rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zMul_congr hN1 (zEq_refl _))
    refine zEq_trans (zMul_congr (zEq_refl _) hd1) (zEq_trans (zMul_assoc _ (cycDen3 d) _) (zMul_congr (zEq_refl _) ?_))
    exact zEq_trans (zMul_comm (cycDen3 d) _) (zEq_trans (zMul_assoc (cycDen1 d) (jdD d) (cycDen3 d)) (zMul_swap_mid (cycDen1 d) (jdD d) (cycDen3 d)))
  · have hd3 : zEq (zOfNat (3 * ((jdCycleWalk d true [false, false, true] 0 1).1 + (jdCycleWalk d true [false, false, true] 1 0).2.1) * d.D ^ 3))
                   (zMul (3, 0) (zMul (cycDen3 d) (zMul (jdD d) (zMul (jdD d) (jdD d))))) := by
      rw [assoc2]
      exact zEq_trans (zEq_symm (zMul_ofNat 3 _))
        (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_ofNat _ _)) (zMul_congr hN3 (zPow_D3 d))))
    refine zEq_trans (zMul_congr (zEq_refl _) hd3) (zEq_trans (zMul_swap_mid (cycDen1 d) (3, 0) _) (zMul_congr (zEq_refl _) ?_))
    refine zEq_trans (zMul_swap_mid (cycDen1 d) (cycDen3 d) _) ?_
    refine zEq_trans (zEq_symm (zMul_assoc (cycDen3 d) (cycDen1 d) _)) ?_
    refine zEq_trans (zMul_comm _ _) (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) ?_)
    exact zEq_trans (zMul_assoc (zMul (jdD d) (jdD d)) (jdD d) _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_comm _ _)))
  · suffices h12 : zEq (zMul (12, 0)
                         (zAdd (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen3 d)) (zOfNat (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2))
                               (zMul (cycDen1 d) (zOfNat (jdCycleWalk d true [false, false, true] (jdCycleWalk d true [false, false, true] 0 1).1 (jdCycleWalk d true [false, false, true] 1 0).2.1).2.2))))
                       (zMul (12, 0) (zMul (4, 0) (zMul (jdD d)
                         (zAdd (zMul (3, 0) (zMul (jdD d) (denB d)))
                               (zAdd (zMul (jdDz0 d) (numA0B d)) (zMul (jdDz1 d) (numA1B d))))))) by
      have hle1 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq h12)
      have hle2 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq (zEq_symm h12))
      exact Nat.le_antisymm hle1 hle2
    let c1 := (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2
    let c3 := (jdCycleWalk d true [false, false, true] (jdCycleWalk d true [false, false, true] 0 1).1 (jdCycleWalk d true [false, false, true] 1 0).2.1).2.2
    have hD12_1 : zEq (zMul (12, 0) (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen3 d)) (zOfNat c1)))
                      (zMul (jdD d)
                        (zAdd (zMul (denB d) (zAdd (zMul (jdD d) (toZ 12)) (zMul (jdZ01 d) (toZ 48))))
                              (zMul (jdDz1 d) (zMul (toZ 48) (zMul (jdD d) (zMul (jdP1 d) (cycDen3 d))))))) := by
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_ofNat 12 c1) hc1)) ?_)
      refine zEq_trans (zMul_congr (zMul_assoc (jdD d) (jdD d) (cycDen3 d)) (zEq_refl _)) (zEq_trans (zMul_assoc (jdD d) _ _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_)
      · refine zEq_trans (zEq_symm (zMul_assoc _ (cycDen1 d) _)) (zMul_congr ?_ (zEq_refl _))
        exact zEq_trans (zMul_assoc (jdD d) (cycDen3 d) (cycDen1 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
      · refine zEq_trans (zMul_swap_mid _ (jdDz1 d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_swap_mid _ (toZ 48) _) (zMul_congr (zEq_refl _) ?_)
        exact zEq_trans (zMul_assoc (jdD d) (cycDen3 d) (jdP1 d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    have hD12_3 : zEq (zMul (12, 0) (zMul (cycDen1 d) (zOfNat c3)))
                      (zMul (jdD d)
                        (zAdd (zMul (denB d) (zAdd (zMul (jdD d) (toZ 132)) (zMul (jdZ01 d) (toZ (-48)))))
                              (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (numA0B d)))
                                    (zMul (jdDz1 d) (zMul (toZ (-48)) (zMul (jdD d) (zMul (numZB d) (cycDen1 d)))))))) := by
      have h12_34 : zEq (zMul (12, 0) (zOfNat c3)) (zMul (3, 0) (zOfNat (4 * c3))) := by
        refine zEq_trans (zMul_ofNat 12 c3) (zEq_trans ?_ (zEq_symm (zMul_ofNat 3 (4 * c3))))
        rw [← assoc2 3 4 c3]; exact zEq_refl _
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans h12_34 (zMul_congr (zEq_refl _) hc3))) ?_)
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (3, 0) (jdD d) _)) (zEq_trans (zMul_swap_mid _ (jdD d) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_swap_mid _ (3, 0) _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)))
      · refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_swap_mid (cycDen1 d) (jdD d) (cycDen3 d)) (zEq_refl _)))) ?_
        refine zEq_trans (zMul_swap_mid (3, 0) (denB d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)
        · exact zEq_trans (zMul_swap_mid (3, 0) (jdD d) _) (zMul_congr (zEq_refl _) rfl)
        · exact zEq_trans (zMul_swap_mid (3, 0) (jdZ01 d) _) (zMul_congr (zEq_refl _) rfl)
      · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz0 d) _)) (zEq_trans (zMul_swap_mid (3, 0) (jdDz0 d) _) (zMul_congr (zEq_refl _) ?_))
          exact zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ 16) _))
            (zEq_trans (zEq_symm (zMul_assoc (3, 0) (toZ 16) _)) (zMul_congr rfl (zEq_refl _)))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz1 d) _)) (zEq_trans (zMul_swap_mid (3, 0) (jdDz1 d) _) (zMul_congr (zEq_refl _) ?_))
          refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ (-16)) _)) (zEq_trans (zEq_symm (zMul_assoc (3, 0) (toZ (-16)) _)) (zMul_congr rfl ?_))
          exact zEq_trans (zMul_swap_mid (cycDen1 d) (jdD d) (numZB d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    refine zEq_trans (zMul_add (12, 0) _ _) (zEq_trans (zAdd_congr hD12_1 hD12_3) (zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) ?_))
    have hR : zEq (zMul (12, 0) (zMul (4, 0) (zMul (jdD d)
                    (zAdd (zMul (3, 0) (zMul (jdD d) (denB d)))
                          (zAdd (zMul (jdDz0 d) (numA0B d)) (zMul (jdDz1 d) (numA1B d)))))))
                  (zMul (jdD d)
                    (zAdd (zMul (denB d) (zMul (jdD d) (toZ 144)))
                          (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (numA0B d)))
                                (zMul (jdDz1 d) (zMul (toZ 48) (numA1B d)))))) := by
      refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (4, 0) _)) (zEq_trans (zMul_swap_mid (48, 0) (jdD d) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ (zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ ?_)))
      · exact zEq_trans (zEq_symm (zMul_assoc (48, 0) (3, 0) _))
          (zEq_trans (zMul_comm (144, 0) _) (zEq_trans (zMul_assoc (jdD d) (denB d) (toZ 144)) (zMul_swap_mid (jdD d) (denB d) (toZ 144))))
      · exact zMul_swap_mid (48, 0) (jdDz0 d) (numA0B d)
      · exact zMul_swap_mid (48, 0) (jdDz1 d) (numA1B d)
    refine zEq_trans ?_ (zEq_symm hR)
    apply zMul_congr (zEq_refl (jdD d))
    refine zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_add (denB d) _ _)) (zMul_congr (zEq_refl _) ?_)
      have h01 : zEq (zAdd (zMul (jdZ01 d) (toZ 48)) (zMul (jdZ01 d) (toZ (-48)))) (0, 0) :=
        zEq_trans (zEq_symm (zMul_add (jdZ01 d) _ _)) (zEq_trans (zMul_congr (zEq_refl _) (rfl : zEq (zAdd (toZ 48) (toZ (-48))) (0, 0))) (zMul_zero_r _))
      exact zEq_trans (zAdd_swap4 _ _ _ _)
        (zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) (zMul_congr (zEq_refl _) rfl)) h01) (zAdd_zero_r _))
    · refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) ?_))
      refine zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zMul_add (jdDz1 d) _ _)) (zMul_congr (zEq_refl _) ?_))
      have hneg : zEq (zMul (toZ (-48)) (zMul (jdD d) (zMul (numZB d) (cycDen1 d))))
                      (zNeg (zMul (toZ 48) (zMul (jdD d) (zMul (numZB d) (cycDen1 d))))) :=
        zEq_trans (zMul_congr (rfl : zEq (toZ (-48)) (zNeg (toZ 48))) (zEq_refl _)) (zMul_neg_l (toZ 48) _)
      exact zEq_trans (zAdd_congr (zEq_refl _) hneg)
        (zEq_trans (zEq_symm (zMul_sub (toZ 48) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (zMul_sub (jdD d) _ _))))

private theorem comboC_identity (d : JointDist) (hv : jdValid d)
    (h0 : zLt (0, 0) (cycDen0 d)) (h4 : zLt (0, 0) (cycDen4 d)) :
    let w0_0 := jdCycleWalk d false [false] 0 1; let w1_0 := jdCycleWalk d false [false] 1 0
    let w0_4 := jdCycleWalk d true [false, true, true] 0 1; let w1_4 := jdCycleWalk d true [false, true, true] 1 0
    let c0 := (jdCycleWalk d false [false] w0_0.1 w1_0.2.1).2.2
    let c4 := (jdCycleWalk d true [false, true, true] w0_4.1 w1_4.2.1).2.2
    let d0 := 1 * (w0_0.1 + w1_0.2.1) * d.D ^ 1
    let d4 := 3 * (w0_4.1 + w1_4.2.1) * d.D ^ 3
    -- Weights: k0 = D^2 * Den4, k4 = Den0!
    -- k0*d0 = D^3*denC, k4*d4 = 3*D^3*denC -> sum = 4*D^3*denC!
    -- k0*c0 + k4*c4 = 4*D^2 * (3*D*denC + dz0*numA0C + dz1*numA1C)!
    IsInvCycle d [false] w0_0.1 w1_0.2.1 ∧
    IsInvCycle d [false, true, true] w0_4.1 w1_4.2.1 ∧
    zEq (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen4 d)) (zOfNat d0)) (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (denC d)) ∧
    zEq (zMul (cycDen0 d) (zOfNat d4)) (zMul (3, 0) (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (denC d))) ∧
    zEq (zAdd (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen4 d)) (zOfNat c0))
              (zMul (cycDen0 d) (zOfNat c4)))
        (zMul (4, 0) (zMul (zMul (jdD d) (jdD d))
          (zAdd (zMul (3, 0) (zMul (jdD d) (denC d)))
                (zAdd (zMul (jdDz0 d) (numA0C d)) (zMul (jdDz1 d) (numA1C d)))))) := by
  dsimp only
  obtain ⟨hi0, hN0, hc0⟩ := inv_c0_cost d hv h0
  obtain ⟨hi4, hN4, hc4⟩ := inv_c4_cost d hv h4
  refine ⟨hi0, hi4, ?_, ?_, ?_⟩
  · have hd0 : zEq (zOfNat (1 * ((jdCycleWalk d false [false] 0 1).1 + (jdCycleWalk d false [false] 1 0).2.1) * d.D ^ 1))
                   (zMul (cycDen0 d) (jdD d)) := by
      rw [Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact zEq_trans (zEq_symm (zMul_ofNat _ d.D)) (zMul_congr hN0 (zEq_refl _))
    refine zEq_trans (zMul_congr (zEq_refl _) hd0) (zEq_trans (zMul_assoc _ (cycDen4 d) _) ?_)
    refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm _ _) (zEq_trans (zMul_assoc (cycDen0 d) (jdD d) (cycDen4 d)) (zMul_swap_mid (cycDen0 d) (jdD d) (cycDen4 d))))) ?_
    exact zEq_trans (zEq_symm (zMul_assoc (zMul (jdD d) (jdD d)) (jdD d) (denC d))) (zMul_congr (zMul_assoc (jdD d) (jdD d) (jdD d)) (zEq_refl _))
  · have hd4 : zEq (zOfNat (3 * ((jdCycleWalk d true [false, true, true] 0 1).1 + (jdCycleWalk d true [false, true, true] 1 0).2.1) * d.D ^ 3))
                   (zMul (3, 0) (zMul (cycDen4 d) (zMul (jdD d) (zMul (jdD d) (jdD d))))) := by
      rw [assoc2]
      exact zEq_trans (zEq_symm (zMul_ofNat 3 _))
        (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_ofNat _ _)) (zMul_congr hN4 (zPow_D3 d))))
    refine zEq_trans (zMul_congr (zEq_refl _) hd4) (zEq_trans (zMul_swap_mid (cycDen0 d) (3, 0) _) (zMul_congr (zEq_refl _) ?_))
    exact zEq_trans (zEq_symm (zMul_assoc (cycDen0 d) (cycDen4 d) _)) (zMul_comm (denC d) _)
  · suffices h12 : zEq (zMul (12, 0)
                         (zAdd (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen4 d)) (zOfNat (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2))
                               (zMul (cycDen0 d) (zOfNat (jdCycleWalk d true [false, true, true] (jdCycleWalk d true [false, true, true] 0 1).1 (jdCycleWalk d true [false, true, true] 1 0).2.1).2.2))))
                       (zMul (12, 0) (zMul (4, 0) (zMul (zMul (jdD d) (jdD d))
                         (zAdd (zMul (3, 0) (zMul (jdD d) (denC d)))
                               (zAdd (zMul (jdDz0 d) (numA0C d)) (zMul (jdDz1 d) (numA1C d))))))) by
      have hle1 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq h12)
      have hle2 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 12)) (zLe_of_zEq (zEq_symm h12))
      exact Nat.le_antisymm hle1 hle2
    let c0 := (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2
    let c4 := (jdCycleWalk d true [false, true, true] (jdCycleWalk d true [false, true, true] 0 1).1 (jdCycleWalk d true [false, true, true] 1 0).2.1).2.2
    have hD12_0 : zEq (zMul (12, 0) (zMul (zMul (zMul (jdD d) (jdD d)) (cycDen4 d)) (zOfNat c0)))
                      (zMul (zMul (jdD d) (jdD d))
                        (zAdd (zMul (denC d) (zAdd (zMul (jdD d) (toZ 60)) (zMul (jdZ00 d) (toZ (-48)))))
                              (zMul (jdDz0 d) (zMul (toZ (-48)) (zMul (jdP0 d) (cycDen4 d)))))) := by
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_ofNat 12 c0) hc0)) ?_)
      refine zEq_trans (zMul_assoc (zMul (jdD d) (jdD d)) (cycDen4 d) _) (zMul_congr (zEq_refl _) ?_)
      refine zEq_trans (zMul_add (cycDen4 d) _ _) (zAdd_congr ?_ ?_)
      · exact zEq_trans (zEq_symm (zMul_assoc (cycDen4 d) (cycDen0 d) _)) (zMul_congr (zMul_comm _ _) (zEq_refl _))
      · refine zEq_trans (zMul_swap_mid (cycDen4 d) (jdDz0 d) _) (zMul_congr (zEq_refl _) ?_)
        exact zEq_trans (zMul_swap_mid (cycDen4 d) (toZ (-48)) _) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    have hD12_4 : zEq (zMul (12, 0) (zMul (cycDen0 d) (zOfNat c4)))
                      (zMul (zMul (jdD d) (jdD d))
                        (zAdd (zMul (denC d) (zAdd (zMul (jdD d) (toZ 84)) (zMul (jdZ00 d) (toZ 48))))
                              (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (zMul (numYC d) (cycDen0 d))))
                                    (zMul (jdDz1 d) (zMul (toZ 48) (numA1C d)))))) := by
      have h12_34 : zEq (zMul (12, 0) (zOfNat c4)) (zMul (3, 0) (zOfNat (4 * c4))) := by
        refine zEq_trans (zMul_ofNat 12 c4) (zEq_trans ?_ (zEq_symm (zMul_ofNat 3 (4 * c4))))
        rw [← assoc2 3 4 c4]; exact zEq_refl _
      refine zEq_trans (zMul_swap_mid (12, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans h12_34 (zMul_congr (zEq_refl _) hc4))) ?_)
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (3, 0) (zMul (jdD d) (jdD d)) _)) (zEq_trans (zMul_swap_mid _ (zMul (jdD d) (jdD d)) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_swap_mid _ (3, 0) _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)))
      · refine zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc (cycDen0 d) (cycDen4 d) _))) ?_
        refine zEq_trans (zMul_swap_mid (3, 0) (denC d) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)
        · exact zEq_trans (zMul_swap_mid (3, 0) (jdD d) _) (zMul_congr (zEq_refl _) (by dsimp [zEq, zMul, toZ]))
        · exact zEq_trans (zMul_swap_mid (3, 0) (jdZ00 d) _) (zMul_congr (zEq_refl _) (by dsimp [zEq, zMul, toZ]))
      · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz0 d) _)) (zEq_trans (zMul_swap_mid (3, 0) (jdDz0 d) _) (zMul_congr (zEq_refl _) ?_))
          exact zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ 16) _))
            (zEq_trans (zEq_symm (zMul_assoc (3, 0) (toZ 16) _)) (zMul_congr (by dsimp [zEq, zMul, toZ]) (zMul_comm _ _)))
        · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (jdDz1 d) _)) (zEq_trans (zMul_swap_mid (3, 0) (jdDz1 d) _) (zMul_congr (zEq_refl _) ?_))
          refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (toZ 16) _)) (zEq_trans (zEq_symm (zMul_assoc (3, 0) (toZ 16) _)) (zMul_congr (by dsimp [zEq, zMul, toZ]) ?_))
          exact zEq_trans (zMul_swap_mid (cycDen0 d) (jdD d) (numZC d)) (zMul_congr (zEq_refl _) (zMul_comm _ _))
    refine zEq_trans (zMul_add (12, 0) _ _) (zEq_trans (zAdd_congr hD12_0 hD12_4) (zEq_trans (zEq_symm (zMul_add (zMul (jdD d) (jdD d)) _ _)) ?_))
    have hR : zEq (zMul (12, 0) (zMul (4, 0) (zMul (zMul (jdD d) (jdD d))
                    (zAdd (zMul (3, 0) (zMul (jdD d) (denC d)))
                          (zAdd (zMul (jdDz0 d) (numA0C d)) (zMul (jdDz1 d) (numA1C d)))))))
                  (zMul (zMul (jdD d) (jdD d))
                    (zAdd (zMul (denC d) (zMul (jdD d) (toZ 144)))
                          (zAdd (zMul (jdDz0 d) (zMul (toZ 48) (numA0C d)))
                                (zMul (jdDz1 d) (zMul (toZ 48) (numA1C d)))))) := by
      refine zEq_trans (zEq_symm (zMul_assoc (12, 0) (4, 0) _)) (zEq_trans (zMul_swap_mid (48, 0) (zMul (jdD d) (jdD d)) _) (zMul_congr (zEq_refl _) ?_))
      refine zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ (zEq_trans (zMul_add (48, 0) _ _) (zAdd_congr ?_ ?_)))
      · exact zEq_trans (zEq_symm (zMul_assoc (48, 0) (3, 0) _))
          (zEq_trans (zMul_comm (144, 0) _) (zEq_trans (zMul_assoc (jdD d) (denC d) (toZ 144)) (zMul_swap_mid (jdD d) (denC d) (toZ 144))))
      · exact zMul_swap_mid (48, 0) (jdDz0 d) (numA0C d)
      · exact zMul_swap_mid (48, 0) (jdDz1 d) (numA1C d)
    refine zEq_trans ?_ (zEq_symm hR)
    apply zMul_congr (zEq_refl (zMul (jdD d) (jdD d)))
    refine zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr ?_ ?_)
    · refine zEq_trans (zEq_symm (zMul_add (denC d) _ _)) (zMul_congr (zEq_refl _) ?_)
      have h00 : zEq (zAdd (zMul (jdZ00 d) (toZ (-48))) (zMul (jdZ00 d) (toZ 48))) (0, 0) :=
        zEq_trans (zEq_symm (zMul_add (jdZ00 d) _ _)) (zEq_trans (zMul_congr (zEq_refl _) (rfl : zEq (zAdd (toZ (-48)) (toZ 48)) (0, 0))) (zMul_zero_r _))
      exact zEq_trans (zAdd_swap4 _ _ _ _)
        (zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zMul_add (jdD d) _ _)) (zMul_congr (zEq_refl _) rfl)) h00) (zAdd_zero_r _))
    · refine zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr ?_ (zEq_refl _))
      refine zEq_trans (zEq_symm (zMul_add (jdDz0 d) _ _)) (zMul_congr (zEq_refl _) ?_)
      have hneg : zEq (zMul (toZ (-48)) (zMul (jdP0 d) (cycDen4 d)))
                      (zNeg (zMul (toZ 48) (zMul (jdP0 d) (cycDen4 d)))) :=
        zEq_trans (zMul_congr (rfl : zEq (toZ (-48)) (zNeg (toZ 48))) (zEq_refl _)) (zMul_neg_l (toZ 48) _)
      exact zEq_trans (zAdd_congr hneg (zEq_refl _))
        (zEq_trans (zAdd_comm _ _) (zEq_symm (zMul_sub (toZ 48) _ _)))

private theorem comboD_identity (d : JointDist) (hv : jdValid d) (h5 : zLt (0, 0) (cycDen5 d)) :
    let w0_5 := jdCycleWalk d true [false, false, true, true] 0 1
    let w1_5 := jdCycleWalk d true [false, false, true, true] 1 0
    let c5 := (jdCycleWalk d true [false, false, true, true] w0_5.1 w1_5.2.1).2.2
    let d5 := 4 * (w0_5.1 + w1_5.2.1) * d.D ^ 4
    IsInvCycle d [false, false, true, true] w0_5.1 w1_5.2.1 ∧
    zEq (zOfNat d5) (zMul (4, 0) (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (denD d))) ∧
    zEq (zOfNat c5)
        (zMul (4, 0) (zMul (zMul (jdD d) (jdD d))
          (zAdd (zMul (3, 0) (zMul (jdD d) (denD d)))
                (zAdd (zMul (jdDz0 d) (numA0D d)) (zMul (jdDz1 d) (numA1D d)))))) := by
  dsimp only
  obtain ⟨hi5, hN5, hc5⟩ := inv_c5_cost d hv h5
  refine ⟨hi5, ?_, ?_⟩
  · rw [assoc2]
    refine zEq_trans (zEq_symm (zMul_ofNat 4 _)) (zMul_congr (zEq_refl _) ?_)
    refine zEq_trans (zEq_symm (zMul_ofNat _ _)) (zEq_trans (zMul_congr hN5 (zPow_D4 d)) ?_)
    -- cycDen5 * ((D*D)*(D*D)) = (D*(D*D))*(D*cycDen5)
    have hD4 : zEq (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)))
                   (zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdD d)) :=
      zEq_trans (zEq_symm (zMul_assoc _ (jdD d) (jdD d))) (zMul_congr (zMul_assoc (jdD d) (jdD d) (jdD d)) (zEq_refl _))
    exact zEq_trans (zMul_comm _ _) (zEq_trans (zMul_congr hD4 (zEq_refl _)) (zMul_assoc _ _ _))
  · suffices h3 : zEq (zOfNat (3 * (jdCycleWalk d true [false, false, true, true] (jdCycleWalk d true [false, false, true, true] 0 1).1 (jdCycleWalk d true [false, false, true, true] 1 0).2.1).2.2))
                      (zMul (3, 0) (zMul (4, 0) (zMul (zMul (jdD d) (jdD d))
                        (zAdd (zMul (3, 0) (zMul (jdD d) (denD d)))
                              (zAdd (zMul (jdDz0 d) (numA0D d)) (zMul (jdDz1 d) (numA1D d))))))) by
      have h3' : zEq (zMul (3, 0) (zOfNat _)) _ := zEq_trans (zMul_ofNat 3 _) h3
      have hle1 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 3)) (zLe_of_zEq h3')
      have hle2 := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 3)) (zLe_of_zEq (zEq_symm h3'))
      exact Nat.le_antisymm hle1 hle2
    refine zEq_trans hc5 ?_
    refine zEq_trans ?_ (zMul_assoc (3, 0) (4, 0) _)
    refine zEq_trans ?_ (zMul_swap_mid (zMul (jdD d) (jdD d)) (12, 0) _)
    apply zMul_congr (zEq_refl (zMul (jdD d) (jdD d)))
    refine zEq_trans ?_ (zEq_symm (zMul_add (12, 0) _ _))
    apply zAdd_congr
    · refine zEq_trans (zEq_symm (zMul_assoc (denD d) (jdD d) (toZ 36))) ?_
      refine zEq_trans (zMul_comm _ (toZ 36)) (zEq_trans (zMul_congr (rfl : zEq (toZ 36) (zMul (12, 0) (3, 0))) (zEq_refl _)) ?_)
      exact zEq_trans (zMul_assoc (12, 0) (3, 0) _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_comm _ _)))
    · refine zEq_trans ?_ (zEq_symm (zMul_add (12, 0) _ _))
      exact zAdd_congr (zMul_swap_mid (jdDz0 d) (12, 0) (numA0D d)) (zMul_swap_mid (jdDz1 d) (12, 0) (numA1D d))

/-! ## Section 3 (Part A): Exact `ℤ[√3]` Ring, 4-Quadrant Polynomial Factorization & `B_loc` Proof -/

/-- Exact element of `ℤ[√3]`: `(a, b)` represents `a + b·√3` with `a, b : Z`. -/
abbrev Z3 := Z × Z

def z3Zero : Z3 := ((0, 0), (0, 0))
def z3One  : Z3 := ((1, 0), (0, 0))
def z3OfZ (a : Z) : Z3 := (a, (0, 0))
def z3OfInt (a b : Int) : Z3 := (toZ a, toZ b)
def z3Eq  (x y : Z3) : Prop := zEq x.1 y.1 ∧ zEq x.2 y.2
def z3Add (x y : Z3) : Z3 := (zAdd x.1 y.1, zAdd x.2 y.2)
def z3Neg (x : Z3) : Z3 := (zNeg x.1, zNeg x.2)
def z3Sub (x y : Z3) : Z3 := (zSub x.1 y.1, zSub x.2 y.2)
def z3Mul (x y : Z3) : Z3 :=
  (zAdd (zMul x.1 y.1) (zMul (3, 0) (zMul x.2 y.2)),
   zAdd (zMul x.1 y.2) (zMul x.2 y.1))

def z3Pow (x : Z3) : Nat → Z3
  | 0 => z3One
  | k + 1 => z3Mul x (z3Pow x k)

/-- Constructive `a + b√3 ≥ 0` in `ℤ[√3]` (0 axioms, no `Real`, no `sqrt`). -/
def z3NonNeg (x : Z3) : Prop :=
  (zLe (0, 0) x.1 ∧ zLe (0, 0) x.2) ∨
  (zLe (0, 0) x.1 ∧ zLe (zMul (3, 0) (zMul x.2 x.2)) (zMul x.1 x.1)) ∨
  (zLe (0, 0) x.2 ∧ zLe (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2)))

/-- Constructive `a + b√3 > 0` in `ℤ[√3]`. -/
def z3Pos (x : Z3) : Prop :=
  (zLt (0, 0) x.1 ∧ zLe (0, 0) x.2) ∨
  (zLe (0, 0) x.1 ∧ zLt (0, 0) x.2) ∨
  (zLt (0, 0) x.1 ∧ zLt (zMul (3, 0) (zMul x.2 x.2)) (zMul x.1 x.1)) ∨
  (zLt (0, 0) x.2 ∧ zLt (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2)))

def z3AbsLe (x b : Z3) : Prop :=
  z3NonNeg (z3Add b x) ∧ z3NonNeg (z3Sub b x)

private theorem z3Eq_refl (x : Z3) : z3Eq x x := ⟨zEq_refl _, zEq_refl _⟩
private theorem z3Eq_symm {x y : Z3} (h : z3Eq x y) : z3Eq y x := ⟨zEq_symm h.1, zEq_symm h.2⟩
private theorem z3Eq_trans {x y z : Z3} (h1 : z3Eq x y) (h2 : z3Eq y z) : z3Eq x z :=
  ⟨zEq_trans h1.1 h2.1, zEq_trans h1.2 h2.2⟩
private theorem z3Add_comm (x y : Z3) : z3Eq (z3Add x y) (z3Add y x) :=
  ⟨zAdd_comm _ _, zAdd_comm _ _⟩
private theorem z3Add_assoc (x y z : Z3) : z3Eq (z3Add (z3Add x y) z) (z3Add x (z3Add y z)) :=
  ⟨zAdd_assoc _ _ _, zAdd_assoc _ _ _⟩
private theorem z3Add_zero_r (x : Z3) : z3Eq (z3Add x z3Zero) x := ⟨zAdd_zero_r _, zAdd_zero_r _⟩
private theorem z3Add_zero_l (x : Z3) : z3Eq (z3Add z3Zero x) x := ⟨zAdd_zero_l _, zAdd_zero_l _⟩
private theorem z3Add_congr {x x' y y' : Z3} (hx : z3Eq x x') (hy : z3Eq y y') :
    z3Eq (z3Add x y) (z3Add x' y') := ⟨zAdd_congr hx.1 hy.1, zAdd_congr hx.2 hy.2⟩
private theorem z3Neg_congr {x x' : Z3} (hx : z3Eq x x') : z3Eq (z3Neg x) (z3Neg x') :=
  ⟨zNeg_congr hx.1, zNeg_congr hx.2⟩
private theorem z3Sub_congr {x x' y y' : Z3} (hx : z3Eq x x') (hy : z3Eq y y') :
    z3Eq (z3Sub x y) (z3Sub x' y') := ⟨zSub_congr hx.1 hy.1, zSub_congr hx.2 hy.2⟩
private theorem z3Mul_congr {x x' y y' : Z3} (hx : z3Eq x x') (hy : z3Eq y y') :
    z3Eq (z3Mul x y) (z3Mul x' y') :=
  ⟨zAdd_congr (zMul_congr hx.1 hy.1) (zMul_congr (zEq_refl _) (zMul_congr hx.2 hy.2)),
   zAdd_congr (zMul_congr hx.1 hy.2) (zMul_congr hx.2 hy.1)⟩
private theorem z3Mul_comm (x y : Z3) : z3Eq (z3Mul x y) (z3Mul y x) :=
  ⟨zAdd_congr (zMul_comm _ _) (zMul_congr (zEq_refl _) (zMul_comm _ _)),
   zEq_trans (zAdd_comm _ _) (zAdd_congr (zMul_comm _ _) (zMul_comm _ _))⟩
private theorem z3Mul_one_l (x : Z3) : z3Eq (z3Mul z3One x) x :=
  ⟨zEq_trans (zAdd_congr (zMul_one_l _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
   zEq_trans (zAdd_congr (zMul_one_l _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
private theorem z3Mul_one_r (x : Z3) : z3Eq (z3Mul x z3One) x :=
  z3Eq_trans (z3Mul_comm x z3One) (z3Mul_one_l x)
private theorem z3Mul_zero_l (x : Z3) : z3Eq (z3Mul z3Zero x) z3Zero :=
  ⟨zEq_trans (zAdd_congr (zMul_zero_l _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
   zEq_trans (zAdd_congr (zMul_zero_l _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
private theorem z3Mul_zero_r (x : Z3) : z3Eq (z3Mul x z3Zero) z3Zero :=
  z3Eq_trans (z3Mul_comm x z3Zero) (z3Mul_zero_l x)
private theorem z3Mul_add (x y z : Z3) : z3Eq (z3Mul x (z3Add y z)) (z3Add (z3Mul x y) (z3Mul x z)) := by
  constructor
  · exact zEq_trans (zAdd_congr (zMul_add _ _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zMul_add _ _ _))) (zAdd_swap4 _ _ _ _)
  · exact zEq_trans (zAdd_congr (zMul_add _ _ _) (zMul_add _ _ _)) (zAdd_swap4 _ _ _ _)
private theorem z3Add_mul (x y z : Z3) : z3Eq (z3Mul (z3Add x y) z) (z3Add (z3Mul x z) (z3Mul y z)) :=
  z3Eq_trans (z3Mul_comm _ z) (z3Eq_trans (z3Mul_add z x y) (z3Add_congr (z3Mul_comm z x) (z3Mul_comm z y)))
private theorem z3Mul_neg_r (x y : Z3) : z3Eq (z3Mul x (z3Neg y)) (z3Neg (z3Mul x y)) :=
  ⟨zAdd_congr (zMul_neg_r _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_neg_r _ _)) (zMul_neg_r _ _)),
   zAdd_congr (zMul_neg_r _ _) (zMul_neg_r _ _)⟩
private theorem z3Mul_neg_l (x y : Z3) : z3Eq (z3Mul (z3Neg x) y) (z3Neg (z3Mul x y)) :=
  z3Eq_trans (z3Mul_comm _ y) (z3Eq_trans (z3Mul_neg_r y x) (z3Neg_congr (z3Mul_comm y x)))
private theorem z3Mul_sub (x y z : Z3) : z3Eq (z3Mul x (z3Sub y z)) (z3Sub (z3Mul x y) (z3Mul x z)) :=
  z3Eq_trans (z3Mul_add x y (z3Neg z)) (z3Add_congr (z3Eq_refl _) (z3Mul_neg_r x z))
private theorem z3Sub_mul (x y z : Z3) : z3Eq (z3Mul (z3Sub x y) z) (z3Sub (z3Mul x z) (z3Mul y z)) :=
  z3Eq_trans (z3Add_mul x (z3Neg y) z) (z3Add_congr (z3Eq_refl _) (z3Mul_neg_l y z))

private theorem z3Mul_assoc (x y z : Z3) : z3Eq (z3Mul (z3Mul x y) z) (z3Mul x (z3Mul y z)) := by
  constructor
  · -- (x1*y1 + 3*x2*y2)*z1 + 3*(x1*y2 + x2*y1)*z2 = x1*(y1*z1 + 3*y2*z2) + 3*x2*(y1*z2 + y2*z1)
    have hL : zEq (zAdd (zMul (zAdd (zMul x.1 y.1) (zMul (3, 0) (zMul x.2 y.2))) z.1)
                        (zMul (3, 0) (zMul (zAdd (zMul x.1 y.2) (zMul x.2 y.1)) z.2)))
                  (zAdd (zAdd (zMul x.1 (zMul y.1 z.1)) (zMul (3, 0) (zMul x.2 (zMul y.2 z.1))))
                        (zAdd (zMul x.1 (zMul (3, 0) (zMul y.2 z.2))) (zMul (3, 0) (zMul x.2 (zMul y.1 z.2))))) := by
      refine zAdd_congr ?_ ?_
      · refine zEq_trans (zAdd_mul _ _ _) (zAdd_congr (zMul_assoc _ _ _) ?_)
        exact zEq_trans (zMul_assoc (3, 0) _ _) (zMul_congr (zEq_refl _) (zMul_assoc _ _ _))
      · refine zEq_trans (zMul_congr (zEq_refl _) (zAdd_mul _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_))
        · exact zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc _ _ _)) (zMul_swap_mid (3, 0) x.1 _)
        · exact zMul_congr (zEq_refl _) (zMul_assoc _ _ _)
    have hR : zEq (zAdd (zMul x.1 (zAdd (zMul y.1 z.1) (zMul (3, 0) (zMul y.2 z.2))))
                        (zMul (3, 0) (zMul x.2 (zAdd (zMul y.1 z.2) (zMul y.2 z.1)))))
                  (zAdd (zAdd (zMul x.1 (zMul y.1 z.1)) (zMul x.1 (zMul (3, 0) (zMul y.2 z.2))))
                        (zAdd (zMul (3, 0) (zMul x.2 (zMul y.2 z.1))) (zMul (3, 0) (zMul x.2 (zMul y.1 z.2))))) :=
      zAdd_congr (zMul_add _ _ _)
        (zEq_trans (zMul_congr (zEq_refl _) (zMul_add _ _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_comm _ _)))
    exact zEq_trans hL (zEq_trans (zAdd_swap4 _ _ _ _) (zEq_symm hR))
  · -- (x1*y1 + 3*x2*y2)*z2 + (x1*y2 + x2*y1)*z1 = x1*(y1*z2 + y2*z1) + x2*(y1*z1 + 3*y2*z2)
    have hL : zEq (zAdd (zMul (zAdd (zMul x.1 y.1) (zMul (3, 0) (zMul x.2 y.2))) z.2)
                        (zMul (zAdd (zMul x.1 y.2) (zMul x.2 y.1)) z.1))
                  (zAdd (zAdd (zMul x.1 (zMul y.1 z.2)) (zMul x.2 (zMul (3, 0) (zMul y.2 z.2))))
                        (zAdd (zMul x.1 (zMul y.2 z.1)) (zMul x.2 (zMul y.1 z.1)))) := by
      refine zAdd_congr ?_ (zEq_trans (zAdd_mul _ _ _) (zAdd_congr (zMul_assoc _ _ _) (zMul_assoc _ _ _)))
      refine zEq_trans (zAdd_mul _ _ _) (zAdd_congr (zMul_assoc _ _ _) ?_)
      exact zEq_trans (zMul_assoc (3, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc _ _ _)) (zMul_swap_mid (3, 0) x.2 _))
    have hR : zEq (zAdd (zMul x.1 (zAdd (zMul y.1 z.2) (zMul y.2 z.1)))
                        (zMul x.2 (zAdd (zMul y.1 z.1) (zMul (3, 0) (zMul y.2 z.2)))))
                  (zAdd (zAdd (zMul x.1 (zMul y.1 z.2)) (zMul x.1 (zMul y.2 z.1)))
                        (zAdd (zMul x.2 (zMul (3, 0) (zMul y.2 z.2))) (zMul x.2 (zMul y.1 z.1)))) :=
      zAdd_congr (zMul_add _ _ _) (zEq_trans (zMul_add _ _ _) (zAdd_comm _ _))
    exact zEq_trans hL (zEq_trans (zAdd_swap4 _ _ _ _) (zEq_symm hR))

private theorem z3Mul_swap_mid (x y z : Z3) : z3Eq (z3Mul x (z3Mul y z)) (z3Mul y (z3Mul x z)) :=
  z3Eq_trans (z3Eq_symm (z3Mul_assoc x y z))
    (z3Eq_trans (z3Mul_congr (z3Mul_comm x y) (z3Eq_refl z)) (z3Mul_assoc y x z))

private theorem z3Pow_add (x : Z3) (m n : Nat) : z3Eq (z3Pow x (m + n)) (z3Mul (z3Pow x m) (z3Pow x n)) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact z3Eq_symm (z3Mul_one_l _)
  | succ m ih =>
    rw [Nat.succ_add]
    exact z3Eq_trans (z3Mul_congr (z3Eq_refl x) ih) (z3Eq_symm (z3Mul_assoc x _ _))

private theorem z3Pow_congr {x y : Z3} (h : z3Eq x y) (k : Nat) : z3Eq (z3Pow x k) (z3Pow y k) := by
  induction k with
  | zero => exact z3Eq_refl _
  | succ k ih => exact z3Mul_congr h ih

private theorem z3OfZ_add (a b : Z) : z3Eq (z3OfZ (zAdd a b)) (z3Add (z3OfZ a) (z3OfZ b)) :=
  ⟨zEq_refl _, rfl⟩
private theorem z3OfZ_sub (a b : Z) : z3Eq (z3OfZ (zSub a b)) (z3Sub (z3OfZ a) (z3OfZ b)) :=
  ⟨zEq_refl _, rfl⟩
private theorem z3OfZ_mul (a b : Z) : z3Eq (z3OfZ (zMul a b)) (z3Mul (z3OfZ a) (z3OfZ b)) :=
  ⟨zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _)),
   zEq_symm (zEq_trans (zAdd_congr (zMul_zero_r _) (zMul_zero_l _)) (zAdd_zero_r _))⟩

/-! ### Constructive Order Properties of `ℤ[√3]` (0 Axioms) -/

private theorem zLe_or_zLt (x y : Z) : zLe x y ∨ zLt y x := by
  cases Nat.le_total (x.1 + y.2) (y.1 + x.2) with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => exact Or.inl (by dsimp [zLe]; rw [heq]; exact Nat.le_refl _)
    | inr hlt => exact Or.inr hlt

private theorem zEq_sq_neg (x : Z) : zEq (zMul (zNeg x) (zNeg x)) (zMul x x) :=
  zEq_trans (zMul_neg_l x (zNeg x)) (zEq_trans (zNeg_congr (zMul_neg_r x x)) (zNeg_neg _))

private theorem zLe_of_sq_le {a b : Z} (_ha : zLe (0, 0) a) (hb : zLe (0, 0) b)
    (hsq : zLe (zMul a a) (zMul b b)) : zLe a b := by
  cases zLe_or_zLt a b with
  | inl h => exact h
  | inr hlt =>
    have h1 : zLt (zMul b b) (zMul a a) := by
      have hba : zLt (0, 0) (zSub a b) := by
        dsimp [zLt, zSub] at hlt ⊢; rw [Nat.zero_add, Nat.add_comm a.2]; exact hlt
      have hab : zLt (0, 0) (zAdd a b) := by
        have ha_pos : zLt (0, 0) a := zLt_of_le_of_lt hb hlt
        exact zLt_of_lt_of_le ha_pos (zLe_congr (zEq_symm (zAdd_zero_r a)) (zEq_refl _) (zLe_add (zLe_refl a) hb))
      have hdiff_pos : zLt (0, 0) (zMul (zSub a b) (zAdd a b)) := zMul_pos_pos hba hab
      have hdiff_eq : zEq (zMul (zSub a b) (zAdd a b)) (zSub (zMul a a) (zMul b b)) := by
        refine zEq_trans (zSub_mul a b (zAdd a b)) (zEq_trans (zSub_congr (zMul_add a a b) (zMul_add b a b)) ?_)
        refine zEq_trans (zSub_congr (zEq_refl _) (zAdd_congr (zMul_comm b a) (zEq_refl _))) ?_
        exact zEq_sub_add_same_m (zMul a a) (zMul a b) (zMul b b)
      have hpos2 := zLt_congr (zEq_refl _) hdiff_eq hdiff_pos
      dsimp [zLt, zSub] at hpos2 ⊢; rw [Nat.zero_add, Nat.add_comm (zMul a a).2] at hpos2; exact hpos2
    exact False.elim (Nat.not_le_of_lt h1 hsq)

private theorem z3NonNeg_congr {x y : Z3} (h : z3Eq x y) (hx : z3NonNeg x) : z3NonNeg y := by
  have h1sq : zEq (zMul x.1 x.1) (zMul y.1 y.1) := zMul_congr h.1 h.1
  have h2sq : zEq (zMul (3, 0) (zMul x.2 x.2)) (zMul (3, 0) (zMul y.2 y.2)) :=
    zMul_congr (zEq_refl _) (zMul_congr h.2 h.2)
  rcases hx with ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zLe_congr (zEq_refl _) h.1 h1, zLe_congr (zEq_refl _) h.2 h2⟩
  · exact Or.inr (Or.inl ⟨zLe_congr (zEq_refl _) h.1 h1, zLe_congr h2sq h1sq hsq⟩)
  · exact Or.inr (Or.inr ⟨zLe_congr (zEq_refl _) h.2 h2, zLe_congr h1sq h2sq hsq⟩)

private theorem z3Pos_congr {x y : Z3} (h : z3Eq x y) (hx : z3Pos x) : z3Pos y := by
  have h1sq : zEq (zMul x.1 x.1) (zMul y.1 y.1) := zMul_congr h.1 h.1
  have h2sq : zEq (zMul (3, 0) (zMul x.2 x.2)) (zMul (3, 0) (zMul y.2 y.2)) :=
    zMul_congr (zEq_refl _) (zMul_congr h.2 h.2)
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zLt_congr (zEq_refl _) h.1 h1, zLe_congr (zEq_refl _) h.2 h2⟩
  · exact Or.inr (Or.inl ⟨zLe_congr (zEq_refl _) h.1 h1, zLt_congr (zEq_refl _) h.2 h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨zLt_congr (zEq_refl _) h.1 h1, zLt_congr h2sq h1sq hsq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨zLt_congr (zEq_refl _) h.2 h2, zLt_congr h1sq h2sq hsq⟩))

private theorem z3Pos_or_neg_nonNeg (x : Z3) : z3Pos x ∨ z3NonNeg (z3Neg x) := by
  cases zLe_or_zLt (0, 0) x.1 with
  | inl h1 =>
    cases zLe_or_zLt (0, 0) x.2 with
    | inl h2 =>
      cases zLe_or_zLt x.1 (0, 0) with
      | inl h1z =>
        cases zLe_or_zLt x.2 (0, 0) with
        | inl h2z => exact Or.inr (Or.inl ⟨zLe_neg h1z, zLe_neg h2z⟩)
        | inr h2p => exact Or.inl (Or.inr (Or.inl ⟨h1, h2p⟩))
      | inr h1p => exact Or.inl (Or.inl ⟨h1p, h2⟩)
    | inr h2n =>
      cases zLe_or_zLt (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2)) with
      | inl hle =>
        exact Or.inr (Or.inr (Or.inr ⟨zLe_neg (zLe_of_zLt h2n),
          zLe_congr (zEq_symm (zEq_sq_neg x.1)) (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg x.2))) hle⟩))
      | inr hlt =>
        have h1p : zLt (0, 0) x.1 := by
          cases zLe_or_zLt x.1 (0, 0) with
          | inr hp => exact hp
          | inl hz =>
            have hx1 : zEq x.1 (0, 0) := Nat.le_antisymm hz h1
            have h0lt : zLt (zMul (3, 0) (zMul x.2 x.2)) (0, 0) :=
              zLt_congr (zEq_refl _) (zEq_trans (zMul_congr hx1 hx1) (zMul_zero_r _)) hlt
            have hnn : zLe (0, 0) (zMul (3, 0) (zMul x.2 x.2)) :=
              zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_sq_nonneg x.2)
            exact False.elim (Nat.not_le_of_lt h0lt hnn)
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h1p, hlt⟩)))
  | inr h1n =>
    cases zLe_or_zLt (0, 0) x.2 with
    | inr h2n => exact Or.inr (Or.inl ⟨zLe_neg (zLe_of_zLt h1n), zLe_neg (zLe_of_zLt h2n)⟩)
    | inl h2 =>
      cases zLe_or_zLt (zMul (3, 0) (zMul x.2 x.2)) (zMul x.1 x.1) with
      | inl hle =>
        exact Or.inr (Or.inr (Or.inl ⟨zLe_neg (zLe_of_zLt h1n),
          zLe_congr (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg x.2))) (zEq_symm (zEq_sq_neg x.1)) hle⟩))
      | inr hlt =>
        have h2p : zLt (0, 0) x.2 := by
          cases zLe_or_zLt x.2 (0, 0) with
          | inr hp => exact hp
          | inl hz =>
            have hx2 : zEq x.2 (0, 0) := Nat.le_antisymm hz h2
            have h0lt : zLt (zMul x.1 x.1) (0, 0) :=
              zLt_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_congr hx2 hx2)) (zMul_zero_r _)) hlt
            exact False.elim (Nat.not_le_of_lt h0lt (zMul_sq_nonneg x.1))
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h2p, hlt⟩)))

private theorem z3NonNeg_of_z3Pos {x : Z3} (h : z3Pos x) : z3NonNeg x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zLe_of_zLt h1, h2⟩
  · exact Or.inl ⟨h1, zLe_of_zLt h2⟩
  · exact Or.inr (Or.inl ⟨zLe_of_zLt h1, zLe_of_zLt hsq⟩)
  · exact Or.inr (Or.inr ⟨zLe_of_zLt h2, zLe_of_zLt hsq⟩)

private theorem z3NonNeg_or_neg (x : Z3) : z3NonNeg x ∨ z3NonNeg (z3Neg x) :=
  match z3Pos_or_neg_nonNeg x with
  | Or.inl hp => Or.inl (z3NonNeg_of_z3Pos hp)
  | Or.inr hn => Or.inr hn

private theorem z3Pos_not_nonNeg_neg {x : Z3} (hp : z3Pos x) (hn : z3NonNeg (z3Neg x)) : False := by
  have h1sq := zEq_sq_neg x.1
  have h2sq : zEq (zMul (3, 0) (zMul (zNeg x.2) (zNeg x.2))) (zMul (3, 0) (zMul x.2 x.2)) :=
    zMul_congr (zEq_refl _) (zEq_sq_neg x.2)
  have hle_of_neg (a : Z) (h : zLe (0, 0) (zNeg a)) : zLe a (0, 0) :=
    zLe_congr (zNeg_neg a) (rfl : zEq (zNeg (0, 0)) (0, 0)) (zLe_neg h)
  rcases hn with ⟨hn1, hn2⟩ | ⟨hn1, hnsq⟩ | ⟨hn2, hnsq⟩
  · have ha := hle_of_neg x.1 hn1; have hb := hle_of_neg x.2 hn2
    rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Nat.not_le_of_lt h1 ha
    · exact Nat.not_le_of_lt h2 hb
    · exact Nat.not_le_of_lt h1 ha
    · exact Nat.not_le_of_lt h2 hb
  · have ha := hle_of_neg x.1 hn1
    have hsq := zLe_congr h2sq h1sq hnsq
    rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, hlt⟩
    · exact Nat.not_le_of_lt h1 ha
    · have h0 : zEq x.1 (0, 0) := Nat.le_antisymm ha h1
      have h3le0 : zLe (zMul (3, 0) (zMul x.2 x.2)) (0, 0) :=
        zLe_congr (zEq_refl _) (zEq_trans (zMul_congr h0 h0) (zMul_zero_r _)) hsq
      have h3pos : zLt (0, 0) (zMul (3, 0) (zMul x.2 x.2)) :=
        zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 3)) (zMul_pos_pos h2 h2)
      exact Nat.not_le_of_lt h3pos h3le0
    · exact Nat.not_le_of_lt h1 ha
    · exact Nat.not_le_of_lt hlt hsq
  · have hb := hle_of_neg x.2 hn2
    have hsq := zLe_congr h1sq h2sq hnsq
    rcases hp with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩
    · have h0 : zEq x.2 (0, 0) := Nat.le_antisymm hb h2
      have hle0 : zLe (zMul x.1 x.1) (0, 0) :=
        zLe_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_congr h0 h0)) (zMul_zero_r _)) hsq
      exact Nat.not_le_of_lt (zMul_pos_pos h1 h1) hle0
    · exact Nat.not_le_of_lt h2 hb
    · exact Nat.not_le_of_lt hlt hsq
    · exact Nat.not_le_of_lt h2 hb

/-- Helper: in `Z`, `A ≥ 0, B ≥ 0, C ≥ 0, E ≥ 0`, `3*B² ≤ A²`, `C² ≤ 3*E²` implies `B*C ≤ A*E`. -/
private theorem z3_cross_le {A B C E : Z}
    (hA : zLe (0, 0) A) (hB : zLe (0, 0) B) (hC : zLe (0, 0) C) (hE : zLe (0, 0) E)
    (hAB : zLe (zMul (3, 0) (zMul B B)) (zMul A A))
    (hCE : zLe (zMul C C) (zMul (3, 0) (zMul E E))) :
    zLe (zMul B C) (zMul A E) := by
  have h1 : zLe (zMul (zMul (3, 0) (zMul B B)) (zMul C C))
                (zMul (zMul A A) (zMul (3, 0) (zMul E E))) :=
    zLe_trans
      (zMul_le_mul_nonneg (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_sq_nonneg B)) hCE)
      (zLe_congr (zMul_comm _ _) (zMul_comm _ _)
        (zMul_le_mul_nonneg (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_sq_nonneg E)) hAB))
  have hL : zEq (zMul (zMul (3, 0) (zMul B B)) (zMul C C))
                (zMul (3, 0) (zMul (zMul B C) (zMul B C))) := by
    refine zEq_trans (zMul_assoc (3, 0) _ _) (zMul_congr (zEq_refl _) ?_)
    exact zEq_trans (zMul_assoc B B (zMul C C))
      (zEq_trans (zMul_congr (zEq_refl B) (zMul_swap_mid B C C)) (zEq_symm (zMul_assoc B C (zMul B C))))
  have hR : zEq (zMul (zMul A A) (zMul (3, 0) (zMul E E)))
                (zMul (3, 0) (zMul (zMul A E) (zMul A E))) := by
    refine zEq_trans (zMul_swap_mid (zMul A A) (3, 0) (zMul E E)) (zMul_congr (zEq_refl _) ?_)
    exact zEq_trans (zMul_assoc A A (zMul E E))
      (zEq_trans (zMul_congr (zEq_refl A) (zMul_swap_mid A E E)) (zEq_symm (zMul_assoc A E (zMul A E))))
  have hsq := zLe_of_mul_pos (zLt_ofNat_pos (by decide : 0 < 3)) (zLe_congr hL hR h1)
  exact zLe_of_sq_le (zMul_nonneg hB hC) (zMul_nonneg hA hE) hsq

/-- Core mixed-sign addition in `ℤ[√3]`: `(A - B√3) + (-C + E√3) ≥ 0` when `A ≥ B√3` and `E√3 ≥ C`. -/
private theorem z3NonNeg_add_mixed {A B C E : Z}
    (hA : zLe (0, 0) A) (hB : zLe (0, 0) B) (hC : zLe (0, 0) C) (hE : zLe (0, 0) E)
    (hAB : zLe (zMul (3, 0) (zMul B B)) (zMul A A))
    (hCE : zLe (zMul C C) (zMul (3, 0) (zMul E E))) :
    z3NonNeg (zSub A C, zSub E B) := by
  have hcross : zLe (zMul B C) (zMul A E) := z3_cross_le hA hB hC hE hAB hCE
  cases zLe_or_zLt C A with
  | inl hCA =>
    have hAC_nn : zLe (0, 0) (zSub A C) := zSub_nonneg_of_le hCA
    cases zLe_or_zLt B E with
    | inl hBE => exact Or.inl ⟨hAC_nn, zSub_nonneg_of_le hBE⟩
    | inr hEB =>
      -- A - C ≥ 0, B - E > 0. Show 3*(B - E)² ≤ (A - C)² using A*(B - E) ≤ B*(A - C)!
      have hBE_pos : zLt (0, 0) (zSub B E) := by
        dsimp [zLt, zSub] at hEB ⊢; rw [Nat.zero_add, Nat.add_comm B.2]; exact hEB
      have hB_pos : zLt (0, 0) B := zLt_of_le_of_lt hE hEB
      have hA_pos : zLt (0, 0) A := by
        cases zLe_or_zLt A (0, 0) with
        | inr hp => exact hp
        | inl hz =>
          have hA0 : zEq A (0, 0) := Nat.le_antisymm hz hA
          have h3B : zLe (zMul (3, 0) (zMul B B)) (0, 0) :=
            zLe_congr (zEq_refl _) (zEq_trans (zMul_congr hA0 hA0) (zMul_zero_r _)) hAB
          exact False.elim (Nat.not_le_of_lt (zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 3)) (zMul_pos_pos hB_pos hB_pos)) h3B)
      -- A*(B - E) = A*B - A*E ≤ A*B - B*C = B*(A - C)!
      have hlin : zLe (zMul A (zSub B E)) (zMul B (zSub A C)) := by
        have hsub_le : zLe (zSub (zMul A B) (zMul A E)) (zSub (zMul A B) (zMul B C)) :=
          zLe_add (zLe_refl (zMul A B)) (zLe_neg hcross)
        refine zLe_congr (zEq_symm (zMul_sub A B E)) (zEq_trans (zSub_congr (zMul_comm A B) (zEq_refl _)) (zEq_symm (zMul_sub B A C))) hsub_le
      have hlin_nn : zLe (0, 0) (zMul A (zSub B E)) := zMul_nonneg hA (zLe_of_zLt hBE_pos)
      have hlin_nnR : zLe (0, 0) (zMul B (zSub A C)) := zMul_nonneg hB hAC_nn
      have hsq : zLe (zMul (zMul A (zSub B E)) (zMul A (zSub B E)))
                     (zMul (zMul B (zSub A C)) (zMul B (zSub A C))) :=
        zLe_trans (zMul_le_mul_nonneg hlin_nn hlin) (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg hlin_nnR hlin))
      have hsq3 := zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _ : zLe (0, 0) (3, 0)) hsq
      have hsq_L : zEq (zMul (3, 0) (zMul (zMul A (zSub B E)) (zMul A (zSub B E))))
                       (zMul (zMul A A) (zMul (3, 0) (zMul (zSub E B) (zSub E B)))) := by
        have hneg_sq : zEq (zMul (zSub B E) (zSub B E)) (zMul (zSub E B) (zSub E B)) := by
          have hneg : zEq (zSub B E) (zNeg (zSub E B)) := by
            dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm B.1 E.2, Nat.add_comm E.1 B.2]
          exact zEq_trans (zMul_congr hneg hneg) (zEq_sq_neg _)
        refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_assoc A (zSub B E) _)
          (zEq_trans (zMul_congr (zEq_refl A) (zMul_swap_mid (zSub B E) A (zSub B E))) (zEq_symm (zMul_assoc A A _))))) ?_
        exact zEq_trans (zMul_swap_mid (3, 0) (zMul A A) _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) hneg_sq))
      have hsq_R : zEq (zMul (3, 0) (zMul (zMul B (zSub A C)) (zMul B (zSub A C))))
                       (zMul (zMul (3, 0) (zMul B B)) (zMul (zSub A C) (zSub A C))) := by
        refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_assoc B (zSub A C) _)
          (zEq_trans (zMul_congr (zEq_refl B) (zMul_swap_mid (zSub A C) B (zSub A C))) (zEq_symm (zMul_assoc B B _))))) ?_
        exact zEq_symm (zMul_assoc (3, 0) (zMul B B) _)
      have hchain : zLe (zMul (zMul A A) (zMul (3, 0) (zMul (zSub E B) (zSub E B))))
                        (zMul (zMul A A) (zMul (zSub A C) (zSub A C))) :=
        zLe_trans (zLe_congr hsq_L hsq_R hsq3)
          (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zMul_sq_nonneg (zSub A C)) hAB))
      exact Or.inr (Or.inl ⟨hAC_nn, zLe_of_mul_pos (zMul_pos_pos hA_pos hA_pos) hchain⟩)
  | inr hAC =>
    -- C > A ≥ 0! Must have E ≥ B (otherwise B > E & C > A → B*C > A*E contradicting hcross!).
    have hCA_pos : zLt (0, 0) (zSub C A) := by
      dsimp [zLt, zSub] at hAC ⊢; rw [Nat.zero_add, Nat.add_comm C.2]; exact hAC
    have hC_pos : zLt (0, 0) C := zLt_of_le_of_lt hA hAC
    have hE_pos : zLt (0, 0) E := by
      cases zLe_or_zLt E (0, 0) with
      | inr hp => exact hp
      | inl hz =>
        have hE0 : zEq E (0, 0) := Nat.le_antisymm hz hE
        have hC0 : zLe (zMul C C) (0, 0) :=
          zLe_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_congr hE0 hE0)) (zMul_zero_r _)) hCE
        exact False.elim (Nat.not_le_of_lt (zMul_pos_pos hC_pos hC_pos) hC0)
    have hBE : zLe B E := by
      cases zLe_or_zLt B E with
      | inl h => exact h
      | inr hEB =>
        have h1 : zLt (zMul A E) (zMul B C) := by
          have hAE_le : zLe (zMul A E) (zMul C E) :=
            zLe_congr (zMul_comm E A) (zMul_comm E C) (zMul_le_mul_nonneg hE (zLe_of_zLt hAC))
          have hCE_lt : zLt (zMul C E) (zMul C B) := zMul_lt_mul_pos hC_pos hEB
          exact zLt_congr (zEq_refl _) (zMul_comm C B) (zLt_of_le_of_lt hAE_le hCE_lt)
        exact False.elim (Nat.not_le_of_lt h1 hcross)
    have hEB_nn : zLe (0, 0) (zSub E B) := zSub_nonneg_of_le hBE
    -- E*(C - A) = E*C - E*A ≤ E*C - B*C = C*(E - B)!
    have hlin : zLe (zMul E (zSub C A)) (zMul C (zSub E B)) := by
      have hsub_le : zLe (zSub (zMul C E) (zMul A E)) (zSub (zMul C E) (zMul B C)) :=
        zLe_add (zLe_refl (zMul C E)) (zLe_neg hcross)
      refine zLe_congr (zEq_trans (zSub_congr (zMul_comm C E) (zMul_comm A E)) (zEq_symm (zMul_sub E C A)))
        (zEq_trans (zSub_congr (zEq_refl _) (zMul_comm B C)) (zEq_symm (zMul_sub C E B))) hsub_le
    have hsq : zLe (zMul (zMul E (zSub C A)) (zMul E (zSub C A)))
                   (zMul (zMul C (zSub E B)) (zMul C (zSub E B))) :=
      zLe_trans (zMul_le_mul_nonneg (zMul_nonneg hE (zLe_of_zLt hCA_pos)) hlin)
        (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zMul_nonneg hC hEB_nn) hlin))
    have hsq_L : zEq (zMul (zMul E (zSub C A)) (zMul E (zSub C A)))
                     (zMul (zMul E E) (zMul (zSub A C) (zSub A C))) := by
      have hneg : zEq (zSub C A) (zNeg (zSub A C)) := by
        dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm C.1 A.2, Nat.add_comm A.1 C.2]
      refine zEq_trans (zMul_assoc E (zSub C A) _)
        (zEq_trans (zMul_congr (zEq_refl E) (zMul_swap_mid (zSub C A) E (zSub C A)))
          (zEq_trans (zEq_symm (zMul_assoc E E _)) (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr hneg hneg) (zEq_sq_neg _)))))
    have hsq_R : zEq (zMul (zMul C (zSub E B)) (zMul C (zSub E B)))
                     (zMul (zMul C C) (zMul (zSub E B) (zSub E B))) :=
      zEq_trans (zMul_assoc C (zSub E B) _)
        (zEq_trans (zMul_congr (zEq_refl C) (zMul_swap_mid (zSub E B) C (zSub E B))) (zEq_symm (zMul_assoc C C _)))
    have hchain : zLe (zMul (zMul E E) (zMul (zSub A C) (zSub A C)))
                      (zMul (zMul E E) (zMul (3, 0) (zMul (zSub E B) (zSub E B)))) := by
      refine zLe_trans (zLe_congr hsq_L hsq_R hsq) ?_
      have hstep := zMul_le_mul_nonneg (zMul_sq_nonneg (zSub E B)) hCE
      refine zLe_congr (zMul_comm _ _) ?_ hstep
      exact zEq_trans (zMul_comm _ _) (zEq_trans (zMul_assoc (3, 0) (zMul E E) _) (zMul_swap_mid (3, 0) (zMul E E) _))
    exact Or.inr (Or.inr ⟨hEB_nn, zLe_of_mul_pos (zMul_pos_pos hE_pos hE_pos) hchain⟩)

private theorem z3NonNeg_add_quad_pos {x y : Z3}
    (hx1 : zLe (0, 0) x.1) (hx2 : zLe (0, 0) x.2) (hy : z3NonNeg y) :
    z3NonNeg (z3Add x y) := by
  -- Adding (x1 ≥ 0, x2 ≥ 0) to any y ≥ 0 preserves ≥ 0!
  have hadd_a (a : Z) (ha : zLe (0, 0) a) (z : Z3) (hz : z3NonNeg z) : z3NonNeg (zAdd a z.1, z.2) := by
    rcases hz with ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
    · exact Or.inl ⟨zLe_add ha h1, h2⟩
    · refine Or.inr (Or.inl ⟨zLe_add ha h1, zLe_trans hsq ?_⟩)
      have hle : zLe z.1 (zAdd a z.1) := zLe_congr (zAdd_zero_l z.1) (zEq_refl _) (zLe_add ha (zLe_refl z.1))
      exact zLe_trans (zMul_le_mul_nonneg h1 hle) (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zLe_add ha h1) hle))
    · cases zLe_or_zLt (0, 0) (zAdd a z.1) with
      | inl hpos => exact Or.inl ⟨hpos, h2⟩
      | inr hneg =>
        -- z.1 ≤ a + z.1 < 0 ⇒ 0 < -(a + z.1) ≤ -z.1 ⇒ (a + z.1)² ≤ z.1² ≤ 3*z.2²!
        have hnz : zLe (0, 0) (zNeg (zAdd a z.1)) := zLe_neg (zLe_of_zLt hneg)
        have hle : zLe (zNeg (zAdd a z.1)) (zNeg z.1) :=
          zLe_neg (zLe_congr (zAdd_zero_l z.1) (zEq_refl _) (zLe_add ha (zLe_refl z.1)))
        have hsq' : zLe (zMul (zAdd a z.1) (zAdd a z.1)) (zMul z.1 z.1) :=
          zLe_congr (zEq_sq_neg _) (zEq_sq_neg _)
            (zLe_trans (zMul_le_mul_nonneg hnz hle)
              (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zLe_trans hnz hle) hle)))
        exact Or.inr (Or.inr ⟨h2, zLe_trans hsq' hsq⟩)
  have hadd_b (b : Z) (hb : zLe (0, 0) b) (z : Z3) (hz : z3NonNeg z) : z3NonNeg (z.1, zAdd b z.2) := by
    rcases hz with ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
    · exact Or.inl ⟨h1, zLe_add hb h2⟩
    · cases zLe_or_zLt (0, 0) (zAdd b z.2) with
      | inl hpos => exact Or.inl ⟨h1, hpos⟩
      | inr hneg =>
        have hnz : zLe (0, 0) (zNeg (zAdd b z.2)) := zLe_neg (zLe_of_zLt hneg)
        have hle : zLe (zNeg (zAdd b z.2)) (zNeg z.2) :=
          zLe_neg (zLe_congr (zAdd_zero_l z.2) (zEq_refl _) (zLe_add hb (zLe_refl z.2)))
        have hsq' : zLe (zMul (zAdd b z.2) (zAdd b z.2)) (zMul z.2 z.2) :=
          zLe_congr (zEq_sq_neg _) (zEq_sq_neg _)
            (zLe_trans (zMul_le_mul_nonneg hnz hle)
              (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zLe_trans hnz hle) hle)))
        exact Or.inr (Or.inl ⟨h1, zLe_trans (zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hsq') hsq⟩)
    · refine Or.inr (Or.inr ⟨zLe_add hb h2, zLe_trans hsq ?_⟩)
      have hle : zLe z.2 (zAdd b z.2) := zLe_congr (zAdd_zero_l z.2) (zEq_refl _) (zLe_add hb (zLe_refl z.2))
      have hsq' := zLe_trans (zMul_le_mul_nonneg h2 hle)
        (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zLe_add hb h2) hle))
      exact zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hsq'
  exact hadd_b x.2 hx2 (zAdd x.1 y.1, y.2) (hadd_a x.1 hx1 y hy)

private theorem z3NonNeg_add {x y : Z3} (hx : z3NonNeg x) (hy : z3NonNeg y) :
    z3NonNeg (z3Add x y) := by
  -- Helper: when both are in same mixed branch (a≥0, b≤0, 3b²≤a²):
  have hsame1 (a1 b1 a2 b2 : Z) (ha1 : zLe (0, 0) a1) (hb1 : zLe (0, 0) b1)
      (ha2 : zLe (0, 0) a2) (hb2 : zLe (0, 0) b2)
      (h1 : zLe (zMul (3, 0) (zMul b1 b1)) (zMul a1 a1))
      (h2 : zLe (zMul (3, 0) (zMul b2 b2)) (zMul a2 a2)) :
      zLe (zMul (3, 0) (zMul (zAdd b1 b2) (zAdd b1 b2))) (zMul (zAdd a1 a2) (zAdd a1 a2)) := by
    have hmid : zLe (zMul (3, 0) (zMul b1 b2)) (zMul a1 a2) := by
      have hsq : zLe (zMul (zMul (3, 0) (zMul b1 b2)) (zMul (3, 0) (zMul b1 b2)))
                     (zMul (zMul a1 a2) (zMul a1 a2)) := by
        have hp := zLe_trans (zMul_le_mul_nonneg (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_sq_nonneg b1)) h2)
          (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zMul_sq_nonneg a2) h1))
        refine zLe_congr ?_ ?_ hp
        · refine zEq_trans (zMul_assoc (3, 0) (zMul b1 b1) _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (zMul b1 b1) (3, 0) (zMul b2 b2))) ?_)
          refine zEq_trans (zEq_symm (zMul_assoc (3, 0) (3, 0) _)) ?_
          have hb : zEq (zMul (zMul b1 b1) (zMul b2 b2)) (zMul (zMul b1 b2) (zMul b1 b2)) :=
            zEq_trans (zMul_assoc b1 b1 (zMul b2 b2))
              (zEq_trans (zMul_congr (zEq_refl b1) (zMul_swap_mid b1 b2 b2)) (zEq_symm (zMul_assoc b1 b2 (zMul b1 b2))))
          refine zEq_trans (zMul_congr (zEq_refl _) hb) ?_
          exact zEq_trans (zMul_assoc (3, 0) (3, 0) _)
            (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (3, 0) (zMul b1 b2) (zMul b1 b2))) (zEq_symm (zMul_assoc (3, 0) (zMul b1 b2) _)))
        · exact zEq_trans (zMul_assoc a1 a1 (zMul a2 a2))
            (zEq_trans (zMul_congr (zEq_refl a1) (zMul_swap_mid a1 a2 a2)) (zEq_symm (zMul_assoc a1 a2 (zMul a1 a2))))
      exact zLe_of_sq_le (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_nonneg hb1 hb2)) (zMul_nonneg ha1 ha2) hsq
    have hL : zEq (zMul (3, 0) (zMul (zAdd b1 b2) (zAdd b1 b2)))
                  (zAdd (zAdd (zMul (3, 0) (zMul b1 b1)) (zMul (3, 0) (zMul b2 b2)))
                        (zMul (2, 0) (zMul (3, 0) (zMul b1 b2)))) := by
      have hexp (u v : Z) : zEq (zMul (zAdd u v) (zAdd u v))
                                (zAdd (zAdd (zMul u u) (zMul v v)) (zMul (2, 0) (zMul u v))) := by
        refine zEq_trans (zAdd_mul u v (zAdd u v)) (zEq_trans (zAdd_congr (zMul_add u u v) (zMul_add v u v)) ?_)
        refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ _)) (zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr (zEq_refl _) ?_))
        refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm v u)) ?_
        dsimp [zEq, zAdd, zMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
      refine zEq_trans (zMul_congr (zEq_refl _) (hexp b1 b2)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr (zMul_add (3, 0) _ _) ?_))
      exact zMul_swap_mid (3, 0) (2, 0) (zMul b1 b2)
    have hR : zEq (zMul (zAdd a1 a2) (zAdd a1 a2))
                  (zAdd (zAdd (zMul a1 a1) (zMul a2 a2)) (zMul (2, 0) (zMul a1 a2))) := by
      refine zEq_trans (zAdd_mul a1 a2 (zAdd a1 a2)) (zEq_trans (zAdd_congr (zMul_add a1 a1 a2) (zMul_add a2 a1 a2)) ?_)
      refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ _)) (zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr (zEq_refl _) ?_))
      refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm a2 a1)) ?_
      dsimp [zEq, zAdd, zMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
    exact zLe_congr (zEq_symm hL) (zEq_symm hR)
      (zLe_add (zLe_add h1 h2) (zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hmid))
  -- Now dispatch the 3x3 cases:
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hxsq⟩ | ⟨hx2, hxsq⟩
  · exact z3NonNeg_add_quad_pos hx1 hx2 hy
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hysq⟩ | ⟨hy2, hysq⟩
    · exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
    · cases zLe_or_zLt (0, 0) x.2 with
      | inl hx2 => exact z3NonNeg_add_quad_pos hx1 hx2 (Or.inr (Or.inl ⟨hy1, hysq⟩))
      | inr hx2n =>
        cases zLe_or_zLt (0, 0) y.2 with
        | inl hy2 => exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
        | inr hy2n =>
          have h1 := hsame1 x.1 (zNeg x.2) y.1 (zNeg y.2) hx1 (zLe_neg (zLe_of_zLt hx2n)) hy1 (zLe_neg (zLe_of_zLt hy2n))
            (zLe_congr (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg x.2))) (zEq_refl _) hxsq)
            (zLe_congr (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg y.2))) (zEq_refl _) hysq)
          refine Or.inr (Or.inl ⟨zLe_add hx1 hy1, zLe_congr ?_ (zEq_refl _) h1⟩)
          exact zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (rfl : zEq (zAdd (zNeg x.2) (zNeg y.2)) (zNeg (zAdd x.2 y.2))) rfl) (zEq_sq_neg _))
    · cases zLe_or_zLt (0, 0) x.2 with
      | inl hx2 => exact z3NonNeg_add_quad_pos hx1 hx2 (Or.inr (Or.inr ⟨hy2, hysq⟩))
      | inr hx2n =>
        cases zLe_or_zLt (0, 0) y.1 with
        | inl hy1 => exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
        | inr hy1n =>
          have hm := z3NonNeg_add_mixed hx1 (zLe_neg (zLe_of_zLt hx2n)) (zLe_neg (zLe_of_zLt hy1n)) hy2
            (zLe_congr (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg x.2))) (zEq_refl _) hxsq)
            (zLe_congr (zEq_symm (zEq_sq_neg y.1)) (zEq_refl _) hysq)
          refine z3NonNeg_congr ⟨?_, ?_⟩ hm
          · exact zEq_trans (zSub_congr (zEq_refl _) (zEq_refl _)) (zAdd_congr (zEq_refl _) (zNeg_neg y.1))
          · exact zEq_trans (zAdd_congr (zEq_refl _) (zNeg_neg x.2)) (zAdd_comm y.2 x.2)
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hysq⟩ | ⟨hy2, hysq⟩
    · exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩)))
    · cases zLe_or_zLt (0, 0) x.1 with
      | inl hx1 => exact z3NonNeg_add_quad_pos hx1 hx2 (Or.inr (Or.inl ⟨hy1, hysq⟩))
      | inr hx1n =>
        cases zLe_or_zLt (0, 0) y.2 with
        | inl hy2 => exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩)))
        | inr hy2n =>
          have hm := z3NonNeg_add_mixed hy1 (zLe_neg (zLe_of_zLt hy2n)) (zLe_neg (zLe_of_zLt hx1n)) hx2
            (zLe_congr (zMul_congr (zEq_refl _) (zEq_symm (zEq_sq_neg y.2))) (zEq_refl _) hysq)
            (zLe_congr (zEq_symm (zEq_sq_neg x.1)) (zEq_refl _) hxsq)
          refine z3NonNeg_congr ⟨?_, ?_⟩ hm
          · exact zEq_trans (zAdd_congr (zEq_refl _) (zNeg_neg x.1)) (zAdd_comm y.1 x.1)
          · exact zAdd_congr (zEq_refl _) (zNeg_neg y.2)
    · cases zLe_or_zLt (0, 0) x.1 with
      | inl hx1 => exact z3NonNeg_add_quad_pos hx1 hx2 (Or.inr (Or.inr ⟨hy2, hysq⟩))
      | inr hx1n =>
        cases zLe_or_zLt (0, 0) y.1 with
        | inl hy1 => exact z3NonNeg_congr (z3Add_comm y x) (z3NonNeg_add_quad_pos hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩)))
        | inr hy1n =>
          -- Both have a < 0, b ≥ 0, a² ≤ 3b²: reuse `hsame1` with 3*(b1+b2)² vs (a1+a2)²? Wait: prove directly via 3*b1*b2 ≥ (-a1)*(-a2)!
          have hA1 := zLe_neg (zLe_of_zLt hx1n)
          have hA2 := zLe_neg (zLe_of_zLt hy1n)
          have h1' : zLe (zMul (zNeg x.1) (zNeg x.1)) (zMul (3, 0) (zMul x.2 x.2)) :=
            zLe_congr (zEq_symm (zEq_sq_neg x.1)) (zEq_refl _) hxsq
          have h2' : zLe (zMul (zNeg y.1) (zNeg y.1)) (zMul (3, 0) (zMul y.2 y.2)) :=
            zLe_congr (zEq_symm (zEq_sq_neg y.1)) (zEq_refl _) hysq
          have hmid : zLe (zMul (zNeg x.1) (zNeg y.1)) (zMul (3, 0) (zMul x.2 y.2)) := by
            have hp := zLe_trans (zMul_le_mul_nonneg (zMul_sq_nonneg (zNeg x.1)) h2')
              (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_sq_nonneg y.2)) h1'))
            have hL : zEq (zMul (zMul (zNeg x.1) (zNeg x.1)) (zMul (zNeg y.1) (zNeg y.1)))
                          (zMul (zMul (zNeg x.1) (zNeg y.1)) (zMul (zNeg x.1) (zNeg y.1))) :=
              zEq_trans (zMul_assoc _ _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ _ _)) (zEq_symm (zMul_assoc _ _ _)))
            have hR : zEq (zMul (zMul (3, 0) (zMul x.2 x.2)) (zMul (3, 0) (zMul y.2 y.2)))
                          (zMul (zMul (3, 0) (zMul x.2 y.2)) (zMul (3, 0) (zMul x.2 y.2))) := by
              refine zEq_trans (zMul_assoc (3, 0) _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ (3, 0) _)) ?_)
              refine zEq_trans (zEq_symm (zMul_assoc (3, 0) (3, 0) _)) ?_
              have hb : zEq (zMul (zMul x.2 x.2) (zMul y.2 y.2)) (zMul (zMul x.2 y.2) (zMul x.2 y.2)) :=
                zEq_trans (zMul_assoc _ _ _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid _ _ _)) (zEq_symm (zMul_assoc _ _ _)))
              exact zEq_trans (zMul_congr (zEq_refl _) hb)
                (zEq_trans (zMul_assoc (3, 0) (3, 0) _)
                  (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (3, 0) _ _)) (zEq_symm (zMul_assoc (3, 0) _ _))))
            exact zLe_of_sq_le (zMul_nonneg hA1 hA2)
              (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_nonneg hx2 hy2)) (zLe_congr hL hR hp)
          have hexp (u v : Z) : zEq (zMul (zAdd u v) (zAdd u v))
                                    (zAdd (zAdd (zMul u u) (zMul v v)) (zMul (2, 0) (zMul u v))) := by
            refine zEq_trans (zAdd_mul u v (zAdd u v)) (zEq_trans (zAdd_congr (zMul_add u u v) (zMul_add v u v)) ?_)
            refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ _)) (zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr (zEq_refl _) ?_))
            refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm v u)) ?_
            dsimp [zEq, zAdd, zMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
          have hL : zEq (zMul (zAdd x.1 y.1) (zAdd x.1 y.1))
                        (zAdd (zAdd (zMul (zNeg x.1) (zNeg x.1)) (zMul (zNeg y.1) (zNeg y.1)))
                              (zMul (2, 0) (zMul (zNeg x.1) (zNeg y.1)))) :=
            zEq_trans (zEq_symm (zEq_sq_neg _)) (hexp (zNeg x.1) (zNeg y.1))
          have hR : zEq (zMul (3, 0) (zMul (zAdd x.2 y.2) (zAdd x.2 y.2)))
                        (zAdd (zAdd (zMul (3, 0) (zMul x.2 x.2)) (zMul (3, 0) (zMul y.2 y.2)))
                              (zMul (2, 0) (zMul (3, 0) (zMul x.2 y.2)))) :=
            zEq_trans (zMul_congr (zEq_refl _) (hexp x.2 y.2))
              (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr (zMul_add (3, 0) _ _) (zMul_swap_mid (3, 0) (2, 0) _)))
          exact Or.inr (Or.inr ⟨zLe_add hx2 hy2, zLe_congr (zEq_symm hL) (zEq_symm hR)
            (zLe_add (zLe_add h1' h2') (zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hmid))⟩)

/-- 3-line strict + nonneg addition using the dichotomy `z3Pos_or_neg_nonNeg`! -/
private theorem z3Pos_add_nonNeg {x y : Z3} (hx : z3Pos x) (hy : z3NonNeg y) :
    z3Pos (z3Add x y) := by
  cases z3Pos_or_neg_nonNeg (z3Add x y) with
  | inl hp => exact hp
  | inr hn =>
    have hsum : z3NonNeg (z3Add (z3Neg (z3Add x y)) y) := z3NonNeg_add hn hy
    have heq : z3Eq (z3Add (z3Neg (z3Add x y)) y) (z3Neg x) :=
      ⟨zEq_add_neg_add_cancel x.1 y.1, zEq_add_neg_add_cancel x.2 y.2⟩
    exact False.elim (z3Pos_not_nonNeg_neg hx (z3NonNeg_congr heq hsum))

private theorem z3Pos_add {x y : Z3} (hx : z3Pos x) (hy : z3Pos y) : z3Pos (z3Add x y) :=
  z3Pos_add_nonNeg hx (z3NonNeg_of_z3Pos hy)

private theorem z3NonNeg_mul_Z {k : Z} (hk : zLe (0, 0) k) {x : Z3} (hx : z3NonNeg x) :
    z3NonNeg (z3Mul (z3OfZ k) x) := by
  have heq : z3Eq (z3Mul (z3OfZ k) x) (zMul k x.1, zMul k x.2) :=
    ⟨zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
     zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
  apply z3NonNeg_congr (z3Eq_symm heq)
  have hk2 : zLe (0, 0) (zMul k k) := zMul_sq_nonneg k
  have hsq1 : zEq (zMul (zMul k x.1) (zMul k x.1)) (zMul (zMul k k) (zMul x.1 x.1)) :=
    zEq_trans (zMul_assoc k x.1 _) (zEq_trans (zMul_congr (zEq_refl k) (zMul_swap_mid x.1 k x.1)) (zEq_symm (zMul_assoc k k _)))
  have hsq2 : zEq (zMul (3, 0) (zMul (zMul k x.2) (zMul k x.2))) (zMul (zMul k k) (zMul (3, 0) (zMul x.2 x.2))) := by
    refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_assoc k x.2 _)
      (zEq_trans (zMul_congr (zEq_refl k) (zMul_swap_mid x.2 k x.2)) (zEq_symm (zMul_assoc k k _))))) ?_
    exact zMul_swap_mid (3, 0) (zMul k k) (zMul x.2 x.2)
  rcases hx with ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zMul_nonneg hk h1, zMul_nonneg hk h2⟩
  · exact Or.inr (Or.inl ⟨zMul_nonneg hk h1, zLe_congr (zEq_symm hsq2) (zEq_symm hsq1) (zMul_le_mul_nonneg hk2 hsq)⟩)
  · exact Or.inr (Or.inr ⟨zMul_nonneg hk h2, zLe_congr (zEq_symm hsq1) (zEq_symm hsq2) (zMul_le_mul_nonneg hk2 hsq)⟩)

private theorem z3Pos_mul_pos_Z {k : Z} (hk : zLt (0, 0) k) {x : Z3} (hx : z3Pos x) :
    z3Pos (z3Mul (z3OfZ k) x) := by
  have heq : z3Eq (z3Mul (z3OfZ k) x) (zMul k x.1, zMul k x.2) :=
    ⟨zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
     zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
  apply z3Pos_congr (z3Eq_symm heq)
  have hk_nn := zLe_of_zLt hk
  have hk2 : zLt (0, 0) (zMul k k) := zMul_pos_pos hk hk
  have hsq1 : zEq (zMul (zMul k x.1) (zMul k x.1)) (zMul (zMul k k) (zMul x.1 x.1)) :=
    zEq_trans (zMul_assoc k x.1 _) (zEq_trans (zMul_congr (zEq_refl k) (zMul_swap_mid x.1 k x.1)) (zEq_symm (zMul_assoc k k _)))
  have hsq2 : zEq (zMul (3, 0) (zMul (zMul k x.2) (zMul k x.2))) (zMul (zMul k k) (zMul (3, 0) (zMul x.2 x.2))) := by
    refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_assoc k x.2 _)
      (zEq_trans (zMul_congr (zEq_refl k) (zMul_swap_mid x.2 k x.2)) (zEq_symm (zMul_assoc k k _))))) ?_
    exact zMul_swap_mid (3, 0) (zMul k k) (zMul x.2 x.2)
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zMul_pos_pos hk h1, zMul_nonneg hk_nn h2⟩
  · exact Or.inr (Or.inl ⟨zMul_nonneg hk_nn h1, zMul_pos_pos hk h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨zMul_pos_pos hk h1, zLt_congr (zEq_symm hsq2) (zEq_symm hsq1) (zMul_lt_mul_pos hk2 hsq)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨zMul_pos_pos hk h2, zLt_congr (zEq_symm hsq1) (zEq_symm hsq2) (zMul_lt_mul_pos hk2 hsq)⟩))

private theorem z3Pos_of_mul_pos_Z {k : Z} (hk : zLt (0, 0) k) {x : Z3}
    (hx : z3Pos (z3Mul (z3OfZ k) x)) : z3Pos x := by
  cases z3Pos_or_neg_nonNeg x with
  | inl hp => exact hp
  | inr hn =>
    have hmul := z3NonNeg_mul_Z (zLe_of_zLt hk) hn
    have heq : z3Eq (z3Mul (z3OfZ k) (z3Neg x)) (z3Neg (z3Mul (z3OfZ k) x)) := z3Mul_neg_r _ _
    exact False.elim (z3Pos_not_nonNeg_neg hx (z3NonNeg_congr heq hmul))

private theorem z3NonNeg_mul_sqrt3 {x : Z3} (hx : z3NonNeg x) :
    z3NonNeg (z3Mul ((0, 0), (1, 0)) x) := by
  have heq : z3Eq (z3Mul ((0, 0), (1, 0)) x) (zMul (3, 0) x.2, x.1) :=
    ⟨zEq_trans (zAdd_congr (zMul_zero_l _) (zMul_congr (zEq_refl _) (zMul_one_l _))) (zAdd_zero_l _),
     zEq_trans (zAdd_congr (zMul_zero_l _) (zMul_one_l _)) (zAdd_zero_l _)⟩
  apply z3NonNeg_congr (z3Eq_symm heq)
  have hsq1 : zEq (zMul (zMul (3, 0) x.2) (zMul (3, 0) x.2)) (zMul (3, 0) (zMul (3, 0) (zMul x.2 x.2))) :=
    zEq_trans (zMul_assoc (3, 0) x.2 _)
      (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid x.2 (3, 0) x.2)) (zEq_refl _))
  rcases hx with ⟨h1, h2⟩ | ⟨h1, hsq⟩ | ⟨h2, hsq⟩
  · exact Or.inl ⟨zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) h2, h1⟩
  · exact Or.inr (Or.inr ⟨h1, zLe_congr (zEq_symm hsq1) (zEq_refl _)
      (zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hsq)⟩)
  · exact Or.inr (Or.inl ⟨zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) h2,
      zLe_congr (zEq_refl _) (zEq_symm hsq1)
        (zMul_le_mul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hsq)⟩)

/-- Exact multiplicativity of `z3NonNeg` via norm identity `(ac+3bd)² - 3(ad+bc)² = (a²-3b²)(c²-3d²)`. -/
private theorem z3_norm_mul (x y : Z3) :
    zEq (zSub (zMul (z3Mul x y).1 (z3Mul x y).1) (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)))
        (zMul (zSub (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2)))
              (zSub (zMul y.1 y.1) (zMul (3, 0) (zMul y.2 y.2)))) := by
  -- Expand LHS = (a²c² + 6abcd + 9b²d²) - 3(a²d² + 2abcd + b²c²) = a²c² - 3a²d² - 3b²c² + 9b²d² = RHS!
  let a := x.1; let b := x.2; let c := y.1; let e := y.2
  have hexp (u v : Z) : zEq (zMul (zAdd u v) (zAdd u v))
                            (zAdd (zAdd (zMul u u) (zMul v v)) (zMul (2, 0) (zMul u v))) := by
    refine zEq_trans (zAdd_mul u v (zAdd u v)) (zEq_trans (zAdd_congr (zMul_add u u v) (zMul_add v u v)) ?_)
    refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm _ _)) (zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr (zEq_refl _) ?_))
    refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_comm v u)) ?_
    dsimp [zEq, zAdd, zMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
  have hsq_pair (u v : Z) : zEq (zMul (zMul u v) (zMul u v)) (zMul (zMul u u) (zMul v v)) :=
    zEq_trans (zMul_assoc u v (zMul u v)) (zEq_trans (zMul_congr (zEq_refl u) (zMul_swap_mid v u v)) (zEq_symm (zMul_assoc u u (zMul v v))))
  let T1 := zMul (zMul a a) (zMul c c)
  let T2 := zMul (zMul (3, 0) (zMul b b)) (zMul (3, 0) (zMul e e))
  let T3 := zMul (zMul a a) (zMul (3, 0) (zMul e e))
  let T4 := zMul (zMul (3, 0) (zMul b b)) (zMul c c)
  let M  := zMul (6, 0) (zMul (zMul a b) (zMul c e))
  have hL1 : zEq (zMul (z3Mul x y).1 (z3Mul x y).1) (zAdd (zAdd T1 T2) M) := by
    refine zEq_trans (hexp _ _) (zAdd_congr (zAdd_congr (hsq_pair a c) ?_) ?_)
    · refine zEq_trans (hsq_pair (3, 0) (zMul b e)) (zEq_trans (zMul_congr (zEq_refl _) (hsq_pair b e)) ?_)
      exact zEq_trans (zMul_assoc (3, 0) (3, 0) _)
        (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (3, 0) (zMul b b) (zMul e e))) (zEq_symm (zMul_assoc (3, 0) (zMul b b) _)))
    · refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (zMul a c) (3, 0) (zMul b e))) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (2, 0) (3, 0) _)) (zMul_congr (by dsimp [zEq, zMul]) ?_)
      exact zEq_trans (zMul_assoc a c (zMul b e)) (zEq_trans (zMul_congr (zEq_refl a) (zMul_swap_mid c b e)) (zEq_symm (zMul_assoc a b (zMul c e))))
  have hL2 : zEq (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)) (zAdd (zAdd T3 T4) M) := by
    refine zEq_trans (zMul_congr (zEq_refl _) (hexp _ _)) (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr (zEq_trans (zMul_add (3, 0) _ _) (zAdd_congr ?_ ?_)) ?_))
    · exact zEq_trans (zMul_congr (zEq_refl _) (hsq_pair a e)) (zMul_swap_mid (3, 0) (zMul a a) (zMul e e))
    · exact zEq_trans (zMul_congr (zEq_refl _) (hsq_pair b c)) (zEq_symm (zMul_assoc (3, 0) (zMul b b) (zMul c c)))
    · refine zEq_trans (zEq_symm (zMul_assoc (3, 0) (2, 0) _)) (zMul_congr (by dsimp [zEq, zMul]) ?_)
      exact zEq_trans (zMul_assoc a e (zMul b c))
        (zEq_trans (zMul_congr (zEq_refl a) (zEq_trans (zMul_swap_mid e b c) (zMul_congr (zEq_refl b) (zMul_comm e c)))) (zEq_symm (zMul_assoc a b (zMul c e))))
  have hsubM (U V X : Z) : zEq (zSub (zAdd U X) (zAdd V X)) (zSub U V) :=
    zEq_sub_add_same_r U V X
  have hR : zEq (zMul (zSub (zMul a a) (zMul (3, 0) (zMul b b)))
                      (zSub (zMul c c) (zMul (3, 0) (zMul e e))))
                (zSub (zAdd T1 T2) (zAdd T3 T4)) := by
    refine zEq_trans (zSub_mul _ _ _) (zEq_trans (zSub_congr (zMul_sub _ _ _) (zMul_sub _ _ _)) ?_)
    dsimp [zEq, zAdd, zSub]
    have hperm (p q r s : Nat) : (p + q) + (r + s) = (p + s) + (q + r) := by
      rw [Nat.add_assoc p q, Nat.add_comm r s, ← Nat.add_assoc q s r, Nat.add_comm q s, Nat.add_assoc s q r, ← Nat.add_assoc p s]
    rw [hperm T1.1 T3.2 T4.2 T2.1, hperm T1.2 T3.1 T4.1 T2.2]
  exact zEq_trans (zSub_congr hL1 hL2) (zEq_trans (hsubM _ _ M) (zEq_symm hR))

private theorem z3NonNeg_mul {x y : Z3} (hx : z3NonNeg x) (hy : z3NonNeg y) :
    z3NonNeg (z3Mul x y) := by
  -- Helper for (a ≥ 0, b ≥ 0) * (y ≥ 0) = a*y + b*(√3 * y)
  have hquad (u v : Z3) (hu1 : zLe (0, 0) u.1) (hu2 : zLe (0, 0) u.2) (hv : z3NonNeg v) :
      z3NonNeg (z3Mul u v) := by
    have hsplit : z3Eq (z3Mul u v) (z3Add (z3Mul (z3OfZ u.1) v) (z3Mul (z3OfZ u.2) (z3Mul ((0, 0), (1, 0)) v))) := by
      have hu : z3Eq u (z3Add (z3OfZ u.1) (z3Mul (z3OfZ u.2) ((0, 0), (1, 0)))) :=
        ⟨zEq_symm (zEq_trans (zAdd_congr (zEq_refl _)
           (zEq_trans (zAdd_congr (zMul_zero_r _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)),
         zEq_symm (zEq_trans (zAdd_zero_l _) (zEq_trans (zAdd_congr (zMul_one_r _) (zMul_zero_l _)) (zAdd_zero_r _)))⟩
      exact z3Eq_trans (z3Mul_congr hu (z3Eq_refl v)) (z3Eq_trans (z3Add_mul _ _ v) (z3Add_congr (z3Eq_refl _) (z3Mul_assoc _ _ v)))
    exact z3NonNeg_congr (z3Eq_symm hsplit) (z3NonNeg_add (z3NonNeg_mul_Z hu1 hv) (z3NonNeg_mul_Z hu2 (z3NonNeg_mul_sqrt3 hv)))
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hxsq⟩ | ⟨hx2, hxsq⟩
  · exact hquad x y hx1 hx2 hy
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hysq⟩ | ⟨hy2, hysq⟩
    · exact z3NonNeg_congr (z3Mul_comm y x) (hquad y x hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
    · cases zLe_or_zLt (0, 0) x.2 with
      | inl hx2 => exact hquad x y hx1 hx2 (Or.inr (Or.inl ⟨hy1, hysq⟩))
      | inr hx2n =>
        cases zLe_or_zLt (0, 0) y.2 with
        | inl hy2 => exact z3NonNeg_congr (z3Mul_comm y x) (hquad y x hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
        | inr hy2n =>
          have h1 : zLe (0, 0) (z3Mul x y).1 := by
            have hbd : zLe (0, 0) (zMul x.2 y.2) :=
              zLe_congr (zEq_refl _) (zEq_trans (zMul_neg_l x.2 (zNeg y.2)) (zEq_trans (zNeg_congr (zMul_neg_r x.2 y.2)) (zNeg_neg _)))
                (zMul_nonneg (zLe_neg (zLe_of_zLt hx2n)) (zLe_neg (zLe_of_zLt hy2n)))
            exact zLe_add (zMul_nonneg hx1 hy1) (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) hbd)
          have hnorm : zLe (0, 0) (zSub (zMul (z3Mul x y).1 (z3Mul x y).1) (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2))) :=
            zLe_congr (zEq_refl _) (zEq_symm (z3_norm_mul x y))
              (zMul_nonneg (zSub_nonneg_of_le hxsq) (zSub_nonneg_of_le hysq))
          exact Or.inr (Or.inl ⟨h1, zLe_iff_sub_nonneg hnorm⟩)
    · cases zLe_or_zLt (0, 0) x.2 with
      | inl hx2 => exact hquad x y hx1 hx2 (Or.inr (Or.inr ⟨hy2, hysq⟩))
      | inr hx2n =>
        cases zLe_or_zLt (0, 0) y.1 with
        | inl hy1 => exact z3NonNeg_congr (z3Mul_comm y x) (hquad y x hy1 hy2 (Or.inr (Or.inl ⟨hx1, hxsq⟩)))
        | inr hy1n =>
          have h2 : zLe (0, 0) (z3Mul x y).2 := by
            have hbc : zLe (0, 0) (zMul x.2 y.1) :=
              zLe_congr (zEq_refl _) (zEq_trans (zMul_neg_l x.2 (zNeg y.1)) (zEq_trans (zNeg_congr (zMul_neg_r x.2 y.1)) (zNeg_neg _)))
                (zMul_nonneg (zLe_neg (zLe_of_zLt hx2n)) (zLe_neg (zLe_of_zLt hy1n)))
            exact zLe_add (zMul_nonneg hx1 hy2) hbc
          have hnorm : zLe (0, 0) (zSub (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)) (zMul (z3Mul x y).1 (z3Mul x y).1)) := by
            have hn : zEq (zSub (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)) (zMul (z3Mul x y).1 (z3Mul x y).1))
                          (zMul (zSub (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2)))
                                (zSub (zMul (3, 0) (zMul y.2 y.2)) (zMul y.1 y.1))) := by
              have hneg1 : zEq (zSub (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)) (zMul (z3Mul x y).1 (z3Mul x y).1))
                               (zNeg (zSub (zMul (z3Mul x y).1 (z3Mul x y).1) (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2)))) := by
                dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm _ (zMul (z3Mul x y).1 (z3Mul x y).1).2, Nat.add_comm _ (zMul (z3Mul x y).1 (z3Mul x y).1).1]
              have hneg2 : zEq (zNeg (zSub (zMul y.1 y.1) (zMul (3, 0) (zMul y.2 y.2))))
                               (zSub (zMul (3, 0) (zMul y.2 y.2)) (zMul y.1 y.1)) := by
                dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm _ (zMul y.1 y.1).2, Nat.add_comm _ (zMul y.1 y.1).1]
              exact zEq_trans hneg1 (zEq_trans (zNeg_congr (z3_norm_mul x y)) (zEq_trans (zEq_symm (zMul_neg_r _ _)) (zMul_congr (zEq_refl _) hneg2)))
            exact zLe_congr (zEq_refl _) (zEq_symm hn) (zMul_nonneg (zSub_nonneg_of_le hxsq) (zSub_nonneg_of_le hysq))
          exact Or.inr (Or.inr ⟨h2, zLe_iff_sub_nonneg hnorm⟩)
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hysq⟩ | ⟨hy2, hysq⟩
    · exact z3NonNeg_congr (z3Mul_comm y x) (hquad y x hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩)))
    · exact z3NonNeg_congr (z3Mul_comm y x) (by
        cases zLe_or_zLt (0, 0) y.2 with
        | inl hy2 => exact hquad y x hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩))
        | inr hy2n =>
          cases zLe_or_zLt (0, 0) x.1 with
          | inl hx1 => exact z3NonNeg_congr (z3Mul_comm x y) (hquad x y hx1 hx2 (Or.inr (Or.inl ⟨hy1, hysq⟩)))
          | inr hx1n =>
            have h2 : zLe (0, 0) (z3Mul y x).2 := by
              have hbc : zLe (0, 0) (zMul y.2 x.1) :=
                zLe_congr (zEq_refl _) (zEq_trans (zMul_neg_l y.2 (zNeg x.1)) (zEq_trans (zNeg_congr (zMul_neg_r y.2 x.1)) (zNeg_neg _)))
                  (zMul_nonneg (zLe_neg (zLe_of_zLt hy2n)) (zLe_neg (zLe_of_zLt hx1n)))
              exact zLe_add (zMul_nonneg hy1 hx2) hbc
            have hnorm : zLe (0, 0) (zSub (zMul (3, 0) (zMul (z3Mul y x).2 (z3Mul y x).2)) (zMul (z3Mul y x).1 (z3Mul y x).1)) := by
              have hneg1 : zEq (zSub (zMul (3, 0) (zMul (z3Mul y x).2 (z3Mul y x).2)) (zMul (z3Mul y x).1 (z3Mul y x).1))
                               (zNeg (zSub (zMul (z3Mul y x).1 (z3Mul y x).1) (zMul (3, 0) (zMul (z3Mul y x).2 (z3Mul y x).2)))) := by
                dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm _ (zMul (z3Mul y x).1 (z3Mul y x).1).2, Nat.add_comm _ (zMul (z3Mul y x).1 (z3Mul y x).1).1]
              have hneg2 : zEq (zNeg (zSub (zMul x.1 x.1) (zMul (3, 0) (zMul x.2 x.2))))
                               (zSub (zMul (3, 0) (zMul x.2 x.2)) (zMul x.1 x.1)) := by
                dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm _ (zMul x.1 x.1).2, Nat.add_comm _ (zMul x.1 x.1).1]
              have hn := zEq_trans hneg1 (zEq_trans (zNeg_congr (z3_norm_mul y x)) (zEq_trans (zEq_symm (zMul_neg_r _ _)) (zMul_congr (zEq_refl _) hneg2)))
              exact zLe_congr (zEq_refl _) (zEq_symm hn) (zMul_nonneg (zSub_nonneg_of_le hysq) (zSub_nonneg_of_le hxsq))
            exact Or.inr (Or.inr ⟨h2, zLe_iff_sub_nonneg hnorm⟩))
    · cases zLe_or_zLt (0, 0) x.1 with
      | inl hx1 => exact hquad x y hx1 hx2 (Or.inr (Or.inr ⟨hy2, hysq⟩))
      | inr hx1n =>
        cases zLe_or_zLt (0, 0) y.1 with
        | inl hy1 => exact z3NonNeg_congr (z3Mul_comm y x) (hquad y x hy1 hy2 (Or.inr (Or.inr ⟨hx2, hxsq⟩)))
        | inr hy1n =>
          have h1 : zLe (0, 0) (z3Mul x y).1 := by
            have hac : zLe (0, 0) (zMul x.1 y.1) :=
              zLe_congr (zEq_refl _) (zEq_trans (zMul_neg_l x.1 (zNeg y.1)) (zEq_trans (zNeg_congr (zMul_neg_r x.1 y.1)) (zNeg_neg _)))
                (zMul_nonneg (zLe_neg (zLe_of_zLt hx1n)) (zLe_neg (zLe_of_zLt hy1n)))
            exact zLe_add hac (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (zMul_nonneg hx2 hy2))
          have hnorm : zLe (0, 0) (zSub (zMul (z3Mul x y).1 (z3Mul x y).1) (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2))) := by
            have hneg_prod (u v : Z) : zEq (zMul (zNeg u) (zNeg v)) (zMul u v) :=
              zEq_trans (zMul_neg_l u (zNeg v)) (zEq_trans (zNeg_congr (zMul_neg_r u v)) (zNeg_neg _))
            have hneg_sub (u v : Z) : zEq (zSub v u) (zNeg (zSub u v)) := by
              dsimp [zEq, zSub, zNeg]; rw [Nat.add_comm v.1 u.2, Nat.add_comm u.1 v.2]
            have hn : zEq (zMul (zSub (zMul (3, 0) (zMul x.2 x.2)) (zMul x.1 x.1))
                                (zSub (zMul (3, 0) (zMul y.2 y.2)) (zMul y.1 y.1)))
                          (zSub (zMul (z3Mul x y).1 (z3Mul x y).1) (zMul (3, 0) (zMul (z3Mul x y).2 (z3Mul x y).2))) :=
              zEq_trans (zMul_congr (hneg_sub _ _) (hneg_sub _ _))
                (zEq_trans (hneg_prod _ _) (zEq_symm (z3_norm_mul x y)))
            exact zLe_congr (zEq_refl _) hn (zMul_nonneg (zSub_nonneg_of_le hxsq) (zSub_nonneg_of_le hysq))
          exact Or.inr (Or.inl ⟨h1, zLe_iff_sub_nonneg hnorm⟩)

private theorem z3NonNeg_sq (x : Z3) : z3NonNeg (z3Mul x x) :=
  match z3NonNeg_or_neg x with
  | Or.inl h => z3NonNeg_mul h h
  | Or.inr hn =>
    have heq : z3Eq (z3Mul (z3Neg x) (z3Neg x)) (z3Mul x x) :=
      z3Eq_trans (z3Mul_neg_l x (z3Neg x)) (z3Eq_trans (z3Neg_congr (z3Mul_neg_r x x)) ⟨zNeg_neg _, zNeg_neg _⟩)
    z3NonNeg_congr heq (z3NonNeg_mul hn hn)

private theorem z3Pos_ofZ_to_zLt {a : Z} (h : z3Pos (z3OfZ a)) : zLt (0, 0) a := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact h1
  · exact False.elim (Nat.lt_irrefl 0 h2)
  · exact h1
  · exact False.elim (Nat.lt_irrefl 0 h2)

private theorem z3AbsLe_congr {x x' b b' : Z3} (hx : z3Eq x x') (hb : z3Eq b b') (h : z3AbsLe x b) :
    z3AbsLe x' b' :=
  ⟨z3NonNeg_congr (z3Add_congr hb hx) h.1, z3NonNeg_congr (z3Sub_congr hb hx) h.2⟩

private theorem z3AbsLe_mul {x y bx by_ : Z3} (hx : z3AbsLe x bx) (hy : z3AbsLe y by_) :
    z3AbsLe (z3Mul x y) (z3Mul bx by_) := by
  -- 2*(bx*by + x*y) = (bx+x)*(by+y) + (bx-x)*(by-y) ≥ 0,
  -- 2*(bx*by - x*y) = (bx+x)*(by-y) + (bx-x)*(by+y) ≥ 0!
  have h2pos : zLt (0, 0) (2, 0) := zLt_ofNat_pos (by decide : 0 < 2)
  have hcancel (z : Z3) (h2 : z3NonNeg (z3Mul (z3OfZ (2, 0)) z)) : z3NonNeg z := by
    cases z3Pos_or_neg_nonNeg (z3Neg z) with
    | inr hnn => exact z3NonNeg_congr ⟨zNeg_neg z.1, zNeg_neg z.2⟩ hnn
    | inl hnegp =>
      have hp2 := z3Pos_mul_pos_Z h2pos hnegp
      have hp2' := z3Pos_congr (z3Mul_neg_r (z3OfZ (2, 0)) z) hp2
      exact False.elim (z3Pos_not_nonNeg_neg hp2' (z3NonNeg_congr ⟨zEq_symm (zNeg_neg _), zEq_symm (zNeg_neg _)⟩ h2))
  have h2Z (a : Z) : zEq (zAdd a a) (zMul (2, 0) a) := by
    dsimp [zEq, zAdd, zMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.two_mul, Nat.two_mul]
  have h2eq (u : Z3) : z3Eq (z3Add u u) (z3Mul (z3OfZ (2, 0)) u) :=
    ⟨zEq_trans (h2Z u.1) (zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _))),
     zEq_trans (h2Z u.2) (zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)))⟩
  have hsum (U V : Z3) : z3Eq (z3Add (z3Add U V) (z3Sub U V)) (z3Add U U) :=
    ⟨zEq_add_add_sub_pair U.1 V.1, zEq_add_add_sub_pair U.2 V.2⟩
  constructor
  · apply hcancel
    have hid : z3Eq (z3Add (z3Mul (z3Add bx x) (z3Add by_ y)) (z3Mul (z3Sub bx x) (z3Sub by_ y)))
                    (z3Mul (z3OfZ (2, 0)) (z3Add (z3Mul bx by_) (z3Mul x y))) := by
      -- (bx*by + bx*y + x*by + x*y) + (bx*by - bx*y - x*by + x*y) = 2*(bx*by + x*y)
      have he1 : z3Eq (z3Mul (z3Add bx x) (z3Add by_ y))
                      (z3Add (z3Add (z3Mul bx by_) (z3Mul x y)) (z3Add (z3Mul bx y) (z3Mul x by_))) := by
        refine z3Eq_trans (z3Add_mul bx x _) (z3Eq_trans (z3Add_congr (z3Mul_add bx by_ y) (z3Mul_add x by_ y)) ?_)
        refine z3Eq_trans (z3Add_congr (z3Eq_refl _) (z3Add_comm _ _)) ⟨zAdd_swap4 _ _ _ _, zAdd_swap4 _ _ _ _⟩
      have he2 : z3Eq (z3Mul (z3Sub bx x) (z3Sub by_ y))
                      (z3Sub (z3Add (z3Mul bx by_) (z3Mul x y)) (z3Add (z3Mul bx y) (z3Mul x by_))) :=
        z3Eq_trans (z3Sub_mul bx x _) (z3Eq_trans (z3Sub_congr (z3Mul_sub bx by_ y) (z3Mul_sub x by_ y))
          ⟨zEq_sub_sub_eq _ _ _ _, zEq_sub_sub_eq _ _ _ _⟩)
      exact z3Eq_trans (z3Add_congr he1 he2) (z3Eq_trans (hsum _ _) (h2eq _))
    exact z3NonNeg_congr hid (z3NonNeg_add (z3NonNeg_mul hx.1 hy.1) (z3NonNeg_mul hx.2 hy.2))
  · apply hcancel
    have hid : z3Eq (z3Add (z3Mul (z3Add bx x) (z3Sub by_ y)) (z3Mul (z3Sub bx x) (z3Add by_ y)))
                    (z3Mul (z3OfZ (2, 0)) (z3Sub (z3Mul bx by_) (z3Mul x y))) := by
      have he1 : z3Eq (z3Mul (z3Add bx x) (z3Sub by_ y))
                      (z3Add (z3Sub (z3Mul bx by_) (z3Mul x y)) (z3Sub (z3Mul x by_) (z3Mul bx y))) :=
        z3Eq_trans (z3Add_mul bx x _) (z3Eq_trans (z3Add_congr (z3Mul_sub bx by_ y) (z3Mul_sub x by_ y))
          ⟨zEq_add_sub_swap _ _ _ _, zEq_add_sub_swap _ _ _ _⟩)
      have he2 : z3Eq (z3Mul (z3Sub bx x) (z3Add by_ y))
                      (z3Sub (z3Sub (z3Mul bx by_) (z3Mul x y)) (z3Sub (z3Mul x by_) (z3Mul bx y))) :=
        z3Eq_trans (z3Sub_mul bx x _) (z3Eq_trans (z3Sub_congr (z3Mul_add bx by_ y) (z3Mul_add x by_ y))
          ⟨zEq_sub_add_add _ _ _ _, zEq_sub_add_add _ _ _ _⟩)
      exact z3Eq_trans (z3Add_congr he1 he2) (z3Eq_trans (hsum _ _) (h2eq _))
    exact z3NonNeg_congr hid (z3NonNeg_add (z3NonNeg_mul hx.1 hy.2) (z3NonNeg_mul hx.2 hy.1))

private theorem z3AbsLe_pow {x b : Z3} (h : z3AbsLe x b) : ∀ k : Nat, z3AbsLe (z3Pow x k) (z3Pow b k)
  | 0 => ⟨Or.inl ⟨by dsimp [zLe, zAdd]; exact Nat.zero_le _, by dsimp [zLe, zAdd]; exact Nat.zero_le _⟩,
          Or.inl ⟨by dsimp [zLe, zSub]; exact Nat.le_refl _, by dsimp [zLe, zSub]; exact Nat.le_refl _⟩⟩
  | k + 1 => z3AbsLe_mul h (z3AbsLe_pow h k)

/-! ### Homogeneous 4-Variable `ℤ[√3]` Polynomials (`Z3Poly`) & Exact `lo7/abs7` Positivity Checker -/

structure Z3Term where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  et : Nat
  ca : Int
  cb : Int

def Z3Term.tdeg (t : Z3Term) : Nat := t.e0 + t.e1 + t.e2 + t.et

abbrev Z3Poly := List Z3Term

private def keyEq (a b : Z3Term) : Bool :=
  Nat.beq a.e0 b.e0 && Nat.beq a.e1 b.e1 && Nat.beq a.e2 b.e2 && Nat.beq a.et b.et

private def keyLt (a b : Z3Term) : Bool :=
  if Nat.beq a.e0 b.e0 then
    if Nat.beq a.e1 b.e1 then
      if Nat.beq a.e2 b.e2 then Nat.blt a.et b.et
      else Nat.blt a.e2 b.e2
    else Nat.blt a.e1 b.e1
  else Nat.blt a.e0 b.e0

private def z3IntZero (a b : Int) : Bool :=
  iLe a 0 && iLe 0 a && iLe b 0 && iLe 0 b

def pMergeCons (a : Z3Term) (as : Z3Poly) (mergeTail : Z3Poly → Z3Poly) : Z3Poly → Z3Poly
  | [] => a :: as
  | b :: bs =>
    if keyEq a b then
      let na := a.ca + b.ca
      let nb := a.cb + b.cb
      if z3IntZero na nb then mergeTail bs else { a with ca := na, cb := nb } :: mergeTail bs
    else if keyLt a b then
      a :: mergeTail (b :: bs)
    else
      b :: pMergeCons a as mergeTail bs

def pMerge : Z3Poly → Z3Poly → Z3Poly
  | [], q => q
  | a :: as, q => pMergeCons a as (pMerge as) q

def pMulTerm (t1 : Z3Term) : Z3Poly → Z3Poly
  | [] => []
  | t2 :: ts =>
    let na := t1.ca * t2.ca + 3 * t1.cb * t2.cb
    let nb := t1.ca * t2.cb + t1.cb * t2.ca
    if z3IntZero na nb then pMulTerm t1 ts
    else ⟨t1.e0 + t2.e0, t1.e1 + t2.e1, t1.e2 + t2.e2, t1.et + t2.et, na, nb⟩ :: pMulTerm t1 ts

def pConst (a b : Int) : Z3Poly := if z3IntZero a b then [] else [⟨0, 0, 0, 0, a, b⟩]
def pVar0 : Z3Poly := [⟨1, 0, 0, 0, 1, 0⟩]
def pVar1 : Z3Poly := [⟨0, 1, 0, 0, 1, 0⟩]
def pVar2 : Z3Poly := [⟨0, 0, 1, 0, 1, 0⟩]
def pVarT : Z3Poly := [⟨0, 0, 0, 1, 1, 0⟩]

def pAdd (p q : Z3Poly) : Z3Poly := pMerge p q
def pNeg : Z3Poly → Z3Poly
  | [] => []
  | t :: ts => { t with ca := -t.ca, cb := -t.cb } :: pNeg ts
def pSub (p q : Z3Poly) : Z3Poly := pMerge p (pNeg q)
def pScale (a b : Int) : Z3Poly → Z3Poly
  | [] => []
  | t :: ts =>
    let na := a * t.ca + 3 * b * t.cb
    let nb := a * t.cb + b * t.ca
    if z3IntZero na nb then pScale a b ts
    else { t with ca := na, cb := nb } :: pScale a b ts
def pMul : Z3Poly → Z3Poly → Z3Poly
  | [], _ => []
  | t1 :: ts, q => pMerge (pMulTerm t1 q) (pMul ts q)

def Z3Poly.degLe (deg : Nat) : Z3Poly → Bool
  | [] => true
  | t :: ts => Nat.ble t.tdeg deg && Z3Poly.degLe deg ts

def evalTerm (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) (t : Z3Term) : Z3 :=
  z3Mul (z3OfInt t.ca t.cb)
    (z3Mul (z3Pow w0 t.e0) (z3Mul (z3Pow w1 t.e1) (z3Mul (z3Pow w2 t.e2)
      (z3Mul (z3Pow wt t.et) (z3Pow (z3OfZ D) (deg - t.tdeg))))))

def evalPoly (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) : Z3Poly → Z3
  | [] => z3Zero
  | t :: ts => z3Add (evalTerm w0 w1 w2 wt D deg t) (evalPoly w0 w1 w2 wt D deg ts)

private theorem z3OfInt_add (a1 b1 a2 b2 : Int) :
    z3Eq (z3OfInt (a1 + a2) (b1 + b2)) (z3Add (z3OfInt a1 b1) (z3OfInt a2 b2)) :=
  ⟨toZ_add a1 a2, toZ_add b1 b2⟩

private theorem z3OfInt_neg (a b : Int) :
    z3Eq (z3OfInt (-a) (-b)) (z3Neg (z3OfInt a b)) :=
  ⟨toZ_neg a, toZ_neg b⟩

private theorem z3OfInt_mul (a1 b1 a2 b2 : Int) :
    z3Eq (z3OfInt (a1 * a2 + 3 * b1 * b2) (a1 * b2 + b1 * a2))
         (z3Mul (z3OfInt a1 b1) (z3OfInt a2 b2)) := by
  constructor
  · refine zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul a1 a2) ?_)
    exact zEq_trans (toZ_mul (3 * b1) b2) (zEq_trans (zMul_congr (toZ_mul 3 b1) (zEq_refl _)) (zMul_assoc (3, 0) (toZ b1) (toZ b2)))
  · exact zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul a1 b2) (toZ_mul b1 a2))

private theorem z3IntZero_spec {a b : Int} (h : z3IntZero a b = true) : z3Eq (z3OfInt a b) z3Zero := by
  dsimp [z3IntZero] at h
  obtain ⟨h123, hb2⟩ := bool_and_elim h
  obtain ⟨h12, hb1⟩ := bool_and_elim h123
  obtain ⟨ha1, ha2⟩ := bool_and_elim h12
  exact ⟨zEq_of_iLe_both ha1 ha2, zEq_of_iLe_both hb1 hb2⟩

private theorem keyEq_spec {a b : Z3Term} (h : keyEq a b = true) :
    a.e0 = b.e0 ∧ a.e1 = b.e1 ∧ a.e2 = b.e2 ∧ a.et = b.et := by
  dsimp [keyEq] at h
  obtain ⟨h012, ht⟩ := bool_and_elim h
  obtain ⟨h01, h2⟩ := bool_and_elim h012
  obtain ⟨h0, h1⟩ := bool_and_elim h01
  exact ⟨nat_eq_of_beq _ _ h0, nat_eq_of_beq _ _ h1, nat_eq_of_beq _ _ h2, nat_eq_of_beq _ _ ht⟩

private theorem z3Add_swap4 (a b c d : Z3) :
    z3Eq (z3Add (z3Add a b) (z3Add c d)) (z3Add (z3Add a c) (z3Add b d)) :=
  ⟨zAdd_swap4 _ _ _ _, zAdd_swap4 _ _ _ _⟩

private theorem evalPoly_mergeCons (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat)
    (a : Z3Term) (as : Z3Poly) (mergeTail : Z3Poly → Z3Poly)
    (hmt : ∀ r, z3Eq (evalPoly w0 w1 w2 wt D deg (mergeTail r))
                     (z3Add (evalPoly w0 w1 w2 wt D deg as) (evalPoly w0 w1 w2 wt D deg r))) :
    ∀ q : Z3Poly,
      z3Eq (evalPoly w0 w1 w2 wt D deg (pMergeCons a as mergeTail q))
           (z3Add (evalPoly w0 w1 w2 wt D deg (a :: as)) (evalPoly w0 w1 w2 wt D deg q))
  | [] => z3Eq_symm (z3Add_zero_r _)
  | b :: bs => by
    dsimp [pMergeCons]
    cases hkeq : keyEq a b with
    | true =>
      obtain ⟨he0, he1, he2, het⟩ := keyEq_spec hkeq
      have hmon : z3Mul (z3Pow w0 b.e0) (z3Mul (z3Pow w1 b.e1) (z3Mul (z3Pow w2 b.e2)
                    (z3Mul (z3Pow wt b.et) (z3Pow (z3OfZ D) (deg - b.tdeg))))) =
                  z3Mul (z3Pow w0 a.e0) (z3Mul (z3Pow w1 a.e1) (z3Mul (z3Pow w2 a.e2)
                    (z3Mul (z3Pow wt a.et) (z3Pow (z3OfZ D) (deg - a.tdeg))))) := by
        dsimp [Z3Term.tdeg]; rw [he0, he1, he2, het]
      have hcomb : z3Eq (z3Add (evalTerm w0 w1 w2 wt D deg a) (evalTerm w0 w1 w2 wt D deg b))
                        (evalTerm w0 w1 w2 wt D deg { a with ca := a.ca + b.ca, cb := a.cb + b.cb }) := by
        dsimp [evalTerm]; rw [hmon]
        exact z3Eq_trans (z3Eq_symm (z3Add_mul _ _ _)) (z3Mul_congr (z3Eq_symm (z3OfInt_add a.ca a.cb b.ca b.cb)) (z3Eq_refl _))
      have ihm := hmt bs
      cases hz : z3IntZero (a.ca + b.ca) (a.cb + b.cb) with
      | true =>
        dsimp [evalPoly]
        have h0 : z3Eq (evalTerm w0 w1 w2 wt D deg { a with ca := a.ca + b.ca, cb := a.cb + b.cb }) z3Zero :=
          z3Eq_trans (z3Mul_congr (z3IntZero_spec hz) (z3Eq_refl _)) (z3Mul_zero_l _)
        refine z3Eq_trans ihm ?_
        refine z3Eq_symm (z3Eq_trans (z3Add_swap4 _ _ _ _) ?_)
        exact z3Eq_trans (z3Add_congr (z3Eq_trans hcomb h0) (z3Eq_refl _)) (z3Add_zero_l _)
      | false =>
        dsimp [evalPoly]
        exact z3Eq_trans (z3Add_congr (z3Eq_symm hcomb) ihm) (z3Eq_symm (z3Add_swap4 _ _ _ _))
    | false =>
      cases hklt : keyLt a b with
      | true =>
        dsimp [evalPoly]
        exact z3Eq_trans (z3Add_congr (z3Eq_refl _) (hmt (b :: bs))) (z3Eq_symm (z3Add_assoc _ _ _))
      | false =>
        dsimp [evalPoly]
        have ihq := evalPoly_mergeCons w0 w1 w2 wt D deg a as mergeTail hmt bs
        refine z3Eq_trans (z3Add_congr (z3Eq_refl _) ihq) ?_
        exact z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _))
          (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Add_assoc _ _ _))

private theorem evalPoly_merge (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) :
    ∀ (p q : Z3Poly),
      z3Eq (evalPoly w0 w1 w2 wt D deg (pMerge p q))
           (z3Add (evalPoly w0 w1 w2 wt D deg p) (evalPoly w0 w1 w2 wt D deg q))
  | [], _ => z3Eq_symm (z3Add_zero_l _)
  | a :: as, q => evalPoly_mergeCons w0 w1 w2 wt D deg a as (pMerge as) (evalPoly_merge w0 w1 w2 wt D deg as) q

private theorem evalPoly_add (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) (p q : Z3Poly) :
    z3Eq (evalPoly w0 w1 w2 wt D deg (pAdd p q))
         (z3Add (evalPoly w0 w1 w2 wt D deg p) (evalPoly w0 w1 w2 wt D deg q)) :=
  evalPoly_merge w0 w1 w2 wt D deg p q

private theorem evalPoly_neg (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) (p : Z3Poly) :
    z3Eq (evalPoly w0 w1 w2 wt D deg (pNeg p)) (z3Neg (evalPoly w0 w1 w2 wt D deg p)) := by
  induction p with
  | nil => exact z3Eq_refl _
  | cons t ts ih =>
    dsimp [pNeg, evalPoly]
    have ht : z3Eq (evalTerm w0 w1 w2 wt D deg { t with ca := -t.ca, cb := -t.cb })
                   (z3Neg (evalTerm w0 w1 w2 wt D deg t)) :=
      z3Eq_trans (z3Mul_congr (z3OfInt_neg t.ca t.cb) (z3Eq_refl _)) (z3Mul_neg_l _ _)
    have hna (u v : Z3) : z3Eq (z3Add (z3Neg u) (z3Neg v)) (z3Neg (z3Add u v)) := ⟨rfl, rfl⟩
    exact z3Eq_trans (z3Add_congr ht ih) (hna _ _)

private theorem evalPoly_sub (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) (p q : Z3Poly) :
    z3Eq (evalPoly w0 w1 w2 wt D deg (pSub p q))
         (z3Sub (evalPoly w0 w1 w2 wt D deg p) (evalPoly w0 w1 w2 wt D deg q)) :=
  z3Eq_trans (evalPoly_merge w0 w1 w2 wt D deg p (pNeg q))
    (z3Add_congr (z3Eq_refl _) (evalPoly_neg w0 w1 w2 wt D deg q))

private theorem evalPoly_scale (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat) (a b : Int) (p : Z3Poly) :
    z3Eq (evalPoly w0 w1 w2 wt D deg (pScale a b p))
         (z3Mul (z3OfInt a b) (evalPoly w0 w1 w2 wt D deg p)) := by
  induction p with
  | nil => exact z3Eq_symm (z3Mul_zero_r _)
  | cons t ts ih =>
    dsimp [pScale, evalPoly]
    have ht : z3Eq (evalTerm w0 w1 w2 wt D deg { t with ca := a * t.ca + 3 * b * t.cb, cb := a * t.cb + b * t.ca })
                   (z3Mul (z3OfInt a b) (evalTerm w0 w1 w2 wt D deg t)) :=
      z3Eq_trans (z3Mul_congr (z3OfInt_mul a b t.ca t.cb) (z3Eq_refl _)) (z3Mul_assoc _ _ _)
    cases hz : z3IntZero (a * t.ca + 3 * b * t.cb) (a * t.cb + b * t.ca) with
    | true =>
      have h0 : z3Eq (z3Mul (z3OfInt a b) (evalTerm w0 w1 w2 wt D deg t)) z3Zero :=
        z3Eq_trans (z3Eq_symm ht) (z3Eq_trans (z3Mul_congr (z3IntZero_spec hz) (z3Eq_refl _)) (z3Mul_zero_l _))
      exact z3Eq_trans ih (z3Eq_symm (z3Eq_trans (z3Mul_add _ _ _) (z3Eq_trans (z3Add_congr h0 (z3Eq_refl _)) (z3Add_zero_l _))))
    | false =>
      dsimp [evalPoly]
      exact z3Eq_trans (z3Add_congr ht ih) (z3Eq_symm (z3Mul_add _ _ _))

private theorem sub_add_sub_nat {d1 d2 s1 s2 : Nat} (h1 : s1 ≤ d1) (h2 : s2 ≤ d2) :
    (d1 + d2) - (s1 + s2) = (d1 - s1) + (d2 - s2) := by
  have heq : ((d1 - s1) + (d2 - s2)) + (s1 + s2) = d1 + d2 := by
    rw [Nat.add_add_add_comm, sub_add_eq h1, sub_add_eq h2]
  have hle : s1 + s2 ≤ d1 + d2 := Nat.add_le_add h1 h2
  apply eq_of_add_eq_add_r (c := s1 + s2)
  rw [sub_add_eq hle, heq]

private theorem evalTerm_mul (w0 w1 w2 wt : Z3) (D : Z) (d1 d2 : Nat) (t1 t2 : Z3Term)
    (h1 : t1.tdeg ≤ d1) (h2 : t2.tdeg ≤ d2) :
    z3Eq (evalTerm w0 w1 w2 wt D (d1 + d2)
            ⟨t1.e0 + t2.e0, t1.e1 + t2.e1, t1.e2 + t2.e2, t1.et + t2.et,
             t1.ca * t2.ca + 3 * t1.cb * t2.cb, t1.ca * t2.cb + t1.cb * t2.ca⟩)
         (z3Mul (evalTerm w0 w1 w2 wt D d1 t1) (evalTerm w0 w1 w2 wt D d2 t2)) := by
  dsimp [evalTerm]
  have hd : (t1.e0 + t2.e0) + (t1.e1 + t2.e1) + (t1.e2 + t2.e2) + (t1.et + t2.et) = t1.tdeg + t2.tdeg := by
    dsimp [Z3Term.tdeg]
    rw [Nat.add_add_add_comm t1.e0 t2.e0 t1.e1 t2.e1,
        Nat.add_add_add_comm (t1.e0 + t1.e1) (t2.e0 + t2.e1) t1.e2 t2.e2,
        Nat.add_add_add_comm (t1.e0 + t1.e1 + t1.e2) (t2.e0 + t2.e1 + t2.e2) t1.et t2.et]
  have hsub : d1 + d2 - ((t1.e0 + t2.e0) + (t1.e1 + t2.e1) + (t1.e2 + t2.e2) + (t1.et + t2.et)) =
              (d1 - t1.tdeg) + (d2 - t2.tdeg) := by
    rw [hd]; exact sub_add_sub_nat h1 h2
  dsimp [Z3Term.tdeg] at hsub ⊢
  rw [hsub]
  have hzip (a1 b1 a2 b2 : Z3) : z3Eq (z3Mul (z3Mul a1 a2) (z3Mul b1 b2)) (z3Mul (z3Mul a1 b1) (z3Mul a2 b2)) :=
    z3Eq_trans (z3Mul_assoc a1 a2 _) (z3Eq_trans (z3Mul_congr (z3Eq_refl a1) (z3Mul_swap_mid a2 b1 b2)) (z3Eq_symm (z3Mul_assoc a1 b1 _)))
  have hD := z3Pow_add (z3OfZ D) (d1 - (t1.e0 + t1.e1 + t1.e2 + t1.et)) (d2 - (t2.e0 + t2.e1 + t2.e2 + t2.et))
  have ht := z3Eq_trans (z3Mul_congr (z3Pow_add wt t1.et t2.et) hD) (hzip _ _ _ _)
  have h2' := z3Eq_trans (z3Mul_congr (z3Pow_add w2 t1.e2 t2.e2) ht) (hzip _ _ _ _)
  have h1' := z3Eq_trans (z3Mul_congr (z3Pow_add w1 t1.e1 t2.e1) h2') (hzip _ _ _ _)
  have h0' := z3Eq_trans (z3Mul_congr (z3Pow_add w0 t1.e0 t2.e0) h1') (hzip _ _ _ _)
  exact z3Eq_trans (z3Mul_congr (z3OfInt_mul t1.ca t1.cb t2.ca t2.cb) h0') (hzip _ _ _ _)

private theorem evalPoly_mulTerm (w0 w1 w2 wt : Z3) (D : Z) (d1 d2 : Nat) (t1 : Z3Term) (ht1 : t1.tdeg ≤ d1)
    (q : Z3Poly) (hq : q.degLe d2 = true) :
    z3Eq (evalPoly w0 w1 w2 wt D (d1 + d2) (pMulTerm t1 q))
         (z3Mul (evalTerm w0 w1 w2 wt D d1 t1) (evalPoly w0 w1 w2 wt D d2 q)) := by
  induction q with
  | nil => exact z3Eq_symm (z3Mul_zero_r _)
  | cons t2 ts ih =>
    dsimp [Z3Poly.degLe] at hq
    obtain ⟨ht2b, hts⟩ := bool_and_elim hq
    have ht2 : t2.tdeg ≤ d2 := nat_le_of_ble _ _ ht2b
    dsimp [pMulTerm, evalPoly]
    have htm := evalTerm_mul w0 w1 w2 wt D d1 d2 t1 t2 ht1 ht2
    cases hz : z3IntZero (t1.ca * t2.ca + 3 * t1.cb * t2.cb) (t1.ca * t2.cb + t1.cb * t2.ca) with
    | true =>
      have h0 : z3Eq (z3Mul (evalTerm w0 w1 w2 wt D d1 t1) (evalTerm w0 w1 w2 wt D d2 t2)) z3Zero :=
        z3Eq_trans (z3Eq_symm htm) (z3Eq_trans (z3Mul_congr (z3IntZero_spec hz) (z3Eq_refl _)) (z3Mul_zero_l _))
      exact z3Eq_trans (ih hts)
        (z3Eq_symm (z3Eq_trans (z3Mul_add _ _ _) (z3Eq_trans (z3Add_congr h0 (z3Eq_refl _)) (z3Add_zero_l _))))
    | false =>
      dsimp [evalPoly]
      exact z3Eq_trans (z3Add_congr htm (ih hts)) (z3Eq_symm (z3Mul_add _ _ _))

private theorem evalPoly_mul (w0 w1 w2 wt : Z3) (D : Z) (d1 d2 : Nat) (p q : Z3Poly)
    (hp : p.degLe d1 = true) (hq : q.degLe d2 = true) :
    z3Eq (evalPoly w0 w1 w2 wt D (d1 + d2) (pMul p q))
         (z3Mul (evalPoly w0 w1 w2 wt D d1 p) (evalPoly w0 w1 w2 wt D d2 q)) := by
  induction p with
  | nil => exact z3Eq_symm (z3Mul_zero_l _)
  | cons t1 ts ih =>
    dsimp [Z3Poly.degLe] at hp
    obtain ⟨ht1b, hts⟩ := bool_and_elim hp
    have ht1 : t1.tdeg ≤ d1 := nat_le_of_ble _ _ ht1b
    dsimp [pMul, evalPoly]
    exact z3Eq_trans (evalPoly_merge w0 w1 w2 wt D (d1 + d2) (pMulTerm t1 q) (pMul ts q))
      (z3Eq_trans (z3Add_congr (evalPoly_mulTerm w0 w1 w2 wt D d1 d2 t1 ht1 q hq) (ih hts))
        (z3Eq_symm (z3Add_mul _ _ _)))

/-! ### Exact 7-Digit Rational Enclosure for `ℤ[√3]` Coefficients & `polyPosOnBox` -/

def S3_DEN : Int := 10000000
def S3_LO  : Int := 17320508
def S3_HI  : Int := 17320509

def z3Lo7 (a b : Int) : Int :=
  S3_DEN * a + (if iLe 0 b then S3_LO else S3_HI) * b

def z3Hi7 (a b : Int) : Int :=
  S3_DEN * a + (if iLe 0 b then S3_HI else S3_LO) * b

def z3Abs7 (a b : Int) : Int :=
  let lo := iabs (z3Lo7 a b)
  let hi := iabs (z3Hi7 a b)
  if iLe lo hi then hi else lo

private theorem z3_sqrt3_lo7 : z3NonNeg (toZ (-S3_LO), toZ S3_DEN) :=
  Or.inr (Or.inr ⟨by dsimp [zLe, toZ, S3_DEN]; exact Nat.zero_le _,
                  by dsimp [zLe, zMul, toZ, S3_LO, S3_DEN]; decide⟩)

private theorem z3_sqrt3_hi7 : z3NonNeg (toZ S3_HI, toZ (-S3_DEN)) :=
  Or.inr (Or.inl ⟨by dsimp [zLe, toZ, S3_HI]; exact Nat.zero_le _,
                  by dsimp [zLe, zMul, toZ, S3_HI, S3_DEN]; decide⟩)

private theorem z3Lo7_sound (a b : Int) :
    z3NonNeg (z3Sub (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt a b)) (z3OfZ (toZ (z3Lo7 a b)))) := by
  dsimp [z3Lo7]
  cases hb : iLe 0 b with
  | true =>
    have hb_nn : zLe (0, 0) (toZ b) := zLe_of_iLe 0 b hb
    have hmul := z3NonNeg_mul_Z hb_nn z3_sqrt3_lo7
    refine z3NonNeg_congr ?_ hmul
    -- b * (-S3_LO + S3_DEN*√3) = S3_DEN*(a + b*√3) - (S3_DEN*a + S3_LO*b)
    constructor
    · refine zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) (toZ_neg S3_LO)) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) ?_
      refine zEq_trans (zAdd_zero_r _) ?_
      have hR : zEq (zSub (zAdd (zMul (toZ S3_DEN) (toZ a)) (zMul (3, 0) (zMul (0, 0) (toZ b)))) (toZ (S3_DEN * a + S3_LO * b)))
                    (zNeg (zMul (toZ S3_LO) (toZ b))) := by
        refine zEq_trans (zSub_congr (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _))
          (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul S3_DEN a) (toZ_mul S3_LO b)))) ?_
        exact zEq_sub_add_self (zMul (toZ S3_DEN) (toZ a)) (zMul (toZ S3_LO) (toZ b))
      exact zEq_trans (zMul_neg_r (toZ b) (toZ S3_LO)) (zEq_trans (zNeg_congr (zMul_comm (toZ b) (toZ S3_LO))) (zEq_symm hR))
    · refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zEq_trans (zAdd_zero_r _) ?_)
      exact zEq_trans (zMul_comm (toZ b) (toZ S3_DEN))
        (zEq_symm (zEq_trans (zSub_congr (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)) (zEq_refl _)) (zAdd_zero_r _)))
  | false =>
    have hb_neg : zLe (0, 0) (zNeg (toZ b)) := zLe_neg (zLe_of_zLt (zLt_of_iLe_false 0 b hb))
    have hmul := z3NonNeg_mul_Z hb_neg z3_sqrt3_hi7
    refine z3NonNeg_congr ?_ hmul
    constructor
    · refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zEq_trans (zAdd_zero_r _) ?_)
      have hR : zEq (zSub (zAdd (zMul (toZ S3_DEN) (toZ a)) (zMul (3, 0) (zMul (0, 0) (toZ b)))) (toZ (S3_DEN * a + S3_HI * b)))
                    (zNeg (zMul (toZ S3_HI) (toZ b))) := by
        refine zEq_trans (zSub_congr (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _))
          (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul S3_DEN a) (toZ_mul S3_HI b)))) ?_
        exact zEq_sub_add_self (zMul (toZ S3_DEN) (toZ a)) (zMul (toZ S3_HI) (toZ b))
      exact zEq_trans (zMul_neg_l (toZ b) (toZ S3_HI)) (zEq_trans (zNeg_congr (zMul_comm (toZ b) (toZ S3_HI))) (zEq_symm hR))
    · refine zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) (toZ_neg S3_DEN)) (zMul_zero_l _)) (zEq_trans (zAdd_zero_r _) ?_)
      refine zEq_trans (zMul_neg_l (toZ b) (zNeg (toZ S3_DEN))) (zEq_trans (zNeg_congr (zMul_neg_r (toZ b) (toZ S3_DEN))) (zEq_trans (zNeg_neg _) ?_))
      exact zEq_trans (zMul_comm (toZ b) (toZ S3_DEN))
        (zEq_symm (zEq_trans (zSub_congr (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)) (zEq_refl _)) (zAdd_zero_r _)))

private theorem z3Hi7_sound (a b : Int) :
    z3NonNeg (z3Sub (z3OfZ (toZ (z3Hi7 a b))) (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt a b))) := by
  -- Use z3Lo7_sound (-a) (-b) via hi7(a, b) = -lo7(-a, -b)!
  -- Even simpler: direct 10-line mirror of z3Lo7_sound!
  dsimp [z3Hi7]
  cases hb : iLe 0 b with
  | true =>
    have hb_nn : zLe (0, 0) (toZ b) := zLe_of_iLe 0 b hb
    refine z3NonNeg_congr ?_ (z3NonNeg_mul_Z hb_nn z3_sqrt3_hi7)
    constructor
    · refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zEq_trans (zAdd_zero_r _) ?_)
      have hR : zEq (zSub (toZ (S3_DEN * a + S3_HI * b)) (zAdd (zMul (toZ S3_DEN) (toZ a)) (zMul (3, 0) (zMul (0, 0) (toZ b)))))
                    (zMul (toZ S3_HI) (toZ b)) :=
        zEq_trans (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul S3_DEN a) (toZ_mul S3_HI b)))
          (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _)))
          (zSub_add_cancel_l _ _)
      exact zEq_trans (zMul_comm (toZ b) (toZ S3_HI)) (zEq_symm hR)
    · refine zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) (toZ_neg S3_DEN)) (zMul_zero_l _)) (zEq_trans (zAdd_zero_r _) ?_)
      refine zEq_trans (zMul_neg_r (toZ b) (toZ S3_DEN)) (zEq_trans (zNeg_congr (zMul_comm (toZ b) (toZ S3_DEN))) ?_)
      exact zEq_symm (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)))
        (by dsimp [zEq, zSub, zNeg, z3OfZ, z3OfInt]; rw [Nat.zero_add, Nat.zero_add]))
  | false =>
    have hb_neg : zLe (0, 0) (zNeg (toZ b)) := zLe_neg (zLe_of_zLt (zLt_of_iLe_false 0 b hb))
    refine z3NonNeg_congr ?_ (z3NonNeg_mul_Z hb_neg z3_sqrt3_lo7)
    constructor
    · refine zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) (toZ_neg S3_LO)) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zEq_trans (zAdd_zero_r _) ?_)
      refine zEq_trans (zMul_neg_l (toZ b) (zNeg (toZ S3_LO))) (zEq_trans (zNeg_congr (zMul_neg_r (toZ b) (toZ S3_LO))) (zEq_trans (zNeg_neg _) ?_))
      have hR : zEq (zSub (toZ (S3_DEN * a + S3_LO * b)) (zAdd (zMul (toZ S3_DEN) (toZ a)) (zMul (3, 0) (zMul (0, 0) (toZ b)))))
                    (zMul (toZ S3_LO) (toZ b)) :=
        zEq_trans (zSub_congr (zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul S3_DEN a) (toZ_mul S3_LO b)))
          (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _)))
          (zSub_add_cancel_l _ _)
      exact zEq_trans (zMul_comm (toZ b) (toZ S3_LO)) (zEq_symm hR)
    · refine zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zEq_trans (zAdd_zero_r _) ?_)
      refine zEq_trans (zMul_neg_l (toZ b) (toZ S3_DEN)) (zEq_trans (zNeg_congr (zMul_comm (toZ b) (toZ S3_DEN))) ?_)
      exact zEq_symm (zEq_trans (zSub_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)))
        (by dsimp [zEq, zSub, zNeg, z3OfZ, z3OfInt]; rw [Nat.zero_add, Nat.zero_add]))

private theorem z3Abs7_sound (a b : Int) :
    z3AbsLe (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt a b)) (z3OfZ (toZ (z3Abs7 a b))) := by
  have hlo_le : zLe (toZ (iabs (z3Lo7 a b))) (toZ (z3Abs7 a b)) := by
    dsimp [z3Abs7]
    cases h : iLe (iabs (z3Lo7 a b)) (iabs (z3Hi7 a b)) with
    | true => exact zLe_of_iLe _ _ h
    | false => exact zLe_refl _
  have hhi_le : zLe (toZ (iabs (z3Hi7 a b))) (toZ (z3Abs7 a b)) := by
    dsimp [z3Abs7]
    cases h : iLe (iabs (z3Lo7 a b)) (iabs (z3Hi7 a b)) with
    | true => exact zLe_refl _
    | false => exact zLe_of_zLt (zLt_of_iLe_false _ _ h)
  have hlo_nn : zLe (0, 0) (zAdd (toZ (z3Abs7 a b)) (toZ (z3Lo7 a b))) :=
    zLe_congr (zEq_refl _) (zAdd_comm _ _) (zSub_nonneg_of_le (zLe_trans (zLe_neg hlo_le) (zAbsLe_iabs (z3Lo7 a b)).1))
  have hhi_nn : zLe (0, 0) (zSub (toZ (z3Abs7 a b)) (toZ (z3Hi7 a b))) :=
    zSub_nonneg_of_le (zLe_trans (zAbsLe_iabs (z3Hi7 a b)).2 hhi_le)
  have hz_nn (u : Z) (h : zLe (0, 0) u) : z3NonNeg (z3OfZ u) := Or.inl ⟨h, Nat.le_refl 0⟩
  constructor
  · have hadd := z3NonNeg_add (hz_nn _ hlo_nn) (z3Lo7_sound a b)
    refine z3NonNeg_congr ?_ hadd
    exact ⟨zEq_add_add_sub_cancel (toZ (z3Abs7 a b)) (toZ (z3Lo7 a b)) (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt a b)).1,
           zEq_trans (zAdd_zero_l _) (zEq_trans (zAdd_zero_r _) (zEq_symm (zAdd_zero_l _)))⟩
  · have hadd := z3NonNeg_add (hz_nn _ hhi_nn) (z3Hi7_sound a b)
    refine z3NonNeg_congr ?_ hadd
    exact ⟨zEq_add_sub_sub_cancel (toZ (z3Abs7 a b)) (toZ (z3Hi7 a b)) (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt a b)).1,
           zAdd_zero_l _⟩

-- Local box coordinate bounds on `B_loc = [0, 1/128] × [80/128, 82/128] × [53/128, 55/128] × [80/128, 82/128]`:
def B_DEN : Nat := 1000
def B_W0  : Nat := 141
def B_W1  : Nat := 141
def B_W2  : Nat := 265
def B_WT  : Nat := 55

def powInt (b : Int) : Nat → Int
  | 0 => 1
  | k + 1 => b * powInt b k

private theorem toZ_powInt (b : Nat) : ∀ k : Nat, zEq (toZ (powInt (b : Int) k)) (zOfNat (b ^ k))
  | 0 => rfl
  | k + 1 => by
    dsimp [powInt]
    refine zEq_trans (toZ_mul (b : Int) (powInt (b : Int) k)) (zEq_trans (zMul_congr (zEq_refl _) (toZ_powInt b k)) ?_)
    rw [Nat.pow_succ, Nat.mul_comm]; exact zMul_ofNat b (b ^ k)

private def zPowZ (x : Z) : Nat → Z
  | 0 => (1, 0)
  | k + 1 => zMul x (zPowZ x k)

private theorem z3Pow_ofZ (a : Z) : ∀ k : Nat, z3Eq (z3Pow (z3OfZ a) k) (z3OfZ (zPowZ a k))
  | 0 => z3Eq_refl _
  | k + 1 => z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Pow_ofZ a k)) (z3Eq_symm (z3OfZ_mul a _))

private theorem zPowZ_ofNat (n : Nat) : ∀ k : Nat, zEq (zPowZ (zOfNat n) k) (zOfNat (n ^ k))
  | 0 => rfl
  | k + 1 => by
    dsimp [zPowZ]
    refine zEq_trans (zMul_congr (zEq_refl _) (zPowZ_ofNat n k)) ?_
    rw [Nat.pow_succ, Nat.mul_comm]; exact zMul_ofNat n (n ^ k)

/-- Exact `Bool` positivity verifier for a degree-`deg` `Z3Poly` on `B_loc`. -/
def polyPosOnBox (deg : Nat) (p : Z3Poly) : Bool :=
  if !(p.degLe deg) then false
  else
    let rec go : Z3Poly → Int × Int
      | [] => (0, 0)
      | t :: ts =>
        let (lhs, rhs) := go ts
        let s := t.tdeg
        if Nat.beq s 0 then
          (lhs + z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg, rhs)
        else
          let m := z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0 * powInt (B_W1 : Int) t.e1 *
                   powInt (B_W2 : Int) t.e2 * powInt (B_WT : Int) t.et * powInt (B_DEN : Int) (deg - s)
          (lhs, rhs + m)
    let (lhs, rhs) := go p
    iLt rhs lhs

/-- Master `Z3Poly` Positivity Soundness Theorem:
    If `|1000·w_i| ≤ B_i·D` for `i ∈ {0,1,2,T}` and `D > 0` and `polyPosOnBox deg p = true`,
    then `evalPoly w0 w1 w2 wt D deg p > 0` strictly in `ℤ[√3]`! -/
theorem polyPosOnBox_sound (w0 w1 w2 wt : Z3) (D : Z) (hD : zLt (0, 0) D) (deg : Nat) (p : Z3Poly)
    (hw0 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w0) (z3OfZ (zMul (zOfNat B_W0) D)))
    (hw1 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w1) (z3OfZ (zMul (zOfNat B_W1) D)))
    (hw2 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w2) (z3OfZ (zMul (zOfNat B_W2) D)))
    (hwt : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) wt) (z3OfZ (zMul (zOfNat B_WT) D)))
    (hok : polyPosOnBox deg p = true) :
    z3Pos (evalPoly w0 w1 w2 wt D deg p) := by
  dsimp [polyPosOnBox] at hok
  cases hdeg : p.degLe deg with
  | false => rw [hdeg] at hok; exact Bool.noConfusion hok
  | true =>
    rw [hdeg] at hok
    have hlt_lr : zLt (toZ (polyPosOnBox.go deg p).2) (toZ (polyPosOnBox.go deg p).1) :=
      zLt_of_iLt _ _ hok
    let K : Z := zMul (toZ S3_DEN) (zOfNat (B_DEN ^ deg))
    have hK_pos : zLt (0, 0) K :=
      zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 10000000)) (zLt_ofNat_pos (pow_pos2 (by decide : 0 < B_DEN) deg))
    -- Prove by induction on `p`: K * evalPoly p ≥ (lhs - rhs) * D^deg!
    have hpow_pos : ∀ k, zLt (0, 0) (zPowZ D k) := fun k => by
      induction k with
      | zero => exact zLt_ofNat_pos (by decide : 0 < 1)
      | succ k ih => exact zMul_pos_pos hD ih
    have hDdeg_pos : zLt (0, 0) (zPowZ D deg) := hpow_pos deg
    have hDdeg : z3NonNeg (z3Pow (z3OfZ D) deg) :=
      z3NonNeg_congr (z3Eq_symm (z3Pow_ofZ D deg)) (Or.inl ⟨zLe_of_zLt hDdeg_pos, Nat.le_refl 0⟩)
    have hmain : ∀ q : Z3Poly, q.degLe deg = true →
        let r := polyPosOnBox.go deg q
        z3NonNeg (z3Sub (z3Mul (z3OfZ K) (evalPoly w0 w1 w2 wt D deg q))
                        (z3Mul (z3OfZ (zSub (toZ r.1) (toZ r.2))) (z3Pow (z3OfZ D) deg))) := by
      intro q hq
      induction q with
      | nil =>
        dsimp [polyPosOnBox.go, evalPoly]
        exact z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Sub_congr (z3Mul_zero_r _) (z3Mul_zero_l _)) ⟨zSub_self _, zSub_self _⟩))
          (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
      | cons t ts ih =>
        dsimp [Z3Poly.degLe] at hq
        obtain ⟨htb, hts⟩ := bool_and_elim hq
        have ht_le : t.tdeg ≤ deg := nat_le_of_ble _ _ htb
        have ihts := ih hts
        dsimp [polyPosOnBox.go, evalPoly]
        have hstep_comb (T_val L_add R_add : Z3)
            (hT : z3NonNeg (z3Sub T_val (z3Sub L_add R_add))) :
            z3NonNeg (z3Sub (z3Add T_val (z3Mul (z3OfZ K) (evalPoly w0 w1 w2 wt D deg ts)))
                            (z3Add (z3Sub L_add R_add)
                              (z3Mul (z3OfZ (zSub (toZ (polyPosOnBox.go deg ts).1) (toZ (polyPosOnBox.go deg ts).2)))
                                     (z3Pow (z3OfZ D) deg)))) := by
          have hring (a1 b1 a2 b2 : Z3) :
              z3Eq (z3Add (z3Sub a1 b1) (z3Sub a2 b2)) (z3Sub (z3Add a1 a2) (z3Add b1 b2)) :=
            ⟨zEq_add_sub_sub a1.1 b1.1 a2.1 b2.1, zEq_add_sub_sub a1.2 b1.2 a2.2 b2.2⟩
          exact z3NonNeg_congr (hring _ _ _ _) (z3NonNeg_add hT ihts)
        cases hs0 : Nat.beq t.tdeg 0 with
        | true =>
          have hs_eq : t.tdeg = 0 := nat_eq_of_beq _ _ hs0
          have h012 : t.e0 + t.e1 + t.e2 = 0 := (Nat.eq_zero_of_add_eq_zero hs_eq).1
          have het  : t.et = 0 := (Nat.eq_zero_of_add_eq_zero hs_eq).2
          have h01  : t.e0 + t.e1 = 0 := (Nat.eq_zero_of_add_eq_zero h012).1
          have he2  : t.e2 = 0 := (Nat.eq_zero_of_add_eq_zero h012).2
          have he0  : t.e0 = 0 := (Nat.eq_zero_of_add_eq_zero h01).1
          have he1  : t.e1 = 0 := (Nat.eq_zero_of_add_eq_zero h01).2
          have hT : z3NonNeg (z3Sub (z3Mul (z3OfZ K) (evalTerm w0 w1 w2 wt D deg t))
                                    (z3Mul (z3OfZ (toZ (z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg))) (z3Pow (z3OfZ D) deg))) := by
            have hteval : z3Eq (evalTerm w0 w1 w2 wt D deg t)
                               (z3Mul (z3OfInt t.ca t.cb) (z3Pow (z3OfZ D) deg)) := by
              dsimp [evalTerm]; rw [he0, he1, he2, het, hs_eq, Nat.sub_zero]
              exact z3Mul_congr (z3Eq_refl _)
                (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Mul_one_l _))))
            have hL : z3Eq (z3Mul (z3OfZ K) (evalTerm w0 w1 w2 wt D deg t))
                           (z3Mul (z3OfZ (zOfNat (B_DEN ^ deg)))
                             (z3Mul (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt t.ca t.cb)) (z3Pow (z3OfZ D) deg))) := by
              refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) hteval) ?_
              refine z3Eq_trans (z3Mul_congr (z3OfZ_mul (toZ S3_DEN) (zOfNat (B_DEN ^ deg))) (z3Eq_refl _)) ?_
              refine z3Eq_trans (z3Mul_congr (z3Mul_comm _ _) (z3Eq_refl _)) ?_
              exact z3Eq_trans (z3Mul_assoc _ _ _) (z3Mul_congr (z3Eq_refl _) (z3Eq_symm (z3Mul_assoc _ _ _)))
            have hR : z3Eq (z3Mul (z3OfZ (toZ (z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg))) (z3Pow (z3OfZ D) deg))
                           (z3Mul (z3OfZ (zOfNat (B_DEN ^ deg)))
                             (z3Mul (z3OfZ (toZ (z3Lo7 t.ca t.cb))) (z3Pow (z3OfZ D) deg))) := by
              have hc : zEq (toZ (z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg))
                            (zMul (zOfNat (B_DEN ^ deg)) (toZ (z3Lo7 t.ca t.cb))) :=
                zEq_trans (toZ_mul _ _) (zEq_trans (zMul_congr (zEq_refl _) (toZ_powInt B_DEN deg)) (zMul_comm _ _))
              have hc3 : z3Eq (z3OfZ (toZ (z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg)))
                              (z3OfZ (zMul (zOfNat (B_DEN ^ deg)) (toZ (z3Lo7 t.ca t.cb)))) := ⟨hc, rfl⟩
              exact z3Eq_trans (z3Mul_congr hc3 (z3Eq_refl _))
                (z3Eq_trans (z3Mul_congr (z3OfZ_mul _ _) (z3Eq_refl _)) (z3Mul_assoc _ _ _))
            refine z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Sub_congr hL hR)
              (z3Eq_trans (z3Eq_symm (z3Mul_sub _ _ _)) (z3Mul_congr (z3Eq_refl _) (z3Eq_symm (z3Sub_mul _ _ _)))))) ?_
            exact z3NonNeg_mul_Z (by dsimp [zLe, zOfNat]; exact Nat.zero_le _) (z3NonNeg_mul (z3Lo7_sound t.ca t.cb) hDdeg)
          have hT' : z3NonNeg (z3Sub (z3Mul (z3OfZ K) (evalTerm w0 w1 w2 wt D deg t))
                                     (z3Sub (z3Mul (z3OfZ (toZ (z3Lo7 t.ca t.cb * powInt (B_DEN : Int) deg))) (z3Pow (z3OfZ D) deg)) z3Zero)) :=
            z3NonNeg_congr (z3Sub_congr (z3Eq_refl _) (z3Eq_symm (z3Add_zero_r _))) hT
          have hcomb := hstep_comb _ _ z3Zero hT'
          refine z3NonNeg_congr (z3Sub_congr (z3Eq_symm (z3Mul_add _ _ _)) ?_) hcomb
          refine z3Eq_trans (z3Add_congr (z3Add_zero_r _) (z3Eq_refl _)) ?_
          refine z3Eq_trans (z3Eq_symm (z3Add_mul _ _ _)) (z3Mul_congr ?_ (z3Eq_refl _))
          refine z3Eq_trans (z3Eq_symm (z3OfZ_add _ _)) ⟨?_, rfl⟩
          have hadd_sub (a b c : Z) : zEq (zAdd a (zSub b c)) (zSub (zAdd b a) c) := by
            dsimp [zEq, zAdd, zSub]
            rw [← Nat.add_assoc a.1 b.1 c.2, Nat.add_comm a.1 b.1,
                ← Nat.add_assoc a.2 b.2 c.1, Nat.add_comm a.2 b.2]
          exact zEq_trans (hadd_sub _ _ _) (zSub_congr (zEq_symm (toZ_add _ _)) (zEq_refl _))
        | false =>
          -- Non-constant term: `|K * evalTerm t| ≤ m * D^deg`!
          let m := z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0 * powInt (B_W1 : Int) t.e1 *
                   powInt (B_W2 : Int) t.e2 * powInt (B_WT : Int) t.et * powInt (B_DEN : Int) (deg - t.tdeg)
          have hpow_mul (a b : Z3) (k : Nat) : z3Eq (z3Pow (z3Mul a b) k) (z3Mul (z3Pow a k) (z3Pow b k)) := by
            induction k with
            | zero => exact z3Eq_symm (z3Mul_one_l _)
            | succ k ih =>
              refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) ih) ?_
              exact z3Eq_trans (z3Mul_assoc a b _)
                (z3Eq_trans (z3Mul_congr (z3Eq_refl a) (z3Mul_swap_mid b (z3Pow a k) (z3Pow b k))) (z3Eq_symm (z3Mul_assoc a (z3Pow a k) _)))
          have hBD_split : deg = t.e0 + (t.e1 + (t.e2 + (t.et + (deg - t.tdeg)))) := by
            have h1 := sub_add_eq ht_le
            dsimp [Z3Term.tdeg] at h1
            rw [Nat.add_comm (deg - _) _] at h1
            rw [← Nat.add_assoc t.e0 t.e1, ← Nat.add_assoc (t.e0 + t.e1) t.e2,
                ← Nat.add_assoc (t.e0 + t.e1 + t.e2) t.et]; exact h1.symm
          have hP0 := z3AbsLe_pow hw0 t.e0
          have hP1 := z3AbsLe_pow hw1 t.e1
          have hP2 := z3AbsLe_pow hw2 t.e2
          have hPT := z3AbsLe_pow hwt t.et
          have hPD : z3AbsLe (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg))
                             (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg)) := by
            have hnn : z3NonNeg (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg)) := by
              have h1 : z3NonNeg (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) :=
                z3NonNeg_mul_Z (by dsimp [zLe, zOfNat]; exact Nat.zero_le _) (Or.inl ⟨zLe_of_zLt hD, Nat.le_refl 0⟩)
              induction (deg - t.tdeg) with
              | zero => exact Or.inl ⟨by dsimp [zLe]; exact Nat.zero_le _, Nat.le_refl 0⟩
              | succ k ih => exact z3NonNeg_mul h1 ih
            have h0eq : z3Eq z3Zero (z3Sub (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg))
                                           (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg))) :=
              ⟨zEq_symm (zSub_self _), zEq_symm (zSub_self _)⟩
            exact ⟨z3NonNeg_add hnn hnn, z3NonNeg_congr h0eq (Or.inl ⟨Nat.le_refl 0, Nat.le_refl 0⟩)⟩
          have hprod := z3AbsLe_mul (z3Abs7_sound t.ca t.cb)
            (z3AbsLe_mul hP0 (z3AbsLe_mul hP1 (z3AbsLe_mul hP2 (z3AbsLe_mul hPT hPD))))
          have hzip (a1 b1 a2 b2 : Z3) : z3Eq (z3Mul (z3Mul a1 a2) (z3Mul b1 b2)) (z3Mul (z3Mul a1 b1) (z3Mul a2 b2)) :=
            z3Eq_trans (z3Mul_assoc a1 a2 _) (z3Eq_trans (z3Mul_congr (z3Eq_refl a1) (z3Mul_swap_mid a2 b1 b2)) (z3Eq_symm (z3Mul_assoc a1 b1 _)))
          have hL_eq : z3Eq (z3Mul (z3Mul (z3OfZ (toZ S3_DEN)) (z3OfInt t.ca t.cb))
                              (z3Mul (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) w0) t.e0)
                                (z3Mul (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) w1) t.e1)
                                  (z3Mul (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) w2) t.e2)
                                    (z3Mul (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) wt) t.et)
                                      (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg)))))))
                            (z3Mul (z3OfZ K) (evalTerm w0 w1 w2 wt D deg t)) := by
            let B := z3OfZ (zOfNat B_DEN)
            have ht4 := z3Eq_trans (z3Mul_congr (hpow_mul B wt t.et) (hpow_mul B (z3OfZ D) (deg - t.tdeg)))
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3Pow_add B _ _)) (z3Eq_refl _)))
            have ht3 := z3Eq_trans (z3Mul_congr (hpow_mul B w2 t.e2) ht4)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3Pow_add B _ _)) (z3Eq_refl _)))
            have ht2 := z3Eq_trans (z3Mul_congr (hpow_mul B w1 t.e1) ht3)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3Pow_add B _ _)) (z3Eq_refl _)))
            have ht1 := z3Eq_trans (z3Mul_congr (hpow_mul B w0 t.e0) ht2)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3Pow_add B _ _)) (z3Eq_refl _)))
            have hBdeg : z3Eq (z3Pow B (t.e0 + (t.e1 + (t.e2 + (t.et + (deg - t.tdeg)))))) (z3OfZ (zOfNat (B_DEN ^ deg))) := by
              rw [← hBD_split]
              exact z3Eq_trans (z3Pow_ofZ (zOfNat B_DEN) deg) ⟨zPowZ_ofNat B_DEN deg, rfl⟩
            refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Eq_trans ht1 (z3Mul_congr hBdeg (z3Eq_refl _)))) ?_
            exact z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_refl _))
          have hR_eq : z3Eq (z3Mul (z3OfZ (toZ (z3Abs7 t.ca t.cb)))
                              (z3Mul (z3Pow (z3OfZ (zMul (zOfNat B_W0) D)) t.e0)
                                (z3Mul (z3Pow (z3OfZ (zMul (zOfNat B_W1) D)) t.e1)
                                  (z3Mul (z3Pow (z3OfZ (zMul (zOfNat B_W2) D)) t.e2)
                                    (z3Mul (z3Pow (z3OfZ (zMul (zOfNat B_WT) D)) t.et)
                                      (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) (z3OfZ D)) (deg - t.tdeg)))))))
                            (z3Mul (z3OfZ (toZ m)) (z3Pow (z3OfZ D) deg)) := by
            let Dz := z3OfZ D
            have hfac (n k : Nat) : z3Eq (z3Pow (z3OfZ (zMul (zOfNat n) D)) k)
                                         (z3Mul (z3OfZ (toZ (powInt (n : Int) k))) (z3Pow Dz k)) :=
              z3Eq_trans (z3Pow_congr (z3OfZ_mul (zOfNat n) D) k)
                (z3Eq_trans (hpow_mul _ Dz k)
                  (z3Mul_congr (z3Eq_trans (z3Pow_ofZ (zOfNat n) k) ⟨zEq_trans (zPowZ_ofNat n k) (zEq_symm (toZ_powInt n k)), rfl⟩) (z3Eq_refl _)))
            have hfacD : z3Eq (z3Pow (z3Mul (z3OfZ (zOfNat B_DEN)) Dz) (deg - t.tdeg))
                              (z3Mul (z3OfZ (toZ (powInt (B_DEN : Int) (deg - t.tdeg)))) (z3Pow Dz (deg - t.tdeg))) :=
              z3Eq_trans (hpow_mul _ Dz _)
                (z3Mul_congr (z3Eq_trans (z3Pow_ofZ (zOfNat B_DEN) _) ⟨zEq_trans (zPowZ_ofNat B_DEN _) (zEq_symm (toZ_powInt B_DEN _)), rfl⟩) (z3Eq_refl _))
            have h4 := z3Eq_trans (z3Mul_congr (hfac B_WT t.et) hfacD)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_symm (z3Pow_add Dz _ _))))
            have h3 := z3Eq_trans (z3Mul_congr (hfac B_W2 t.e2) h4)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_symm (z3Pow_add Dz _ _))))
            have h2 := z3Eq_trans (z3Mul_congr (hfac B_W1 t.e1) h3)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_symm (z3Pow_add Dz _ _))))
            have h1 := z3Eq_trans (z3Mul_congr (hfac B_W0 t.e0) h2)
              (z3Eq_trans (hzip _ _ _ _) (z3Mul_congr (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_symm (z3Pow_add Dz _ _))))
            refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) h1) ?_
            refine z3Eq_trans (z3Eq_symm (z3Mul_assoc _ _ _)) (z3Mul_congr ?_ ?_)
            · refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ⟨?_, rfl⟩
              dsimp [m]
              have hm5 := toZ_mul (z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0 * powInt (B_W1 : Int) t.e1 * powInt (B_W2 : Int) t.e2 * powInt (B_WT : Int) t.et) (powInt (B_DEN : Int) (deg - t.tdeg))
              have hm4 := toZ_mul (z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0 * powInt (B_W1 : Int) t.e1 * powInt (B_W2 : Int) t.e2) (powInt (B_WT : Int) t.et)
              have hm3 := toZ_mul (z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0 * powInt (B_W1 : Int) t.e1) (powInt (B_W2 : Int) t.e2)
              have hm2 := toZ_mul (z3Abs7 t.ca t.cb * powInt (B_W0 : Int) t.e0) (powInt (B_W1 : Int) t.e1)
              have hm1 := toZ_mul (z3Abs7 t.ca t.cb) (powInt (B_W0 : Int) t.e0)
              have hreassoc6 (a b c d_ e f : Z) :
                  zEq (zMul (zMul (zMul (zMul (zMul a b) c) d_) e) f)
                      (zMul a (zMul b (zMul c (zMul d_ (zMul e f))))) :=
                zEq_trans (zMul_assoc _ e f)
                  (zEq_trans (zMul_assoc _ d_ _)
                    (zEq_trans (zMul_assoc _ c _) (zMul_assoc a b _)))
              refine zEq_symm (zEq_trans hm5 (zEq_trans (zMul_congr (zEq_trans hm4 (zMul_congr (zEq_trans hm3 (zMul_congr (zEq_trans hm2 (zMul_congr hm1 (zEq_refl _))) (zEq_refl _))) (zEq_refl _))) (zEq_refl _)) (hreassoc6 _ _ _ _ _ _)))
            · rw [← hBD_split]; exact z3Eq_refl _
          have habs := z3AbsLe_congr hL_eq hR_eq hprod
          have hT' : z3NonNeg (z3Sub (z3Mul (z3OfZ K) (evalTerm w0 w1 w2 wt D deg t))
                                     (z3Sub z3Zero (z3Mul (z3OfZ (toZ m)) (z3Pow (z3OfZ D) deg)))) := by
            refine z3NonNeg_congr ?_ habs.1
            have h0Z (x y : Z) : zEq (zAdd y x) (zSub x (zSub (0, 0) y)) := by
              dsimp [zEq, zAdd, zSub]; rw [Nat.zero_add, Nat.zero_add, Nat.add_comm y.1 x.1, Nat.add_comm y.2 x.2]
            exact ⟨h0Z _ _, h0Z _ _⟩
          have hcomb := hstep_comb _ z3Zero _ hT'
          refine z3NonNeg_congr (z3Sub_congr (z3Eq_symm (z3Mul_add _ _ _)) ?_) hcomb
          have hsub0 (u : Z3) : z3Eq (z3Sub z3Zero u) (z3Neg u) :=
            ⟨by dsimp [zEq, z3Sub, z3Zero, z3Neg, zSub, zNeg]; rw [Nat.zero_add, Nat.zero_add],
             by dsimp [zEq, z3Sub, z3Zero, z3Neg, zSub, zNeg]; rw [Nat.zero_add, Nat.zero_add]⟩
          refine z3Eq_trans (z3Add_congr (hsub0 _) (z3Eq_refl _)) ?_
          refine z3Eq_trans (z3Add_congr (z3Eq_symm (z3Mul_neg_l _ _)) (z3Eq_refl _)) ?_
          refine z3Eq_trans (z3Eq_symm (z3Add_mul _ _ _)) (z3Mul_congr ?_ (z3Eq_refl _))
          constructor
          · have hring (a b c : Z) : zEq (zAdd (zNeg a) (zSub b c)) (zSub b (zAdd c a)) := by
              dsimp [zEq, zAdd, zSub, zNeg]
              rw [Nat.add_comm a.2 (b.1 + c.2), Nat.add_assoc b.1 c.2 a.2,
                  Nat.add_comm a.1 (b.2 + c.1), Nat.add_assoc b.2 c.1 a.1]
            exact zEq_trans (hring _ _ _) (zSub_congr (zEq_refl _) (zEq_symm (toZ_add _ _)))
          · exact zEq_refl (0, 0)
    -- Now combine hmain with (lhs - rhs) > 0 and D^deg > 0!
    have hdiff_pos : zLt (0, 0) (zSub (toZ (polyPosOnBox.go deg p).1) (toZ (polyPosOnBox.go deg p).2)) := by
      dsimp [zLt, zSub] at hlt_lr ⊢; rw [Nat.zero_add, Nat.add_comm (toZ (polyPosOnBox.go deg p).1).2]; exact hlt_lr
    have hlow_pos : z3Pos (z3Mul (z3OfZ (zSub (toZ (polyPosOnBox.go deg p).1) (toZ (polyPosOnBox.go deg p).2))) (z3Pow (z3OfZ D) deg)) := by
      refine z3Pos_congr (z3Mul_congr (z3Eq_refl _) (z3Eq_symm (z3Pow_ofZ D deg))) ?_
      refine z3Pos_congr (z3OfZ_mul _ _) ?_
      exact Or.inl ⟨zMul_pos_pos hdiff_pos hDdeg_pos, Nat.le_refl 0⟩
    have hKp : z3Pos (z3Mul (z3OfZ K) (evalPoly w0 w1 w2 wt D deg p)) := by
      have hadd := z3Pos_add_nonNeg hlow_pos (hmain p hdeg)
      refine z3Pos_congr ?_ hadd
      exact ⟨zAdd_sub_cancel_l _ _, zAdd_sub_cancel_l _ _⟩
    exact z3Pos_of_mul_pos_Z hK_pos hKp

/-! ### Exact Local Box `B_loc` Definitions, Coordinate Bounds & `local_box_exact_sound` -/

/-- Exact dyadic local box `B_loc = [0, 1/128] × [80/128, 82/128] × [53/128, 55/128] × [80/128, 82/128]`
    in `S = 1,228,800` units (`S/128 = 9600`). -/
def LOC_LO0 : Int := 0
def LOC_HI0 : Int := 9600
def LOC_LO1 : Int := 768000
def LOC_HI1 : Int := 787200
def LOC_LO2 : Int := 508800
def LOC_HI2 : Int := 528000
def LOC_LO3 : Int := 768000
def LOC_HI3 : Int := 787200

/-- Predicate stating that `d : JointDist` lies in `B_loc` (in exact `128`-scaled coordinates). -/
def inLocalBox (d : JointDist) : Prop :=
  128 * d.p1Num false false ≤ 1 * d.D ∧
  80 * d.D ≤ 128 * d.p1Num false true ∧ 128 * d.p1Num false true ≤ 82 * d.D ∧
  53 * d.D ≤ 128 * d.p1Num true false ∧ 128 * d.p1Num true false ≤ 55 * d.D ∧
  80 * d.D ≤ 128 * d.p1Num true true  ∧ 128 * d.p1Num true true  ≤ 82 * d.D

/-- Concrete `Z3Poly` definitions for `(P0..P3, S0, S1, M0, M1, Den_i, A0_i, A1_i, N_i)`
    at exact `K = 18` scaling in `(W0, W1, W2, WT)`. -/
def polyK  : Z3Poly := pConst 18 0
def polyK2 : Z3Poly := pConst 324 0
def polyK3 : Z3Poly := pConst 5832 0
def polyK4 : Z3Poly := pConst 104976 0

def polyP0 : Z3Poly := pVar0
def polyP1 : Z3Poly := pAdd (pAdd (pConst 27 (-9)) (pScale 3 0 pVarT)) pVar1
def polyP2 : Z3Poly := pAdd (pSub (pConst 18 (-6)) (pScale 2 0 pVarT)) pVar2
def polyP3 : Z3Poly := pSub (pAdd (pConst 27 (-9)) (pScale 3 0 pVarT)) pVar1
def polyS0 : Z3Poly := pSub polyP2 polyP0
def polyS1 : Z3Poly := pSub polyP3 polyP1
def polyM0 : Z3Poly := pAdd polyP0 polyP2
def polyM1 : Z3Poly := pSub (pSub (pConst 36 0) polyP1) polyP3

def polyD0 : Z3Poly := pSub polyK polyS0
def polyD1 : Z3Poly := pSub polyK polyS1
def polyDA2 : Z3Poly := pSub polyK2 (pMul polyS0 polyS1)
def polyY01 : Z3Poly := pAdd (pMul polyK polyP1) (pMul polyS1 polyP0)
def polyZ01 : Z3Poly := pAdd (pMul polyK polyP0) (pMul polyS0 polyP1)
def polyDenA : Z3Poly := pMul (pMul polyK polyD0) (pMul polyD1 polyDA2)
def polyA0A : Z3Poly := pMul polyD1 (pSub (pMul polyY01 polyD0) (pMul polyP0 polyDA2))
def polyA1A : Z3Poly := pMul polyD0 (pSub (pMul polyP1 polyDA2) (pMul polyZ01 polyD1))
def polyNA  : Z3Poly := pSub (pSub (pScale 4 (-2) polyDenA) (pMul polyA0A polyM0)) (pMul polyA1A polyM1)

def polyS0sq : Z3Poly := pMul polyS0 polyS0
def polyDB3  : Z3Poly := pSub polyK3 (pMul polyS0sq polyS1)
def polyB2B  : Z3Poly := pMul polyP0 (pAdd polyK polyS0)
def polyYB   : Z3Poly := pAdd (pMul polyK2 polyP1) (pMul polyS1 polyB2B)
def polyZB   : Z3Poly := pAdd (pMul polyK polyB2B) (pMul polyS0sq polyP1)
def polyDenB : Z3Poly := pMul polyK2 (pMul polyD1 polyDB3)
def polyA0B  : Z3Poly := pMul polyD1 (pSub (pMul polyD0 polyYB) (pMul polyP0 polyDB3))
def polyA1B  : Z3Poly := pMul polyK (pSub (pMul polyP1 polyDB3) (pMul polyZB polyD1))
def polyNB   : Z3Poly := pSub (pSub (pScale 4 (-2) polyDenB) (pMul polyA0B polyM0)) (pMul polyA1B polyM1)

def polyS1sq : Z3Poly := pMul polyS1 polyS1
def polyDC3  : Z3Poly := pSub polyK3 (pMul polyS0 polyS1sq)
def polyYC   : Z3Poly := pAdd (pMul polyK2 polyP1) (pMul polyS1 polyY01)
def polyZC   : Z3Poly := pSub (pMul polyP1 polyD0) (pMul polyP0 polyD1)
def polyDenC : Z3Poly := pMul polyK (pMul polyD0 polyDC3)
def polyA0C  : Z3Poly := pSub (pMul polyYC polyD0) (pMul polyP0 polyDC3)
def polyA1C  : Z3Poly := pMul polyK (pMul polyZC polyD0)
def polyNC   : Z3Poly := pSub (pSub (pScale 4 (-2) polyDenC) (pMul polyA0C polyM0)) (pMul polyA1C polyM1)

def polyDD4  : Z3Poly := pSub polyK4 (pMul polyS0sq polyS1sq)
def polyYD   : Z3Poly := pAdd (pMul polyK3 polyP1) (pMul polyS1 polyYB)
def polyZD   : Z3Poly := pSub (pMul polyP1 (pSub polyK2 polyS0sq)) (pMul polyB2B polyD1)
def polyDenD : Z3Poly := pMul polyK2 polyDD4
def polyA0D  : Z3Poly := pSub (pMul polyD0 polyYD) (pMul polyP0 polyDD4)
def polyA1D  : Z3Poly := pMul polyK2 polyZD
def polyND   : Z3Poly := pSub (pSub (pScale 4 (-2) polyDenD) (pMul polyA0D polyM0)) (pMul polyA1D polyM1)

/-- Automatic 4-quadrant polynomial factorization `P = W0·R0 + (s1·W1)·R1 + (s2·W2)·R2 + WT²·RT`. -/
def factorStep (s1 s2 : Int) (t : Z3Term) (acc : Bool × Z3Poly × Z3Poly × Z3Poly × Z3Poly) :
    Bool × Z3Poly × Z3Poly × Z3Poly × Z3Poly :=
  let (ok, r0, r1, r2, rt) := acc
  match ok with
  | false => (false, [], [], [], [])
  | true => match t.e0 with
    | e0' + 1 => (true, { t with e0 := e0' } :: r0, r1, r2, rt)
    | 0 => match t.e1 with
      | e1' + 1 => (true, r0, { t with e1 := e1', ca := s1 * t.ca, cb := s1 * t.cb } :: r1, r2, rt)
      | 0 => match t.e2 with
        | e2' + 1 => (true, r0, r1, { t with e2 := e2', ca := s2 * t.ca, cb := s2 * t.cb } :: r2, rt)
        | 0 => match t.et with
          | 0 => (false, [], [], [], [])
          | 1 => (false, [], [], [], [])
          | et' + 2 => (true, r0, r1, r2, { t with et := et' } :: rt)

def factorPoly (s1 s2 : Int) : Z3Poly → Bool × Z3Poly × Z3Poly × Z3Poly × Z3Poly
  | [] => (true, [], [], [], [])
  | t :: ts => factorStep s1 s2 t (factorPoly s1 s2 ts)

private theorem nat_sub_sub (a b c : Nat) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ c ih => rw [Nat.sub_succ, ih, Nat.add_succ, Nat.sub_succ]

private theorem factorStep_sound (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat)
    (s1 s2 : Int) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1)
    (t : Z3Term) (r0 r1 r2 rt : Z3Poly)
    (hok : (factorStep s1 s2 t (true, r0, r1, r2, rt)).1 = true) :
    let f := factorStep s1 s2 t (true, r0, r1, r2, rt)
    z3Eq (z3Add (evalTerm w0 w1 w2 wt D deg t)
                (z3Add (z3Mul w0 (evalPoly w0 w1 w2 wt D (deg - 1) r0))
                  (z3Add (z3Mul (z3Mul (z3OfZ (toZ s1)) w1) (evalPoly w0 w1 w2 wt D (deg - 1) r1))
                    (z3Add (z3Mul (z3Mul (z3OfZ (toZ s2)) w2) (evalPoly w0 w1 w2 wt D (deg - 1) r2))
                           (z3Mul (z3Mul wt wt) (evalPoly w0 w1 w2 wt D (deg - 2) rt))))))
         (z3Add (z3Mul w0 (evalPoly w0 w1 w2 wt D (deg - 1) f.2.1))
           (z3Add (z3Mul (z3Mul (z3OfZ (toZ s1)) w1) (evalPoly w0 w1 w2 wt D (deg - 1) f.2.2.1))
             (z3Add (z3Mul (z3Mul (z3OfZ (toZ s2)) w2) (evalPoly w0 w1 w2 wt D (deg - 1) f.2.2.2.1))
                    (z3Mul (z3Mul wt wt) (evalPoly w0 w1 w2 wt D (deg - 2) f.2.2.2.2))))) := by
  have hs1_sq : z3Eq (z3Mul (z3OfZ (toZ s1)) (z3OfZ (toZ s1))) z3One := by
    refine z3Eq_trans (z3Eq_symm (z3OfZ_mul (toZ s1) (toZ s1))) ⟨?_, rfl⟩
    exact zEq_trans (zEq_symm (toZ_mul s1 s1)) (by rw [hs1]; exact zEq_refl _)
  have hs2_sq : z3Eq (z3Mul (z3OfZ (toZ s2)) (z3OfZ (toZ s2))) z3One := by
    refine z3Eq_trans (z3Eq_symm (z3OfZ_mul (toZ s2) (toZ s2))) ⟨?_, rfl⟩
    exact zEq_trans (zEq_symm (toZ_mul s2 s2)) (by rw [hs2]; exact zEq_refl _)
  have hscale_c (s a b : Int) : z3Eq (z3OfInt (s * a) (s * b)) (z3Mul (z3OfZ (toZ s)) (z3OfInt a b)) :=
    ⟨zEq_trans (toZ_mul s a) (zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _))),
     zEq_trans (toZ_mul s b) (zEq_symm (zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)))⟩
  cases t with
  | mk e0 e1 e2 et ca cb =>
    cases e0 with
    | succ e0' =>
      dsimp [factorStep, evalPoly]
      have hteq : z3Eq (evalTerm w0 w1 w2 wt D deg ⟨e0' + 1, e1, e2, et, ca, cb⟩)
                       (z3Mul w0 (evalTerm w0 w1 w2 wt D (deg - 1) ⟨e0', e1, e2, et, ca, cb⟩)) := by
        dsimp [evalTerm, Z3Term.tdeg]
        have htd : deg - (e0' + 1 + e1 + e2 + et) = deg - 1 - (e0' + e1 + e2 + et) := by
          rw [Nat.add_comm e0' 1, Nat.add_assoc 1 e0' e1, Nat.add_assoc 1 (e0' + e1) e2,
              Nat.add_assoc 1 (e0' + e1 + e2) et, ← nat_sub_sub]
        rw [htd]
        exact z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Mul_assoc w0 _ _)) (z3Mul_swap_mid _ w0 _)
      refine z3Eq_trans (z3Add_congr hteq (z3Eq_refl _)) ?_
      exact z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Add_congr (z3Eq_symm (z3Mul_add w0 _ _)) (z3Eq_refl _))
    | zero =>
      cases e1 with
      | succ e1' =>
        dsimp [factorStep, evalPoly]
        have hteq : z3Eq (evalTerm w0 w1 w2 wt D deg ⟨0, e1' + 1, e2, et, ca, cb⟩)
                         (z3Mul (z3Mul (z3OfZ (toZ s1)) w1)
                           (evalTerm w0 w1 w2 wt D (deg - 1) ⟨0, e1', e2, et, s1 * ca, s1 * cb⟩)) := by
          dsimp [evalTerm, Z3Term.tdeg]
          have htd : deg - (0 + (e1' + 1) + e2 + et) = deg - 1 - (0 + e1' + e2 + et) := by
            rw [Nat.zero_add, Nat.zero_add, Nat.add_comm e1' 1, Nat.add_assoc 1 e1' e2,
                Nat.add_assoc 1 (e1' + e2) et, ← nat_sub_sub]
          rw [htd]
          refine z3Eq_symm (z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Mul_congr (hscale_c s1 ca cb) (z3Eq_refl _))) ?_)
          refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Mul_assoc (z3OfZ (toZ s1)) _ _)) ?_
          refine z3Eq_trans (z3Mul_swap_mid _ (z3OfZ (toZ s1)) _) ?_
          refine z3Eq_trans (z3Eq_symm (z3Mul_assoc (z3OfZ (toZ s1)) _ _)) ?_
          refine z3Eq_trans (z3Mul_congr (z3Eq_trans (z3Eq_symm (z3Mul_assoc _ _ _)) (z3Eq_trans (z3Mul_congr hs1_sq (z3Eq_refl w1)) (z3Mul_one_l w1))) (z3Eq_refl _)) ?_
          exact z3Eq_trans (z3Mul_swap_mid w1 (z3OfInt ca cb) _)
            (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_swap_mid w1 z3One _) (z3Mul_congr (z3Eq_refl _) (z3Eq_symm (z3Mul_assoc w1 _ _)))))
        refine z3Eq_trans (z3Add_congr hteq (z3Eq_refl _)) ?_
        refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
        exact z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Add_congr (z3Eq_symm (z3Mul_add _ _ _)) (z3Eq_refl _))
      | zero =>
        cases e2 with
        | succ e2' =>
          dsimp [factorStep, evalPoly]
          have hteq : z3Eq (evalTerm w0 w1 w2 wt D deg ⟨0, 0, e2' + 1, et, ca, cb⟩)
                           (z3Mul (z3Mul (z3OfZ (toZ s2)) w2)
                             (evalTerm w0 w1 w2 wt D (deg - 1) ⟨0, 0, e2', et, s2 * ca, s2 * cb⟩)) := by
            dsimp [evalTerm, Z3Term.tdeg]
            have htd : deg - (0 + 0 + (e2' + 1) + et) = deg - 1 - (0 + 0 + e2' + et) := by
              rw [Nat.zero_add, Nat.zero_add, Nat.add_comm e2' 1,
                  Nat.add_assoc 1 e2' et, ← nat_sub_sub]
            rw [htd]
            refine z3Eq_symm (z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Mul_congr (hscale_c s2 ca cb) (z3Eq_refl _))) ?_)
            refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Mul_assoc (z3OfZ (toZ s2)) _ _)) ?_
            refine z3Eq_trans (z3Mul_swap_mid _ (z3OfZ (toZ s2)) _) ?_
            refine z3Eq_trans (z3Eq_symm (z3Mul_assoc (z3OfZ (toZ s2)) _ _)) ?_
            refine z3Eq_trans (z3Mul_congr (z3Eq_trans (z3Eq_symm (z3Mul_assoc _ _ _)) (z3Eq_trans (z3Mul_congr hs2_sq (z3Eq_refl w2)) (z3Mul_one_l w2))) (z3Eq_refl _)) ?_
            exact z3Eq_trans (z3Mul_swap_mid w2 (z3OfInt ca cb) _)
              (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_swap_mid w2 z3One _)
                (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_swap_mid w2 z3One _)
                  (z3Mul_congr (z3Eq_refl _) (z3Eq_symm (z3Mul_assoc w2 _ _)))))))
          refine z3Eq_trans (z3Add_congr hteq (z3Eq_refl _)) ?_
          refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
          refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
          exact z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Add_congr (z3Eq_symm (z3Mul_add _ _ _)) (z3Eq_refl _))
        | zero =>
          cases et with
          | zero => dsimp [factorStep] at hok; exact Bool.noConfusion hok
          | succ et1 =>
            cases et1 with
            | zero => dsimp [factorStep] at hok; exact Bool.noConfusion hok
            | succ et' =>
              dsimp [factorStep, evalPoly]
              have hteq : z3Eq (evalTerm w0 w1 w2 wt D deg ⟨0, 0, 0, et' + 2, ca, cb⟩)
                               (z3Mul (z3Mul wt wt) (evalTerm w0 w1 w2 wt D (deg - 2) ⟨0, 0, 0, et', ca, cb⟩)) := by
                dsimp [evalTerm, Z3Term.tdeg]
                have htd : deg - (0 + 0 + 0 + (et' + 2)) = deg - 2 - (0 + 0 + 0 + et') := by
                  rw [Nat.zero_add, Nat.zero_add, Nat.add_comm et' 2, ← nat_sub_sub]
                rw [htd]
                refine z3Eq_symm (z3Eq_trans (z3Mul_swap_mid (z3Mul wt wt) (z3OfInt ca cb) _) (z3Mul_congr (z3Eq_refl _) ?_))
                refine z3Eq_trans (z3Mul_swap_mid (z3Mul wt wt) z3One _) (z3Mul_congr (z3Eq_refl _) ?_)
                refine z3Eq_trans (z3Mul_swap_mid (z3Mul wt wt) z3One _) (z3Mul_congr (z3Eq_refl _) ?_)
                refine z3Eq_trans (z3Mul_swap_mid (z3Mul wt wt) z3One _) (z3Mul_congr (z3Eq_refl _) ?_)
                refine z3Eq_trans (z3Eq_symm (z3Mul_assoc (z3Mul wt wt) (z3Pow wt et') _)) (z3Mul_congr ?_ (z3Eq_refl _))
                exact z3Mul_assoc wt wt (z3Pow wt et')
              refine z3Eq_trans (z3Add_congr hteq (z3Eq_refl _)) ?_
              refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
              refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
              refine z3Eq_trans (z3Eq_symm (z3Add_assoc _ _ _)) (z3Eq_trans (z3Add_congr (z3Add_comm _ _) (z3Eq_refl _)) (z3Eq_trans (z3Add_assoc _ _ _) (z3Add_congr (z3Eq_refl _) ?_)))
              exact z3Eq_symm (z3Mul_add _ _ _)

private theorem factorPoly_sound (w0 w1 w2 wt : Z3) (D : Z) (deg : Nat)
    (s1 s2 : Int) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) :
    ∀ p : Z3Poly,
      let f := factorPoly s1 s2 p
      f.1 = true →
      z3Eq (evalPoly w0 w1 w2 wt D deg p)
           (z3Add (z3Mul w0 (evalPoly w0 w1 w2 wt D (deg - 1) f.2.1))
             (z3Add (z3Mul (z3Mul (z3OfZ (toZ s1)) w1) (evalPoly w0 w1 w2 wt D (deg - 1) f.2.2.1))
               (z3Add (z3Mul (z3Mul (z3OfZ (toZ s2)) w2) (evalPoly w0 w1 w2 wt D (deg - 1) f.2.2.2.1))
                      (z3Mul (z3Mul wt wt) (evalPoly w0 w1 w2 wt D (deg - 2) f.2.2.2.2)))))
  | [] => fun _ => by
    dsimp [factorPoly, evalPoly]
    exact z3Eq_symm (z3Add_congr (z3Mul_zero_r _) (z3Add_congr (z3Mul_zero_r _) (z3Add_congr (z3Mul_zero_r _) (z3Mul_zero_r _))))
  | t :: ts => fun hok => by
    dsimp [factorPoly] at hok ⊢
    cases hts : factorPoly s1 s2 ts with
    | mk ok rest =>
      cases rest with
      | mk r0 rest1 =>
        cases rest1 with
        | mk r1 rest2 =>
          cases rest2 with
          | mk r2 rt =>
            rw [hts] at hok
            cases ok with
            | false => dsimp [factorStep] at hok; exact Bool.noConfusion hok
            | true =>
              have ih := factorPoly_sound w0 w1 w2 wt D deg s1 s2 hs1 hs2 ts (by rw [hts])
              rw [hts] at ih
              exact z3Eq_trans (z3Add_congr (z3Eq_refl _) ih) (factorStep_sound w0 w1 w2 wt D deg s1 s2 hs1 hs2 t r0 r1 r2 rt hok)

/-- Per-group `rfl` certificates for all 30 polynomial positivity checks & 4 quadrant factorizations on `B_loc`. -/
def checkQuadPoly (p : Z3Poly) (deg : Nat) (s1 s2 : Int) : Bool :=
  let f := factorPoly s1 s2 p
  f.1 && polyPosOnBox (deg - 1) f.2.1 && polyPosOnBox (deg - 1) f.2.2.1 &&
  polyPosOnBox (deg - 1) f.2.2.2.1 && polyPosOnBox (deg - 2) f.2.2.2.2

private theorem local_dens_ok :
    (polyPosOnBox 1 polyD0 && polyPosOnBox 1 polyD1 &&
     polyPosOnBox 2 polyDA2 && polyPosOnBox 3 polyDB3 &&
     polyPosOnBox 3 polyDC3 && polyPosOnBox 4 polyDD4) = true := rfl

private theorem local_a01_A_ok : (polyPosOnBox 4 polyA0A && polyPosOnBox 4 polyA1A) = true := rfl
private theorem local_a01_B_ok : (polyPosOnBox 5 polyA0B && polyPosOnBox 5 polyA1B) = true := rfl
private theorem local_a01_C_ok : (polyPosOnBox 4 polyA0C && polyPosOnBox 4 polyA1C) = true := rfl
private theorem local_a01_D_ok : (polyPosOnBox 5 polyA0D && polyPosOnBox 5 polyA1D) = true := rfl
private theorem local_quadA_ok : checkQuadPoly polyNA 5 1 (-1) = true := rfl
private theorem local_quadB_ok : checkQuadPoly polyNB 6 1 1 = true := rfl
private theorem local_quadC_ok : checkQuadPoly polyNC 5 (-1) (-1) = true := rfl
private theorem local_quadD_ok : checkQuadPoly polyND 6 (-1) 1 = true := rfl

/-! ### Section 3b: Coordinate Bounds, Polynomial Evaluation Identities & `local_box_exact_sound` -/

/-- Exact `ℤ[√3]` local coordinates `(W0, W1, W2, WT)` at scale `K = 18` around the equalizer `p*`. -/
def locW0 (d : JointDist) : Z3 := z3OfZ (zMul (18, 0) (jdP0 d))
def locW1 (d : JointDist) : Z3 := z3OfZ (zMul (9, 0) (zSub (jdP1 d) (jdP3 d)))
def locWT (d : JointDist) : Z3 :=
  (zSub (zMul (3, 0) (zAdd (jdP1 d) (jdP3 d))) (zMul (9, 0) (jdD d)), zMul (3, 0) (jdD d))
def locW2 (d : JointDist) : Z3 :=
  (zSub (zAdd (zMul (18, 0) (jdP2 d)) (zMul (6, 0) (zAdd (jdP1 d) (jdP3 d)))) (zMul (36, 0) (jdD d)),
   zMul (12, 0) (jdD d))

/-- Helper: cancel positive `Z` factor from `z3NonNeg`. -/
private theorem z3NonNeg_of_mul_pos_Z {k : Z} (hk : zLt (0, 0) k) {x : Z3}
    (hx : z3NonNeg (z3Mul (z3OfZ k) x)) : z3NonNeg x := by
  cases z3Pos_or_neg_nonNeg (z3Neg x) with
  | inr hnn => exact z3NonNeg_congr ⟨zNeg_neg x.1, zNeg_neg x.2⟩ hnn
  | inl hnegp =>
    have hp := z3Pos_congr (z3Mul_neg_r (z3OfZ k) x) (z3Pos_mul_pos_Z hk hnegp)
    exact False.elim (z3Pos_not_nonNeg_neg hp (z3NonNeg_congr ⟨zEq_symm (zNeg_neg _), zEq_symm (zNeg_neg _)⟩ hx))

/-- Helper: `z3NonNeg (a, b)` when `a ≥ -c·D`, `b = e·D`, `D > 0`, and `c² ≤ 3·e²` (all `Nat`). -/
private theorem z3NonNeg_of_lower_sqrt3 {D : Nat} (a : Z) (c e : Nat)
    (hge : zLe (zNeg (zOfNat (c * D))) a) (hce : c * c ≤ 3 * (e * e)) :
    z3NonNeg (a, zOfNat (e * D)) := by
  have he_nn : zLe (0, 0) (zOfNat (e * D)) := by dsimp [zLe, zOfNat]; exact Nat.zero_le _
  cases zLe_or_zLt (0, 0) a with
  | inl ha => exact Or.inl ⟨ha, he_nn⟩
  | inr ha_neg =>
    refine Or.inr (Or.inr ⟨he_nn, ?_⟩)
    have hna_nn : zLe (0, 0) (zNeg a) := zLe_neg (zLe_of_zLt ha_neg)
    have hna_le : zLe (zNeg a) (zOfNat (c * D)) :=
      zLe_congr (zEq_refl _) (zNeg_neg _) (zLe_neg hge)
    have hsq_a : zLe (zMul a a) (zMul (zOfNat (c * D)) (zOfNat (c * D))) :=
      zLe_congr (zEq_sq_neg a) (zEq_refl _)
        (zLe_trans (zMul_le_mul_nonneg hna_nn hna_le)
          (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _) hna_le)))
    refine zLe_trans hsq_a ?_
    have h1 : zEq (zMul (zOfNat (c * D)) (zOfNat (c * D))) (zOfNat ((c * c) * (D * D))) := by
      refine zEq_trans (zMul_ofNat _ _) ?_
      rw [assoc2 c D (c * D), ← assoc2 D c D, Nat.mul_comm D c, assoc2 c D D, ← assoc2 c c (D * D)]
      exact zEq_refl _
    have h2 : zEq (zMul (3, 0) (zMul (zOfNat (e * D)) (zOfNat (e * D)))) (zOfNat ((3 * (e * e)) * (D * D))) := by
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat _ _)) (zEq_trans (zMul_ofNat 3 _) ?_)
      rw [assoc2 e D (e * D), ← assoc2 D e D, Nat.mul_comm D e, assoc2 e D D, ← assoc2 e e (D * D), ← assoc2 3 (e * e) (D * D)]
      exact zEq_refl _
    exact zLe_congr (zEq_symm h1) (zEq_symm h2) (by dsimp [zLe, zOfNat]; exact Nat.mul_le_mul_right (D * D) hce)

/-- Helper: `z3NonNeg (a, -e·D)` when `a ≥ c·D` and `3·e² ≤ c²` (all `Nat`). -/
private theorem z3NonNeg_of_upper_sqrt3 {D : Nat} (a : Z) (c e : Nat)
    (hge : zLe (zOfNat (c * D)) a) (hce : 3 * (e * e) ≤ c * c) :
    z3NonNeg (a, zNeg (zOfNat (e * D))) := by
  have hc_nn : zLe (0, 0) (zOfNat (c * D)) := by dsimp [zLe, zOfNat]; exact Nat.zero_le _
  have ha_nn : zLe (0, 0) a := zLe_trans hc_nn hge
  refine Or.inr (Or.inl ⟨ha_nn, ?_⟩)
  have hsq_a : zLe (zMul (zOfNat (c * D)) (zOfNat (c * D))) (zMul a a) :=
    zLe_trans (zMul_le_mul_nonneg hc_nn hge) (zLe_congr (zMul_comm _ _) (zMul_comm _ _) (zMul_le_mul_nonneg ha_nn hge))
  refine zLe_trans ?_ hsq_a
  have h1 : zEq (zMul (zOfNat (c * D)) (zOfNat (c * D))) (zOfNat ((c * c) * (D * D))) := by
    refine zEq_trans (zMul_ofNat _ _) ?_
    rw [assoc2 c D (c * D), ← assoc2 D c D, Nat.mul_comm D c, assoc2 c D D, ← assoc2 c c (D * D)]
    exact zEq_refl _
  have h2 : zEq (zMul (3, 0) (zMul (zNeg (zOfNat (e * D))) (zNeg (zOfNat (e * D))))) (zOfNat ((3 * (e * e)) * (D * D))) := by
    refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_sq_neg _) (zMul_ofNat _ _))) (zEq_trans (zMul_ofNat 3 _) ?_)
    rw [assoc2 e D (e * D), ← assoc2 D e D, Nat.mul_comm D e, assoc2 e D D, ← assoc2 e e (D * D), ← assoc2 3 (e * e) (D * D)]
    exact zEq_refl _
  exact zLe_congr (zEq_symm h2) (zEq_symm h1) (by dsimp [zLe, zOfNat]; exact Nat.mul_le_mul_right (D * D) hce)

/-- All 4 local box coordinate bounds + `W0 ≥ 0` follow from `inLocalBox d` by pure `Nat` arithmetic! -/
private theorem inLocalBox_coord_bounds (d : JointDist) (hloc : inLocalBox d) :
    z3NonNeg (locW0 d) ∧
    z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW0 d)) (z3OfZ (zMul (zOfNat B_W0) (jdD d))) ∧
    z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW1 d)) (z3OfZ (zMul (zOfNat B_W1) (jdD d))) ∧
    z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW2 d)) (z3OfZ (zMul (zOfNat B_W2) (jdD d))) ∧
    z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locWT d)) (z3OfZ (zMul (zOfNat B_WT) (jdD d))) := by
  obtain ⟨hp0u, hp1l, hp1u, hp2l, hp2u, hp3l, hp3u⟩ := hloc
  have h128_pos : zLt (0, 0) (128, 0) := zLt_ofNat_pos (by decide : 0 < 128)
  have hz_nn (u : Z) (h : zLe (0, 0) u) : z3NonNeg (z3OfZ u) := Or.inl ⟨h, Nat.le_refl 0⟩
  have hmul128_z3 (x : Z3) : z3Eq (z3Mul (z3OfZ (128, 0)) x) (zMul (128, 0) x.1, zMul (128, 0) x.2) :=
    ⟨zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
     zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
  have hmul1000_z3 (x : Z3) : z3Eq (z3Mul (z3OfZ (zOfNat B_DEN)) x) (zMul (1000, 0) x.1, zMul (1000, 0) x.2) :=
    ⟨zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_l _)) (zMul_zero_r _))) (zAdd_zero_r _),
     zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero_l _)) (zAdd_zero_r _)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- W0 ≥ 0
    exact hz_nn _ (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (by dsimp [zLe, jdP0, zOfNat]; exact Nat.zero_le _))
  · -- |1000·W0| ≤ 141·D
    have h0_nn : zLe (0, 0) (zMul (zOfNat B_DEN) (zMul (18, 0) (jdP0 d))) :=
      zMul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _)
        (zMul_nonneg (by dsimp [zLe]; exact Nat.zero_le _) (by dsimp [zLe, jdP0, zOfNat]; exact Nat.zero_le _))
    have h0_le : zLe (zMul (zOfNat B_DEN) (zMul (18, 0) (jdP0 d))) (zMul (zOfNat B_W0) (jdD d)) := by
      have h1 : 128 * (1000 * (18 * d.p1Num false false)) ≤ 128 * (141 * d.D) := by
        have ha : 128 * (1000 * (18 * d.p1Num false false)) = 18000 * (128 * d.p1Num false false) := by
          rw [← assoc2 1000 18, Nat.mul_comm 128, assoc2 (1000 * 18) (d.p1Num false false) 128, Nat.mul_comm (d.p1Num false false) 128]
        have hb : 128 * (141 * d.D) = 18048 * d.D := by rw [← assoc2 128 141]
        rw [ha, hb]
        exact Nat.le_trans (Nat.mul_le_mul_left 18000 (by rw [Nat.one_mul] at hp0u; exact hp0u))
          (Nat.mul_le_mul_right d.D (by decide : 18000 ≤ 18048))
      have h2 : 1000 * (18 * d.p1Num false false) ≤ 141 * d.D :=
        le_of_mul_le_mul_l (by decide : 0 < 128) h1
      exact zLe_congr (zEq_symm (zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat 18 _)) (zMul_ofNat B_DEN _)))
        (zEq_symm (zMul_ofNat B_W0 d.D)) (by dsimp [zLe, zOfNat]; exact h2)
    refine z3AbsLe_congr (z3OfZ_mul _ _) (z3Eq_refl _) ⟨?_, ?_⟩
    · exact z3NonNeg_congr (z3OfZ_add _ _) (hz_nn _ (zLe_add (zMul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _) (by dsimp [zLe, jdD, zOfNat]; exact Nat.zero_le _)) h0_nn))
    · exact z3NonNeg_congr (z3OfZ_sub _ _) (hz_nn _ (zSub_nonneg_of_le h0_le))
  · -- |1000·W1| ≤ 141·D
    have hdiff : zAbsLe (zSub (jdP1 d) (jdP3 d)) (zOfNat (2 * d.D)) := by
      -- Wait: 128*|p1 - p3| ≤ 2*D! Check directly for 128 * (1000 * 9 * (p1 - p3))!
      -- Instead prove directly on Z!
      dsimp [zAbsLe, zLe, zNeg, zSub, jdP1, jdP3, zOfNat]
      have hp1_le : d.p1Num false true ≤ 2 * d.D + d.p1Num true true := by
        apply le_of_mul_le_mul_l (by decide : 0 < 128)
        rw [Nat.mul_add, ← assoc2 128 2]
        exact Nat.le_trans hp1u (Nat.le_trans (Nat.mul_le_mul_right d.D (by decide : 82 ≤ 256 + 80))
          (by rw [dist2 256 80 d.D]; exact Nat.add_le_add_left hp3l _))
      have hp3_le : d.p1Num true true ≤ 2 * d.D + d.p1Num false true := by
        apply le_of_mul_le_mul_l (by decide : 0 < 128)
        rw [Nat.mul_add, ← assoc2 128 2]
        exact Nat.le_trans hp3u (Nat.le_trans (Nat.mul_le_mul_right d.D (by decide : 82 ≤ 256 + 80))
          (by rw [dist2 256 80 d.D]; exact Nat.add_le_add_left hp1l _))
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm (d.p1Num false true) (2 * d.D)]
      exact ⟨hp3_le, hp1_le⟩
    -- Actually prove |1000*9*(p1-p3)| ≤ 141*D directly from 128*p1, 128*p3 ∈ [80D, 82D]:
    have h1_abs : zAbsLe (zMul (zOfNat B_DEN) (zMul (9, 0) (zSub (jdP1 d) (jdP3 d)))) (zMul (zOfNat B_W1) (jdD d)) := by
      have _ := hdiff
      have hpos : 9000 * d.p1Num false true ≤ 141 * d.D + 9000 * d.p1Num true true := by
        apply le_of_mul_le_mul_l (by decide : 0 < 128)
        rw [Nat.mul_add, ← assoc2 128 141, Nat.mul_comm 128 (9000 * d.p1Num false true),
            assoc2 9000 (d.p1Num false true) 128, Nat.mul_comm (d.p1Num false true) 128,
            Nat.mul_comm 128 (9000 * d.p1Num true true), assoc2 9000 (d.p1Num true true) 128,
            Nat.mul_comm (d.p1Num true true) 128]
        exact Nat.le_trans (Nat.mul_le_mul_left 9000 hp1u)
          (Nat.le_trans (by rw [← assoc2 9000 82]; exact Nat.mul_le_mul_right d.D (by decide : 9000 * 82 ≤ 128 * 141 + 9000 * 80))
            (by rw [dist2 (128 * 141) (9000 * 80) d.D, assoc2 9000 80 d.D]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 9000 hp3l) _))
      have hneg : 9000 * d.p1Num true true ≤ 141 * d.D + 9000 * d.p1Num false true := by
        apply le_of_mul_le_mul_l (by decide : 0 < 128)
        rw [Nat.mul_add, ← assoc2 128 141, Nat.mul_comm 128 (9000 * d.p1Num true true),
            assoc2 9000 (d.p1Num true true) 128, Nat.mul_comm (d.p1Num true true) 128,
            Nat.mul_comm 128 (9000 * d.p1Num false true), assoc2 9000 (d.p1Num false true) 128,
            Nat.mul_comm (d.p1Num false true) 128]
        exact Nat.le_trans (Nat.mul_le_mul_left 9000 hp3u)
          (Nat.le_trans (by rw [← assoc2 9000 82]; exact Nat.mul_le_mul_right d.D (by decide : 9000 * 82 ≤ 128 * 141 + 9000 * 80))
            (by rw [dist2 (128 * 141) (9000 * 80) d.D, assoc2 9000 80 d.D]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 9000 hp1l) _))
      have hL : zEq (zMul (zOfNat B_DEN) (zMul (9, 0) (zSub (jdP1 d) (jdP3 d))))
                    (zSub (zOfNat (9000 * d.p1Num false true)) (zOfNat (9000 * d.p1Num true true))) := by
        refine zEq_trans (zEq_symm (zMul_assoc (zOfNat B_DEN) (9, 0) _)) ?_
        refine zEq_trans (zMul_congr (rfl : zEq (zMul (zOfNat B_DEN) (9, 0)) (9000, 0)) (zEq_refl _)) ?_
        exact zEq_trans (zMul_sub (9000, 0) _ _) (zSub_congr (zMul_ofNat 9000 _) (zMul_ofNat 9000 _))
      refine zAbsLe_congr (zEq_symm hL) (zEq_symm (zMul_ofNat B_W1 d.D)) ?_
      dsimp [zAbsLe, zLe, zNeg, zSub, zOfNat, B_W1]
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm (9000 * d.p1Num false true) (141 * d.D)]
      exact ⟨hneg, hpos⟩
    refine z3AbsLe_congr (z3OfZ_mul _ _) (z3Eq_refl _) ⟨?_, ?_⟩
    · exact z3NonNeg_congr (z3OfZ_add _ _) (hz_nn _ (zLe_congr (zEq_refl _) (zAdd_comm _ _) (zSub_nonneg_of_le h1_abs.1)))
    · exact z3NonNeg_congr (z3OfZ_sub _ _) (hz_nn _ (zSub_nonneg_of_le h1_abs.2))
  · -- |1000·W2| ≤ 265·D  (multiply by 128 > 0 and use exact √3 checks!)
    have h128_w2 : z3Eq (z3Mul (z3OfZ (128, 0)) (z3Mul (z3OfZ (zOfNat B_DEN)) (locW2 d)))
                        (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                              (zOfNat (128 * (36000 * d.D))),
                         zOfNat (1536000 * d.D)) := by
      have hm1000 := hmul1000_z3 (locW2 d)
      refine z3Eq_trans (hmul128_z3 _)
        (z3Eq_trans (⟨zMul_congr (zEq_refl (128, 0)) hm1000.1, zMul_congr (zEq_refl (128, 0)) hm1000.2⟩ :
          z3Eq _ (zMul (128, 0) (zMul (1000, 0) (locW2 d).1), zMul (128, 0) (zMul (1000, 0) (locW2 d).2))) ?_)
      constructor
      · refine zEq_trans (zEq_symm (zMul_assoc (128, 0) (1000, 0) _)) ?_
        refine zEq_trans (zMul_sub (zMul (128, 0) (1000, 0)) _ _) ?_
        have hpos_eq : zEq (zMul (zMul (128, 0) (1000, 0)) (zAdd (zMul (18, 0) (jdP2 d)) (zMul (6, 0) (zAdd (jdP1 d) (jdP3 d)))))
                           (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true))) := by
          have hinner : zEq (zAdd (zMul (18, 0) (jdP2 d)) (zMul (6, 0) (zAdd (jdP1 d) (jdP3 d))))
                            (zOfNat (18 * d.p1Num true false + 6 * (d.p1Num false true + d.p1Num true true))) :=
            zAdd_congr (zMul_ofNat 18 _) (zMul_ofNat 6 _)
          refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) hinner) (zEq_trans (zMul_ofNat 128000 _) ?_)
          have hnat : 128000 * (18 * d.p1Num true false + 6 * (d.p1Num false true + d.p1Num true true)) =
                      18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true) := by
            rw [Nat.mul_add 6, Nat.mul_add 128000, Nat.mul_add 128000,
                ← assoc2 128000 18, ← assoc2 128000 6, ← assoc2 128000 6,
                ← assoc2 18000 128, ← assoc2 6000 128, ← assoc2 6000 128, ← Nat.add_assoc]
          rw [hnat]; exact zEq_refl _
        have hneg_eq : zEq (zMul (zMul (128, 0) (1000, 0)) (zMul (36, 0) (jdD d))) (zOfNat (128 * (36000 * d.D))) := by
          refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) (zMul_ofNat 36 d.D)) (zEq_trans (zMul_ofNat 128000 _) ?_)
          rw [← assoc2 128000 36, ← assoc2 128 36000]; exact zEq_refl _
        exact zSub_congr hpos_eq hneg_eq
      · refine zEq_trans (zEq_symm (zMul_assoc (128, 0) (1000, 0) _)) ?_
        refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) (zMul_ofNat 12 d.D)) (zEq_trans (zMul_ofNat 128000 _) ?_)
        rw [← assoc2 128000 12]; exact zEq_refl _
    have h128_B2 : z3Eq (z3Mul (z3OfZ (128, 0)) (z3OfZ (zMul (zOfNat B_W2) (jdD d)))) (z3OfZ (zOfNat (128 * (265 * d.D)))) :=
      z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ⟨zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat 265 d.D)) (zMul_ofNat 128 _), rfl⟩
    constructor
    · apply z3NonNeg_of_mul_pos_Z h128_pos
      refine z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Mul_add _ _ _) (z3Add_congr h128_B2 h128_w2))) ?_
      have hpart1 : zEq (zAdd (zOfNat (128 * (265 * d.D)))
                              (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                                    (zOfNat (128 * (36000 * d.D)))))
                        (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                              (zOfNat (4574080 * d.D))) := by
        dsimp [zEq, zAdd, zSub, zOfNat]
        have h1 : 128 * (265 * d.D) + 4574080 * d.D = 128 * (36000 * d.D) := by
          rw [← assoc2 128 265, ← dist2, ← assoc2 128 36000]
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_comm (128 * (265 * d.D)), Nat.add_assoc, h1]
      have hge : zLe (zNeg (zOfNat (2660080 * d.D)))
                     (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                           (zOfNat (4574080 * d.D))) := by
        dsimp [zLe, zNeg, zSub, zOfNat]
        rw [Nat.zero_add, Nat.zero_add]
        have hl : 4574080 * d.D ≤ (18000 * 53 + 6000 * 80 + 6000 * 80) * d.D + 2660080 * d.D := by
          rw [← dist2 _ 2660080]; exact Nat.mul_le_mul_right d.D (by decide)
        refine Nat.le_trans hl (Nat.add_le_add_right ?_ _)
        rw [dist2 (18000 * 53 + 6000 * 80) (6000 * 80) d.D, dist2 (18000 * 53) (6000 * 80) d.D,
            assoc2 18000 53 d.D, assoc2 6000 80 d.D]
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18000 hp2l) (Nat.mul_le_mul_left 6000 hp1l))
          (Nat.mul_le_mul_left 6000 hp3l)
      exact z3NonNeg_congr (⟨zEq_symm hpart1, zEq_symm (zAdd_zero_l _)⟩ :
          z3Eq (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                     (zOfNat (4574080 * d.D)), zOfNat (1536000 * d.D)) _)
        (z3NonNeg_of_lower_sqrt3 _ 2660080 1536000 hge (by decide))
    · apply z3NonNeg_of_mul_pos_Z h128_pos
      refine z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr h128_B2 h128_w2))) ?_
      have hpart1 : zEq (zSub (zOfNat (128 * (265 * d.D)))
                              (zSub (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))
                                    (zOfNat (128 * (36000 * d.D)))))
                        (zSub (zOfNat (4641920 * d.D))
                              (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))) := by
        dsimp [zEq, zSub, zOfNat]
        have h1 : 128 * (265 * d.D) + 128 * (36000 * d.D) = 4641920 * d.D := by
          rw [← assoc2 128 265, ← assoc2 128 36000, ← dist2]
        rw [Nat.zero_add, Nat.zero_add, h1]
      have hpart2 : zEq (zSub (0, 0) (zOfNat (1536000 * d.D))) (zNeg (zOfNat (1536000 * d.D))) := by
        dsimp [zEq, zSub, zNeg, zOfNat]; rw [Nat.zero_add, Nat.zero_add]
      have hge : zLe (zOfNat (2667920 * d.D))
                     (zSub (zOfNat (4641920 * d.D))
                           (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true)))) := by
        dsimp [zLe, zSub, zOfNat]
        rw [Nat.zero_add]
        have hu : 18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true) ≤
                  (18000 * 55 + 6000 * 82 + 6000 * 82) * d.D := by
          rw [dist2 (18000 * 55 + 6000 * 82) (6000 * 82) d.D, dist2 (18000 * 55) (6000 * 82) d.D,
              assoc2 18000 55 d.D, assoc2 6000 82 d.D]
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18000 hp2u) (Nat.mul_le_mul_left 6000 hp1u))
            (Nat.mul_le_mul_left 6000 hp3u)
        refine Nat.le_trans (Nat.add_le_add_left hu _) ?_
        rw [← dist2]; exact Nat.mul_le_mul_right d.D (by decide)
      exact z3NonNeg_congr (⟨zEq_symm hpart1, zEq_symm hpart2⟩ :
          z3Eq (zSub (zOfNat (4641920 * d.D))
                     (zOfNat (18000 * (128 * d.p1Num true false) + 6000 * (128 * d.p1Num false true) + 6000 * (128 * d.p1Num true true))),
                zNeg (zOfNat (1536000 * d.D))) _)
        (z3NonNeg_of_upper_sqrt3 _ 2667920 1536000 hge (by decide))
  · -- |1000·WT| ≤ 55·D
    have h128_wt : z3Eq (z3Mul (z3OfZ (128, 0)) (z3Mul (z3OfZ (zOfNat B_DEN)) (locWT d)))
                        (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                              (zOfNat (128 * (9000 * d.D))),
                         zOfNat (384000 * d.D)) := by
      have hm1000 := hmul1000_z3 (locWT d)
      refine z3Eq_trans (hmul128_z3 _)
        (z3Eq_trans (⟨zMul_congr (zEq_refl (128, 0)) hm1000.1, zMul_congr (zEq_refl (128, 0)) hm1000.2⟩ :
          z3Eq _ (zMul (128, 0) (zMul (1000, 0) (locWT d).1), zMul (128, 0) (zMul (1000, 0) (locWT d).2))) ?_)
      constructor
      · refine zEq_trans (zEq_symm (zMul_assoc (128, 0) (1000, 0) _)) ?_
        refine zEq_trans (zMul_sub (zMul (128, 0) (1000, 0)) _ _) ?_
        have hpos_eq : zEq (zMul (zMul (128, 0) (1000, 0)) (zMul (3, 0) (zAdd (jdP1 d) (jdP3 d))))
                           (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true))) := by
          refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) (zMul_ofNat 3 _)) (zEq_trans (zMul_ofNat 128000 _) ?_)
          have hnat : 128000 * (3 * (d.p1Num false true + d.p1Num true true)) =
                      3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true) := by
            rw [Nat.mul_add 3, Nat.mul_add 128000, ← assoc2 128000 3, ← assoc2 128000 3,
                ← assoc2 3000 128, ← assoc2 3000 128]
          dsimp [jdP1, jdP3, zOfNat]; rw [hnat]; exact zEq_refl _
        have hneg_eq : zEq (zMul (zMul (128, 0) (1000, 0)) (zMul (9, 0) (jdD d))) (zOfNat (128 * (9000 * d.D))) := by
          refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) (zMul_ofNat 9 d.D)) (zEq_trans (zMul_ofNat 128000 _) ?_)
          rw [← assoc2 128000 9, ← assoc2 128 9000]; exact zEq_refl _
        exact zSub_congr hpos_eq hneg_eq
      · refine zEq_trans (zEq_symm (zMul_assoc (128, 0) (1000, 0) _)) ?_
        refine zEq_trans (zMul_congr (rfl : zEq (zMul (128, 0) (1000, 0)) (128000, 0)) (zMul_ofNat 3 d.D)) (zEq_trans (zMul_ofNat 128000 _) ?_)
        rw [← assoc2 128000 3]; exact zEq_refl _
    have h128_BT : z3Eq (z3Mul (z3OfZ (128, 0)) (z3OfZ (zMul (zOfNat B_WT) (jdD d)))) (z3OfZ (zOfNat (128 * (55 * d.D)))) :=
      z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ⟨zEq_trans (zMul_congr (zEq_refl _) (zMul_ofNat 55 d.D)) (zMul_ofNat 128 _), rfl⟩
    constructor
    · apply z3NonNeg_of_mul_pos_Z h128_pos
      refine z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Mul_add _ _ _) (z3Add_congr h128_BT h128_wt))) ?_
      have hpart1 : zEq (zAdd (zOfNat (128 * (55 * d.D)))
                              (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                                    (zOfNat (128 * (9000 * d.D)))))
                        (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                              (zOfNat (1144960 * d.D))) := by
        dsimp [zEq, zAdd, zSub, zOfNat]
        have h1 : 128 * (55 * d.D) + 1144960 * d.D = 128 * (9000 * d.D) := by
          rw [← assoc2 128 55, ← dist2, ← assoc2 128 9000]
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_comm (128 * (55 * d.D)), Nat.add_assoc, h1]
      have hge : zLe (zNeg (zOfNat (664960 * d.D)))
                     (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                           (zOfNat (1144960 * d.D))) := by
        dsimp [zLe, zNeg, zSub, zOfNat]
        rw [Nat.zero_add, Nat.zero_add]
        have hl : 1144960 * d.D ≤ (3000 * 80 + 3000 * 80) * d.D + 664960 * d.D := by
          rw [← dist2]; exact Nat.mul_le_mul_right d.D (by decide)
        refine Nat.le_trans hl (Nat.add_le_add_right ?_ _)
        rw [dist2 (3000 * 80) (3000 * 80) d.D, assoc2 3000 80 d.D]
        exact Nat.add_le_add (Nat.mul_le_mul_left 3000 hp1l) (Nat.mul_le_mul_left 3000 hp3l)
      exact z3NonNeg_congr (⟨zEq_symm hpart1, zEq_symm (zAdd_zero_l _)⟩ :
          z3Eq (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                     (zOfNat (1144960 * d.D)), zOfNat (384000 * d.D)) _)
        (z3NonNeg_of_lower_sqrt3 _ 664960 384000 hge (by decide))
    · apply z3NonNeg_of_mul_pos_Z h128_pos
      refine z3NonNeg_congr (z3Eq_symm (z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr h128_BT h128_wt))) ?_
      have hpart1 : zEq (zSub (zOfNat (128 * (55 * d.D)))
                              (zSub (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))
                                    (zOfNat (128 * (9000 * d.D)))))
                        (zSub (zOfNat (1159040 * d.D))
                              (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))) := by
        dsimp [zEq, zSub, zOfNat]
        have h1 : 128 * (55 * d.D) + 128 * (9000 * d.D) = 1159040 * d.D := by
          rw [← assoc2 128 55, ← assoc2 128 9000, ← dist2]
        rw [Nat.zero_add, Nat.zero_add, h1]
      have hpart2 : zEq (zSub (0, 0) (zOfNat (384000 * d.D))) (zNeg (zOfNat (384000 * d.D))) := by
        dsimp [zEq, zSub, zNeg, zOfNat]; rw [Nat.zero_add, Nat.zero_add]
      have hge : zLe (zOfNat (667040 * d.D))
                     (zSub (zOfNat (1159040 * d.D))
                           (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true)))) := by
        dsimp [zLe, zSub, zOfNat]
        rw [Nat.zero_add]
        have hu : 3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true) ≤
                  (3000 * 82 + 3000 * 82) * d.D := by
          rw [dist2 (3000 * 82) (3000 * 82) d.D, assoc2 3000 82 d.D]
          exact Nat.add_le_add (Nat.mul_le_mul_left 3000 hp1u) (Nat.mul_le_mul_left 3000 hp3u)
        refine Nat.le_trans (Nat.add_le_add_left hu _) ?_
        rw [← dist2]; exact Nat.mul_le_mul_right d.D (by decide)
      exact z3NonNeg_congr (⟨zEq_symm hpart1, zEq_symm hpart2⟩ :
          z3Eq (zSub (zOfNat (1159040 * d.D))
                     (zOfNat (3000 * (128 * d.p1Num false true) + 3000 * (128 * d.p1Num true true))),
                zNeg (zOfNat (384000 * d.D))) _)
        (z3NonNeg_of_upper_sqrt3 _ 667040 384000 hge (by decide))

/-- Scale helpers for `Z3Poly` evaluation at `18^k`. -/
private theorem z3_scale18_mul (k1 k2 : Nat) (x y : Z) :
    z3Eq (z3Mul (z3OfZ (zMul (zOfNat (18 ^ k1)) x)) (z3OfZ (zMul (zOfNat (18 ^ k2)) y)))
         (z3OfZ (zMul (zOfNat (18 ^ (k1 + k2))) (zMul x y))) := by
  refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ⟨?_, rfl⟩
  have hpow : zEq (zMul (zOfNat (18 ^ k1)) (zOfNat (18 ^ k2))) (zOfNat (18 ^ (k1 + k2))) := by
    rw [pow_add2]; exact zMul_ofNat _ _
  refine zEq_trans (zMul_assoc (zOfNat (18 ^ k1)) x _) ?_
  refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid x (zOfNat (18 ^ k2)) y)) ?_
  exact zEq_trans (zEq_symm (zMul_assoc (zOfNat (18 ^ k1)) (zOfNat (18 ^ k2)) _)) (zMul_congr hpow (zEq_refl _))

private theorem z3_scale18_add (k : Nat) (x y : Z) :
    z3Eq (z3Add (z3OfZ (zMul (zOfNat (18 ^ k)) x)) (z3OfZ (zMul (zOfNat (18 ^ k)) y)))
         (z3OfZ (zMul (zOfNat (18 ^ k)) (zAdd x y))) :=
  z3Eq_trans (z3Eq_symm (z3OfZ_add _ _)) ⟨zEq_symm (zMul_add _ _ _), rfl⟩

private theorem z3_scale18_sub (k : Nat) (x y : Z) :
    z3Eq (z3Sub (z3OfZ (zMul (zOfNat (18 ^ k)) x)) (z3OfZ (zMul (zOfNat (18 ^ k)) y)))
         (z3OfZ (zMul (zOfNat (18 ^ k)) (zSub x y))) :=
  z3Eq_trans (z3Eq_symm (z3OfZ_sub _ _)) ⟨zEq_symm (zMul_sub _ _ _), rfl⟩

private theorem evalPoly_local_basics (d : JointDist) :
    let ev (deg : Nat) (p : Z3Poly) := evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) deg p
    z3Eq (ev 1 polyK)  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdD d))) ∧
    z3Eq (ev 2 polyK2) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdD d) (jdD d)))) ∧
    z3Eq (ev 3 polyK3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (zMul (jdD d) (zMul (jdD d) (jdD d))))) ∧
    z3Eq (ev 4 polyK4) (z3OfZ (zMul (zOfNat (18 ^ 4)) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))))) ∧
    z3Eq (ev 1 polyP0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP0 d))) ∧
    z3Eq (ev 1 polyP1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP1 d))) ∧
    z3Eq (ev 1 polyP2) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP2 d))) ∧
    z3Eq (ev 1 polyP3) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP3 d))) := by
  dsimp only
  have h1c (c : Nat) (k : Nat) : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) k [⟨0, 0, 0, 0, (c : Int), 0⟩])
                                      (z3OfZ (zMul (zOfNat c) (zPowZ (jdD d) k))) := by
    dsimp [evalPoly, evalTerm, Z3Term.tdeg]
    refine z3Eq_trans (z3Add_zero_r _) ?_
    refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Pow_ofZ (jdD d) k)))))) ?_
    exact z3Eq_symm (z3OfZ_mul (zOfNat c) (zPowZ (jdD d) k))
  have hK1 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyK)
                  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdD d))) :=
    z3Eq_trans (h1c 18 1) ⟨zMul_congr (zEq_refl _) (zMul_one_r _), rfl⟩
  have hK2 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 2 polyK2)
                  (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdD d) (jdD d)))) :=
    z3Eq_trans (h1c 324 2) ⟨zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _)), rfl⟩
  have hK3 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 3 polyK3)
                  (z3OfZ (zMul (zOfNat (18 ^ 3)) (zMul (jdD d) (zMul (jdD d) (jdD d))))) :=
    z3Eq_trans (h1c 5832 3) ⟨zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _))), rfl⟩
  have hK4 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 4 polyK4)
                  (z3OfZ (zMul (zOfNat (18 ^ 4)) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))))) := by
    refine z3Eq_trans (h1c 104976 4) ⟨zMul_congr (zEq_refl _) ?_, rfl⟩
    exact zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) (zMul_one_r _))))
      (zEq_symm (zMul_assoc (jdD d) (jdD d) _))
  have hvar0 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 pVar0) (locW0 d) := by
    dsimp [pVar0, evalPoly, evalTerm, Z3Term.tdeg]
    exact z3Eq_trans (z3Add_zero_r _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_congr (z3Mul_one_r _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Mul_one_l _)))) (z3Mul_one_r _)))
  have hvar1 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 pVar1) (locW1 d) := by
    dsimp [pVar1, evalPoly, evalTerm, Z3Term.tdeg]
    exact z3Eq_trans (z3Add_zero_r _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_congr (z3Mul_one_r _) (z3Eq_trans (z3Mul_one_l _) (z3Mul_one_l _))) (z3Mul_one_r _))))
  have hvar2 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 pVar2) (locW2 d) := by
    dsimp [pVar2, evalPoly, evalTerm, Z3Term.tdeg]
    exact z3Eq_trans (z3Add_zero_r _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_congr (z3Mul_one_r _) (z3Mul_one_l _)) (z3Mul_one_r _)))))
  have hvarT : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 pVarT) (locWT d) := by
    dsimp [pVarT, evalPoly, evalTerm, Z3Term.tdeg]
    exact z3Eq_trans (z3Add_zero_r _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_congr (z3Mul_one_r _) (z3Eq_refl _)) (z3Mul_one_r _))))))
  have hconst_ab (a b : Int) :
      z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 [⟨0, 0, 0, 0, a, b⟩])
           (zMul (toZ a) (jdD d), zMul (toZ b) (jdD d)) := by
    dsimp [evalPoly, evalTerm, Z3Term.tdeg]
    refine z3Eq_trans (z3Add_zero_r _) ?_
    refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Mul_one_r _)))))) ?_
    exact ⟨zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_r _)) (zMul_zero_r _))) (zAdd_zero_r _),
           zEq_trans (zAdd_congr (zMul_zero_r _) (zEq_refl _)) (zAdd_zero_l _)⟩
  have hm9 : toZ (-9) = (0, 9) := rfl
  have hm6 : toZ (-6) = (0, 6) := rfl
  have hP1 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP1)
                  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP1 d))) := by
    dsimp [polyP1]
    refine z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Eq_trans (z3Add_congr (z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Add_congr (hconst_ab 27 (-9)) (z3Eq_trans (evalPoly_scale _ _ _ _ _ _ _ _ _) (z3Mul_congr (z3Eq_refl _) hvarT)))) hvar1) ?_)
    constructor
    · dsimp [locWT, locW1, z3Add, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdP1, jdP3, jdD, zOfNat, toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 3 3, Nat.mul_add 9, ← assoc2 3 9,
          Nat.add_comm (27 * d.D) (9 * d.p1Num false true + 9 * d.p1Num true true),
          Nat.add_assoc (9 * d.p1Num false true + 9 * d.p1Num true true) (27 * d.D) (9 * d.p1Num false true),
          Nat.add_comm (27 * d.D) (9 * d.p1Num false true),
          ← Nat.add_assoc (9 * d.p1Num false true + 9 * d.p1Num true true) (9 * d.p1Num false true) (27 * d.D),
          Nat.add_assoc (9 * d.p1Num false true) (9 * d.p1Num true true) (9 * d.p1Num false true),
          Nat.add_comm (9 * d.p1Num true true) (9 * d.p1Num false true),
          ← Nat.add_assoc (9 * d.p1Num false true) (9 * d.p1Num false true) (9 * d.p1Num true true),
          ← dist2 9 9 (d.p1Num false true),
          Nat.add_assoc (18 * d.p1Num false true) (9 * d.p1Num true true) (27 * d.D),
          Nat.add_comm (9 * d.p1Num true true) (27 * d.D)]
    · dsimp [locWT, locW1, z3Add, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdD, zOfNat]
      rw [hm9]; dsimp [toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 3 3]
  have hP3 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP3)
                  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP3 d))) := by
    dsimp [polyP3]
    refine z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr (z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Add_congr (hconst_ab 27 (-9)) (z3Eq_trans (evalPoly_scale _ _ _ _ _ _ _ _ _) (z3Mul_congr (z3Eq_refl _) hvarT)))) hvar1) ?_)
    constructor
    · dsimp [locWT, locW1, z3Add, z3Sub, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdP1, jdP3, jdD, zOfNat, toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 3 3, Nat.mul_add 9, ← assoc2 3 9,
          Nat.add_comm (27 * d.D) (9 * d.p1Num false true + 9 * d.p1Num true true),
          Nat.add_assoc (9 * d.p1Num false true + 9 * d.p1Num true true) (27 * d.D) (9 * d.p1Num true true),
          Nat.add_comm (27 * d.D) (9 * d.p1Num true true),
          ← Nat.add_assoc (9 * d.p1Num false true + 9 * d.p1Num true true) (9 * d.p1Num true true) (27 * d.D),
          Nat.add_assoc (9 * d.p1Num false true) (9 * d.p1Num true true) (9 * d.p1Num true true),
          ← dist2 9 9 (d.p1Num true true),
          Nat.add_comm (9 * d.p1Num false true) (18 * d.p1Num true true),
          Nat.add_assoc (18 * d.p1Num true true) (9 * d.p1Num false true) (27 * d.D),
          Nat.add_comm (9 * d.p1Num false true) (27 * d.D)]
    · dsimp [locWT, locW1, z3Add, z3Sub, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdD, zOfNat]
      rw [hm9]; dsimp [toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 3 3]
  have hP2 : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP2)
                  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP2 d))) := by
    dsimp [polyP2]
    refine z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Eq_trans (z3Add_congr (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Sub_congr (hconst_ab 18 (-6)) (z3Eq_trans (evalPoly_scale _ _ _ _ _ _ _ _ _) (z3Mul_congr (z3Eq_refl _) hvarT)))) hvar2) ?_)
    constructor
    · dsimp [locWT, locW2, z3Add, z3Sub, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdP1, jdP2, jdP3, jdD, zOfNat, toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 2 9, ← assoc2 2 3, ← dist2 18 18 d.D,
          Nat.add_comm (36 * d.D) (18 * d.p1Num true false + 6 * (d.p1Num false true + d.p1Num true true)),
          Nat.add_assoc (18 * d.p1Num true false) (6 * (d.p1Num false true + d.p1Num true true)) (36 * d.D)]
    · dsimp [locWT, locW2, z3Add, z3Sub, z3Mul, z3OfInt, z3OfZ, zEq, zAdd, zSub, zMul, jdD, zOfNat]
      rw [hm6]; dsimp [toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero])
      rw [← assoc2 2 3, ← dist2 6 6 d.D]
  exact ⟨hK1, hK2, hK3, hK4, hvar0, hP1, hP2, hP3⟩

/-- Universal weighted-cycle extraction in `ℤ[√3]` (2 cycles):
    If `k1, k2 > 0` and `12·(k1·d1 + k2·d2)² ≤ (k1·c1 + k2·c2 + k1·d1 + k2·d2)²`,
    then at least one of `(c1, d1)` or `(c2, d2)` satisfies `12·d² ≤ (c + d)²`! -/
private theorem exact_from_weighted_sum2 (k1 k2 c1 d1 c2 d2 : Z)
    (hk1 : zLt (0, 0) k1) (hk2 : zLt (0, 0) k2)
    (hge : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k1) (z3OfZ c1)) (z3Mul (z3OfZ k2) (z3OfZ c2)))
                           (z3Mul (z3OfInt (-1) 2) (z3Add (z3Mul (z3OfZ k1) (z3OfZ d1)) (z3Mul (z3OfZ k2) (z3OfZ d2)))))) :
    z3NonNeg (z3Sub (z3OfZ c1) (z3Mul (z3OfInt (-1) 2) (z3OfZ d1))) ∨
    z3NonNeg (z3Sub (z3OfZ c2) (z3Mul (z3OfInt (-1) 2) (z3OfZ d2))) := by
  have hnn3 (u : Z3) : z3Eq (z3Neg (z3Neg u)) u := ⟨zNeg_neg u.1, zNeg_neg u.2⟩
  have haddsub3 (a b c d_ : Z3) : z3Eq (z3Add (z3Sub a b) (z3Sub c d_)) (z3Sub (z3Add a c) (z3Add b d_)) :=
    ⟨zEq_add_sub_sub _ _ _ _, zEq_add_sub_sub _ _ _ _⟩
  cases z3Pos_or_neg_nonNeg (z3Neg (z3Sub (z3OfZ c1) (z3Mul (z3OfInt (-1) 2) (z3OfZ d1)))) with
  | inr hn1 => exact Or.inl (z3NonNeg_congr (hnn3 _) hn1)
  | inl hp1 =>
    cases z3Pos_or_neg_nonNeg (z3Neg (z3Sub (z3OfZ c2) (z3Mul (z3OfInt (-1) 2) (z3OfZ d2)))) with
    | inr hn2 => exact Or.inr (z3NonNeg_congr (hnn3 _) hn2)
    | inl hp2 =>
      have hs := z3Pos_add (z3Pos_mul_pos_Z hk1 hp1) (z3Pos_mul_pos_Z hk2 hp2)
      have hneg_eq : z3Eq (z3Add (z3Mul (z3OfZ k1) (z3Neg (z3Sub (z3OfZ c1) (z3Mul (z3OfInt (-1) 2) (z3OfZ d1)))))
                                 (z3Mul (z3OfZ k2) (z3Neg (z3Sub (z3OfZ c2) (z3Mul (z3OfInt (-1) 2) (z3OfZ d2))))))
                          (z3Neg (z3Sub (z3Add (z3Mul (z3OfZ k1) (z3OfZ c1)) (z3Mul (z3OfZ k2) (z3OfZ c2)))
                                        (z3Mul (z3OfInt (-1) 2) (z3Add (z3Mul (z3OfZ k1) (z3OfZ d1)) (z3Mul (z3OfZ k2) (z3OfZ d2)))))) := by
        have hm (k c d_ : Z) :
            z3Eq (z3Mul (z3OfZ k) (z3Sub (z3OfZ c) (z3Mul (z3OfInt (-1) 2) (z3OfZ d_))))
                 (z3Sub (z3Mul (z3OfZ k) (z3OfZ c)) (z3Mul (z3OfInt (-1) 2) (z3Mul (z3OfZ k) (z3OfZ d_)))) :=
          z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr (z3Eq_refl _) (z3Mul_swap_mid (z3OfZ k) (z3OfInt (-1) 2) (z3OfZ d_)))
        refine z3Eq_trans (z3Add_congr (z3Eq_trans (z3Mul_neg_r _ _) (z3Neg_congr (hm k1 c1 d1)))
                                       (z3Eq_trans (z3Mul_neg_r _ _) (z3Neg_congr (hm k2 c2 d2)))) ?_
        have hna (u v : Z3) : z3Eq (z3Add (z3Neg u) (z3Neg v)) (z3Neg (z3Add u v)) := ⟨rfl, rfl⟩
        refine z3Eq_trans (hna _ _) (z3Neg_congr ?_)
        refine z3Eq_trans (haddsub3 _ _ _ _) ?_
        exact z3Sub_congr (z3Eq_refl _) (z3Eq_symm (z3Mul_add _ _ _))
      exact False.elim (z3Pos_not_nonNeg_neg (z3Pos_congr hneg_eq hs) (z3NonNeg_congr (z3Eq_symm (hnn3 _)) hge))

/-- Universal weighted-cycle extraction in `ℤ[√3]` (3 cycles). -/
private theorem exact_from_weighted_sum3 (k1 k2 k3 c1 d1 c2 d2 c3 d3 : Z)
    (hk1 : zLt (0, 0) k1) (hk2 : zLt (0, 0) k2) (hk3 : zLt (0, 0) k3)
    (hge : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k1) (z3OfZ c1))
                                  (z3Add (z3Mul (z3OfZ k2) (z3OfZ c2)) (z3Mul (z3OfZ k3) (z3OfZ c3))))
                           (z3Mul (z3OfInt (-1) 2)
                             (z3Add (z3Mul (z3OfZ k1) (z3OfZ d1))
                                    (z3Add (z3Mul (z3OfZ k2) (z3OfZ d2)) (z3Mul (z3OfZ k3) (z3OfZ d3))))))) :
    z3NonNeg (z3Sub (z3OfZ c1) (z3Mul (z3OfInt (-1) 2) (z3OfZ d1))) ∨
    z3NonNeg (z3Sub (z3OfZ c2) (z3Mul (z3OfInt (-1) 2) (z3OfZ d2))) ∨
    z3NonNeg (z3Sub (z3OfZ c3) (z3Mul (z3OfInt (-1) 2) (z3OfZ d3))) := by
  -- Reduce to 2-term via (c1, d1) and (k2*c2+k3*c3, k2*d2+k3*d3) with k' = 1!
  let c23 := zAdd (zMul k2 c2) (zMul k3 c3)
  let d23 := zAdd (zMul k2 d2) (zMul k3 d3)
  have hge' : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k1) (z3OfZ c1)) (z3Mul (z3OfZ (1, 0)) (z3OfZ c23)))
                              (z3Mul (z3OfInt (-1) 2)
                                (z3Add (z3Mul (z3OfZ k1) (z3OfZ d1)) (z3Mul (z3OfZ (1, 0)) (z3OfZ d23))))) := by
    refine z3NonNeg_congr ?_ hge
    have h23 (a b : Z) : z3Eq (z3Add (z3Mul (z3OfZ k2) (z3OfZ a)) (z3Mul (z3OfZ k3) (z3OfZ b)))
                              (z3Mul (z3OfZ (1, 0)) (z3OfZ (zAdd (zMul k2 a) (zMul k3 b)))) :=
      z3Eq_trans (z3Add_congr (z3Eq_symm (z3OfZ_mul k2 a)) (z3Eq_symm (z3OfZ_mul k3 b)))
        (z3Eq_trans (z3Eq_symm (z3OfZ_add _ _)) (z3Eq_symm (z3Mul_one_l _)))
    exact z3Sub_congr (z3Add_congr (z3Eq_refl _) (h23 c2 c3)) (z3Mul_congr (z3Eq_refl _) (z3Add_congr (z3Eq_refl _) (h23 d2 d3)))
  cases exact_from_weighted_sum2 k1 (1, 0) c1 d1 c23 d23 hk1 (zLt_ofNat_pos (by decide : 0 < 1)) hge' with
  | inl h1 => exact Or.inl h1
  | inr h23 =>
    have h23' : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k2) (z3OfZ c2)) (z3Mul (z3OfZ k3) (z3OfZ c3)))
                                (z3Mul (z3OfInt (-1) 2) (z3Add (z3Mul (z3OfZ k2) (z3OfZ d2)) (z3Mul (z3OfZ k3) (z3OfZ d3))))) := by
      refine z3NonNeg_congr ?_ h23
      have hconv (a b : Z) : z3Eq (z3OfZ (zAdd (zMul k2 a) (zMul k3 b)))
                                  (z3Add (z3Mul (z3OfZ k2) (z3OfZ a)) (z3Mul (z3OfZ k3) (z3OfZ b))) :=
        z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul k2 a) (z3OfZ_mul k3 b))
      exact z3Sub_congr (hconv c2 c3) (z3Mul_congr (z3Eq_refl _) (hconv d2 d3))
    exact Or.inr (exact_from_weighted_sum2 k2 k3 c2 d2 c3 d3 hk2 hk3 h23')

/-- Convert `z3NonNeg (c - (-1 + 2√3)·d)` (for `Nat` `c, d`) into `12·d² ≤ (c + d)²`! -/
private theorem cycleCostGe2Sqrt3Sub1_of_z3NonNeg (c d_ : Nat)
    (h : z3NonNeg (z3Sub (z3OfZ (zOfNat c)) (z3Mul (z3OfInt (-1) 2) (z3OfZ (zOfNat d_))))) :
    12 * (d_ * d_) ≤ (c + d_) * (c + d_) := by
  have heq : z3Eq (z3Sub (z3OfZ (zOfNat c)) (z3Mul (z3OfInt (-1) 2) (z3OfZ (zOfNat d_))))
                  (zOfNat (c + d_), zNeg (zOfNat (2 * d_))) := by
    have hm1 : toZ (-1) = (0, 1) := rfl
    constructor
    · dsimp [z3Sub, z3Mul, z3OfZ, z3OfInt, zEq, zSub, zAdd, zMul, zOfNat]
      rw [hm1]; dsimp only
      repeat (first | rw [Nat.zero_mul] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [Nat.one_mul])
    · dsimp [z3Sub, z3Mul, z3OfZ, z3OfInt, zEq, zSub, zAdd, zNeg, zMul, zOfNat, toZ]
      repeat (first | rw [Nat.zero_mul] | rw [Nat.zero_add] | rw [Nat.add_zero])
  have h' := z3NonNeg_congr heq h
  rcases h' with ⟨_, h2⟩ | ⟨_, hsq⟩ | ⟨h2, _⟩
  · -- 2*d_ ≤ 0 ⇒ d_ = 0
    dsimp [zLe, zNeg, zOfNat] at h2
    have hd0 : d_ = 0 := by
      cases d_ with
      | zero => rfl
      | succ k =>
        rw [Nat.zero_add, Nat.mul_succ] at h2
        exact False.elim (Nat.not_succ_le_zero _ h2)
    rw [hd0]; exact Nat.zero_le _
  · -- 3 * (-2*d_)² ≤ (c + d_)² ⇒ 12 * d_² ≤ (c + d_)²
    have hL : zEq (zMul (3, 0) (zMul (zNeg (zOfNat (2 * d_))) (zNeg (zOfNat (2 * d_))))) (zOfNat (12 * (d_ * d_))) := by
      refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_sq_neg _) (zMul_ofNat (2 * d_) (2 * d_)))) (zEq_trans (zMul_ofNat 3 _) ?_)
      rw [assoc2 2 d_ (2 * d_), ← assoc2 d_ 2 d_, Nat.mul_comm d_ 2, assoc2 2 d_ d_, ← assoc2 2 2 (d_ * d_), ← assoc2 3 4 (d_ * d_)]
      exact zEq_refl _
    have hR : zEq (zMul (zOfNat (c + d_)) (zOfNat (c + d_))) (zOfNat ((c + d_) * (c + d_))) := zMul_ofNat _ _
    have hle := zLe_congr hL hR hsq
    dsimp [zLe, zOfNat] at hle; exact hle
  · dsimp [zLe, zNeg, zOfNat] at h2
    have hd0 : d_ = 0 := by
      cases d_ with
      | zero => rfl
      | succ k =>
        rw [Nat.zero_add, Nat.mul_succ] at h2
        exact False.elim (Nat.not_succ_le_zero _ h2)
    rw [hd0]; exact Nat.zero_le _

/-- Universal Fréchet–Hoeffding bridge for combos `A..D`:
    If `A0 > 0, A1 > 0` and `(4 - 2√3)·X - A0·M0 - A1·M1 ≥ 0` in `ℤ[√3]`,
    then `3·X + dz0·A0 + dz1·A1 - (-1 + 2√3)·X ≥ 0` in `ℤ[√3]`! -/
private theorem combo_z3_ge_of_N_nonneg (d : JointDist) (hv : jdValid d) (X A0 A1 : Z)
    (hA0 : zLt (0, 0) A0) (hA1 : zLt (0, 0) A1)
    (hN : z3NonNeg (z3Sub (z3Sub (z3Mul (z3OfInt 4 (-2)) (z3OfZ X))
                                 (z3Mul (z3OfZ A0) (z3OfZ (zAdd (jdP0 d) (jdP2 d)))))
                          (z3Mul (z3OfZ A1) (z3OfZ (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)))))) :
    z3NonNeg (z3Sub (z3OfZ (zAdd (zMul (3, 0) X) (zAdd (zMul (jdDz0 d) A0) (zMul (jdDz1 d) A1))))
                    (z3Mul (z3OfInt (-1) 2) (z3OfZ X))) := by
  have hM0_le : zLe (0, 0) (zAdd (zMul (jdDz0 d) A0) (zMul A0 (zAdd (jdP0 d) (jdP2 d)))) := by
    have hfh := (jd_dz_abs_le_p1 d false).1
    have hsum : zEq (zOfNat (d.p1Num false false + d.p1Num true false)) (zAdd (jdP0 d) (jdP2 d)) := rfl
    have hnn : zLe (0, 0) (zAdd (jdDz0 d) (zAdd (jdP0 d) (jdP2 d))) :=
      zSub_nonneg_of_le (zLe_congr (zEq_refl _) (zEq_refl _) (zLe_congr (zNeg_congr hsum) (zEq_refl _) hfh))
    exact zLe_congr (zEq_refl _) (zEq_trans (zAdd_mul _ _ A0) (zAdd_congr (zEq_refl _) (zMul_comm _ A0)))
      (zMul_nonneg hnn (zLe_of_zLt hA0))
  have hM1_le : zLe (0, 0) (zAdd (zMul (jdDz1 d) A1) (zMul A1 (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)))) := by
    have hfh := (jd_dz_abs_le_p0 d hv true).1
    have hsum : zEq (zSub (zMul (2, 0) (zOfNat d.D)) (zOfNat (d.p1Num false true + d.p1Num true true)))
                    (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)) :=
      zEq_sub_add_assoc (zMul (2, 0) (jdD d)) (jdP1 d) (jdP3 d)
    have hnn : zLe (0, 0) (zAdd (jdDz1 d) (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d))) :=
      zSub_nonneg_of_le (zLe_congr (zNeg_congr hsum) (zEq_refl _) hfh)
    exact zLe_congr (zEq_refl _) (zEq_trans (zAdd_mul _ _ A1) (zAdd_congr (zEq_refl _) (zMul_comm _ A1)))
      (zMul_nonneg hnn (zLe_of_zLt hA1))
  have hdiff_nn : z3NonNeg (z3OfZ (zAdd (zAdd (zMul (jdDz0 d) A0) (zMul A0 (zAdd (jdP0 d) (jdP2 d))))
                                        (zAdd (zMul (jdDz1 d) A1) (zMul A1 (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)))))) :=
    Or.inl ⟨zLe_add hM0_le hM1_le, Nat.le_refl 0⟩
  refine z3NonNeg_congr ?_ (z3NonNeg_add hN hdiff_nn)
  -- Check: ((4-2√3)*X - A0*M0 - A1*M1) + ((dz0*A0 + A0*M0) + (dz1*A1 + A1*M1)) = (3*X + dz0*A0 + dz1*A1) - (-1+2√3)*X!
  let M0 := zAdd (jdP0 d) (jdP2 d)
  let M1 := zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)
  have h4X : z3Eq (z3Sub (z3OfZ (zMul (3, 0) X)) (z3Mul (z3OfInt (-1) 2) (z3OfZ X)))
                  (z3Mul (z3OfInt 4 (-2)) (z3OfZ X)) := by
    have h3 : z3Eq (z3OfZ (zMul (3, 0) X)) (z3Mul (z3OfInt 3 0) (z3OfZ X)) := z3OfZ_mul (3, 0) X
    refine z3Eq_trans (z3Sub_congr h3 (z3Eq_refl _)) (z3Eq_trans (z3Eq_symm (z3Sub_mul _ _ _)) (z3Mul_congr ?_ (z3Eq_refl _)))
    exact ⟨rfl, rfl⟩
  have hcancel : z3Eq (z3Add (z3Sub (z3Sub (z3Mul (z3OfInt 4 (-2)) (z3OfZ X)) (z3Mul (z3OfZ A0) (z3OfZ M0))) (z3Mul (z3OfZ A1) (z3OfZ M1)))
                             (z3OfZ (zAdd (zAdd (zMul (jdDz0 d) A0) (zMul A0 M0)) (zAdd (zMul (jdDz1 d) A1) (zMul A1 M1)))))
                      (z3Add (z3Mul (z3OfInt 4 (-2)) (z3OfZ X)) (z3OfZ (zAdd (zMul (jdDz0 d) A0) (zMul (jdDz1 d) A1)))) := by
    have hsub1 : z3Eq (z3Add (z3Sub (z3Sub (z3Mul (z3OfInt 4 (-2)) (z3OfZ X)) (z3OfZ (zMul A0 M0))) (z3OfZ (zMul A1 M1)))
                             (z3Add (z3Add (z3OfZ (zMul (jdDz0 d) A0)) (z3OfZ (zMul A0 M0)))
                                    (z3Add (z3OfZ (zMul (jdDz1 d) A1)) (z3OfZ (zMul A1 M1)))))
                      (z3Add (z3Mul (z3OfInt 4 (-2)) (z3OfZ X))
                             (z3Add (z3OfZ (zMul (jdDz0 d) A0)) (z3OfZ (zMul (jdDz1 d) A1)))) := by
      -- ((U - P) - Q) + ((R + P) + (S + Q)) = U + (R + S)
      have hring (U P Q R S : Z) :
          zEq (zAdd (zSub (zSub U P) Q) (zAdd (zAdd R P) (zAdd S Q))) (zAdd U (zAdd R S)) := by
        refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_swap4 R P S Q)) ?_
        refine zEq_trans (zAdd_congr (zEq_symm (zEq_sub_add_assoc U P Q)) (zEq_refl _)) ?_
        exact zEq_add_sub_cancel_pairs U (zAdd R S) (zAdd P Q)
      exact ⟨hring _ _ _ _ _, hring _ _ _ _ _⟩
    refine z3Eq_trans (z3Add_congr (z3Sub_congr (z3Sub_congr (z3Eq_refl _) (z3Eq_symm (z3OfZ_mul A0 M0))) (z3Eq_symm (z3OfZ_mul A1 M1)))
      (z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_add _ _) (z3OfZ_add _ _)))) ?_
    exact z3Eq_trans hsub1 (z3Add_congr (z3Eq_refl _) (z3Eq_symm (z3OfZ_add _ _)))
  refine z3Eq_trans hcancel (z3Eq_trans (z3Add_congr (z3Eq_symm h4X) (z3Eq_refl _)) ?_)
  -- (A - B) + C = (A + C) - B
  have hsub_add_r (A B C : Z) : zEq (zAdd (zSub A B) C) (zSub (zAdd A C) B) := by
    dsimp [zEq, zAdd, zSub]
    rw [Nat.add_assoc A.1 B.2 C.1, Nat.add_comm B.2 C.1, ← Nat.add_assoc A.1 C.1 B.2,
        Nat.add_assoc A.2 B.1 C.2, Nat.add_comm B.1 C.2, ← Nat.add_assoc A.2 C.2 B.1]
  have hsub_add_r3 (A B C : Z3) : z3Eq (z3Add (z3Sub A B) C) (z3Sub (z3Add A C) B) :=
    ⟨hsub_add_r _ _ _, hsub_add_r _ _ _⟩
  exact z3Eq_trans (hsub_add_r3 _ _ _) (z3Sub_congr (z3Eq_symm (z3OfZ_add _ _)) (z3Eq_refl _))

/-- Helper: unpack `checkQuadPoly p deg s1 s2 = true` and prove `z3NonNeg (evalPoly ... p)` in the matching quadrant! -/
private theorem evalPoly_nonneg_of_checkQuad (w0 w1 w2 wt : Z3) (D : Z) (hD : zLt (0, 0) D)
    (deg : Nat) (p : Z3Poly) (s1 s2 : Int) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1)
    (hw0 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w0) (z3OfZ (zMul (zOfNat B_W0) D)))
    (hw1 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w1) (z3OfZ (zMul (zOfNat B_W1) D)))
    (hw2 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w2) (z3OfZ (zMul (zOfNat B_W2) D)))
    (hwt : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) wt) (z3OfZ (zMul (zOfNat B_WT) D)))
    (hw0_nn : z3NonNeg w0)
    (hw1_s : z3NonNeg (z3Mul (z3OfZ (toZ s1)) w1))
    (hw2_s : z3NonNeg (z3Mul (z3OfZ (toZ s2)) w2))
    (hok : checkQuadPoly p deg s1 s2 = true) :
    z3NonNeg (evalPoly w0 w1 w2 wt D deg p) := by
  dsimp [checkQuadPoly] at hok
  obtain ⟨h0123, hrt⟩ := bool_and_elim hok
  obtain ⟨h012, hr2⟩ := bool_and_elim h0123
  obtain ⟨h01, hr1⟩ := bool_and_elim h012
  obtain ⟨hf, hr0⟩ := bool_and_elim h01
  have hfac := factorPoly_sound w0 w1 w2 wt D deg s1 s2 hs1 hs2 p hf
  have hP0 := z3NonNeg_of_z3Pos (polyPosOnBox_sound w0 w1 w2 wt D hD (deg - 1) _ hw0 hw1 hw2 hwt hr0)
  have hP1 := z3NonNeg_of_z3Pos (polyPosOnBox_sound w0 w1 w2 wt D hD (deg - 1) _ hw0 hw1 hw2 hwt hr1)
  have hP2 := z3NonNeg_of_z3Pos (polyPosOnBox_sound w0 w1 w2 wt D hD (deg - 1) _ hw0 hw1 hw2 hwt hr2)
  have hPT := z3NonNeg_of_z3Pos (polyPosOnBox_sound w0 w1 w2 wt D hD (deg - 2) _ hw0 hw1 hw2 hwt hrt)
  exact z3NonNeg_congr (z3Eq_symm hfac)
    (z3NonNeg_add (z3NonNeg_mul hw0_nn hP0)
      (z3NonNeg_add (z3NonNeg_mul hw1_s hP1)
        (z3NonNeg_add (z3NonNeg_mul hw2_s hP2)
          (z3NonNeg_mul (z3NonNeg_sq wt) hPT))))

/-- Helper: extract `zLt (0, 0) X` from `polyPosOnBox deg p = true` and `evalPoly p = 18^deg * X`! -/
private theorem zLt_of_polyPos_scale18 (w0 w1 w2 wt : Z3) (D : Z) (hD : zLt (0, 0) D)
    (deg : Nat) (p : Z3Poly) (X : Z)
    (hw0 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w0) (z3OfZ (zMul (zOfNat B_W0) D)))
    (hw1 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w1) (z3OfZ (zMul (zOfNat B_W1) D)))
    (hw2 : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) w2) (z3OfZ (zMul (zOfNat B_W2) D)))
    (hwt : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) wt) (z3OfZ (zMul (zOfNat B_WT) D)))
    (heval : z3Eq (evalPoly w0 w1 w2 wt D deg p) (z3OfZ (zMul (zOfNat (18 ^ deg)) X)))
    (hok : polyPosOnBox deg p = true) : zLt (0, 0) X := by
  have hpos := z3Pos_congr heval (polyPosOnBox_sound w0 w1 w2 wt D hD deg p hw0 hw1 hw2 hwt hok)
  have hpos2 := z3Pos_of_mul_pos_Z (zLt_ofNat_pos (pow_pos2 (by decide : 0 < 18) deg))
    (z3Pos_congr (z3OfZ_mul (zOfNat (18 ^ deg)) X) hpos)
  exact z3Pos_ofZ_to_zLt hpos2

/-- Common local polynomial evaluations & denominator strict positivity on `B_loc`. -/
private structure LocalCommon (d : JointDist) where
  hD    : zLt (0, 0) (jdD d)
  hw0_nn : z3NonNeg (locW0 d)
  hw0   : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW0 d)) (z3OfZ (zMul (zOfNat B_W0) (jdD d)))
  hw1   : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW1 d)) (z3OfZ (zMul (zOfNat B_W1) (jdD d)))
  hw2   : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locW2 d)) (z3OfZ (zMul (zOfNat B_W2) (jdD d)))
  hwt   : z3AbsLe (z3Mul (z3OfZ (zOfNat B_DEN)) (locWT d)) (z3OfZ (zMul (zOfNat B_WT) (jdD d)))
  hK1   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyK)  (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdD d)))
  hK2   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 2 polyK2) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdD d) (jdD d))))
  hK3   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 3 polyK3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (zMul (jdD d) (zMul (jdD d) (jdD d)))))
  hK4   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 4 polyK4) (z3OfZ (zMul (zOfNat (18 ^ 4)) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)))))
  hP0   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP0 d)))
  hP1   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP1 d)))
  hP2   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP2) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP2 d)))
  hP3   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyP3) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdP3 d)))
  hS0   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyS0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdSl0 d)))
  hS1   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyS1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdSl1 d)))
  hM0   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyM0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (zAdd (jdP0 d) (jdP2 d))))
  hM1   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyM1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d))))
  hD0   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyD0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (cycDen0 d)))
  hD1   : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 1 polyD1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (cycDen1 d)))
  hDA2  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 2 polyDA2) (z3OfZ (zMul (zOfNat (18 ^ 2)) (cycDen2 d)))
  hS0sq : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 2 polyS0sq) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdSl0 d) (jdSl0 d))))
  hDB3  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 3 polyDB3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (cycDen3 d)))
  hDC3  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 3 polyDC3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (cycDen4 d)))
  hDD4  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) 4 polyDD4) (z3OfZ (zMul (zOfNat (18 ^ 4)) (cycDen5 d)))
  hc0_pos : zLt (0, 0) (cycDen0 d)
  hc1_pos : zLt (0, 0) (cycDen1 d)
  hc2_pos : zLt (0, 0) (cycDen2 d)
  hc3_pos : zLt (0, 0) (cycDen3 d)
  hc4_pos : zLt (0, 0) (cycDen4 d)
  hc5_pos : zLt (0, 0) (cycDen5 d)

private theorem mkLocalCommon (d : JointDist) (hv : jdValid d) (hloc : inLocalBox d) :
    LocalCommon d := by
  obtain ⟨hw0_nn, hw0, hw1, hw2, hwt⟩ := inLocalBox_coord_bounds d hloc
  have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (deg : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) deg p
  obtain ⟨hK1, hK2, hK3, hK4, hP0, hP1, hP2, hP3⟩ := evalPoly_local_basics d
  have hS0 : z3Eq (ev 1 polyS0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdSl0 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr hP2 hP0) (z3_scale18_sub 1 _ _))
  have hS1 : z3Eq (ev 1 polyS1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (jdSl1 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr hP3 hP1) (z3_scale18_sub 1 _ _))
  have hM0 : z3Eq (ev 1 polyM0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (zAdd (jdP0 d) (jdP2 d)))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Eq_trans (z3Add_congr hP0 hP2) (z3_scale18_add 1 _ _))
  have h36 : z3Eq (ev 1 (pConst 36 0)) (z3OfZ (zMul (zOfNat (18 ^ 1)) (zMul (2, 0) (jdD d)))) := by
    dsimp [ev, pConst, evalPoly, evalTerm, Z3Term.tdeg]
    refine z3Eq_trans (z3Add_zero_r _) ?_
    refine z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Eq_trans (z3Mul_one_l _) (z3Mul_one_r _)))))) ?_
    refine z3Eq_trans (z3Eq_symm (z3OfZ_mul (36, 0) (jdD d))) ⟨?_, rfl⟩
    exact zMul_assoc (18, 0) (2, 0) (jdD d)
  have hM1 : z3Eq (ev 1 polyM1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr h36 hP1) (z3_scale18_sub 1 _ _))) hP3)
        (z3_scale18_sub 1 _ _))
  have hD0 : z3Eq (ev 1 polyD0) (z3OfZ (zMul (zOfNat (18 ^ 1)) (cycDen0 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr hK1 hS0) (z3_scale18_sub 1 _ _))
  have hD1 : z3Eq (ev 1 polyD1) (z3OfZ (zMul (zOfNat (18 ^ 1)) (cycDen1 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr hK1 hS1) (z3_scale18_sub 1 _ _))
  have hS0S1 : z3Eq (ev 2 (pMul polyS0 polyS1)) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdSl0 d) (jdSl1 d)))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS0 polyS1 rfl rfl) (z3Eq_trans (z3Mul_congr hS0 hS1) (z3_scale18_mul 1 1 _ _))
  have hDA2 : z3Eq (ev 2 polyDA2) (z3OfZ (zMul (zOfNat (18 ^ 2)) (cycDen2 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr hK2 hS0S1) (z3_scale18_sub 2 _ _))
  have hS0sq : z3Eq (ev 2 polyS0sq) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdSl0 d) (jdSl0 d)))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS0 polyS0 rfl rfl) (z3Eq_trans (z3Mul_congr hS0 hS0) (z3_scale18_mul 1 1 _ _))
  have hS1sq : z3Eq (ev 2 polyS1sq) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdSl1 d) (jdSl1 d)))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS1 polyS1 rfl rfl) (z3Eq_trans (z3Mul_congr hS1 hS1) (z3_scale18_mul 1 1 _ _))
  have hDB3 : z3Eq (ev 3 polyDB3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (cycDen3 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr hK3 (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyS0sq polyS1 rfl rfl) (z3Eq_trans (z3Mul_congr hS0sq hS1) (z3_scale18_mul 2 1 _ _))))
        (z3_scale18_sub 3 _ _))
  have hDC3 : z3Eq (ev 3 polyDC3) (z3OfZ (zMul (zOfNat (18 ^ 3)) (cycDen4 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr hK3 (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyS0 polyS1sq rfl rfl) (z3Eq_trans (z3Mul_congr hS0 hS1sq) (z3_scale18_mul 1 2 _ _))))
        (z3_scale18_sub 3 _ _))
  have hDD4 : z3Eq (ev 4 polyDD4) (z3OfZ (zMul (zOfNat (18 ^ 4)) (cycDen5 d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr hK4 (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 2 polyS0sq polyS1sq rfl rfl) (z3Eq_trans (z3Mul_congr hS0sq hS1sq) (z3_scale18_mul 2 2 _ _))))
        (z3_scale18_sub 4 _ _))
  obtain ⟨hd01234, hok_dd4⟩ := bool_and_elim local_dens_ok
  obtain ⟨hd0123, hok_dc3⟩ := bool_and_elim hd01234
  obtain ⟨hd012, hok_db3⟩ := bool_and_elim hd0123
  obtain ⟨hd01, hok_da2⟩ := bool_and_elim hd012
  obtain ⟨hok_d0, hok_d1⟩ := bool_and_elim hd01
  exact ⟨hD, hw0_nn, hw0, hw1, hw2, hwt, hK1, hK2, hK3, hK4, hP0, hP1, hP2, hP3, hS0, hS1, hM0, hM1,
    hD0, hD1, hDA2, hS0sq, hDB3, hDC3, hDD4,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 1 polyD0 _ hw0 hw1 hw2 hwt hD0 hok_d0,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 1 polyD1 _ hw0 hw1 hw2 hwt hD1 hok_d1,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 2 polyDA2 _ hw0 hw1 hw2 hwt hDA2 hok_da2,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 3 polyDB3 _ hw0 hw1 hw2 hwt hDB3 hok_db3,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 3 polyDC3 _ hw0 hw1 hw2 hwt hDC3 hok_dc3,
    zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) hD 4 polyDD4 _ hw0 hw1 hw2 hwt hDD4 hok_dd4⟩

private theorem local_N_nonneg (d : JointDist) (lc : LocalCommon d)
    (deg : Nat) (pDen pA0 pA1 pN : Z3Poly) (X A0 A1 : Z)
    (hpDen : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) deg pDen) (z3OfZ (zMul (zOfNat (18 ^ deg)) X)))
    (hpA0  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) (deg - 1) pA0) (z3OfZ (zMul (zOfNat (18 ^ (deg - 1))) A0)))
    (hpA1  : z3Eq (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) (deg - 1) pA1) (z3OfZ (zMul (zOfNat (18 ^ (deg - 1))) A1)))
    (hpN_def : pN = pSub (pSub (pScale 4 (-2) pDen) (pMul pA0 polyM0)) (pMul pA1 polyM1))
    (hdA0 : pA0.degLe (deg - 1) = true) (hdA1 : pA1.degLe (deg - 1) = true)
    (hdeg1 : (deg - 1) + 1 = deg)
    (hN_ev_nn : z3NonNeg (evalPoly (locW0 d) (locW1 d) (locW2 d) (locWT d) (jdD d) deg pN)) :
    z3NonNeg (z3Sub (z3Sub (z3Mul (z3OfInt 4 (-2)) (z3OfZ X))
                           (z3Mul (z3OfZ A0) (z3OfZ (zAdd (jdP0 d) (jdP2 d)))))
                    (z3Mul (z3OfZ A1) (z3OfZ (zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d))))) := by
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (k : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) k p
  let M0 := zAdd (jdP0 d) (jdP2 d)
  let M1 := zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d)
  have h4D : z3Eq (ev deg (pScale 4 (-2) pDen))
                  (z3Mul (z3OfZ (zOfNat (18 ^ deg))) (z3Mul (z3OfInt 4 (-2)) (z3OfZ X))) :=
    z3Eq_trans (evalPoly_scale _ _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Mul_congr (z3Eq_refl _) (z3Eq_trans hpDen (z3OfZ_mul _ _))) (z3Mul_swap_mid _ _ _))
  have hA0M0 : z3Eq (ev deg (pMul pA0 polyM0))
                    (z3Mul (z3OfZ (zOfNat (18 ^ deg))) (z3Mul (z3OfZ A0) (z3OfZ M0))) := by
    have h1 := evalPoly_mul w0 w1 w2 wt (jdD d) (deg - 1) 1 pA0 polyM0 hdA0 rfl
    rw [hdeg1] at h1
    refine z3Eq_trans h1 (z3Eq_trans (z3Mul_congr hpA0 lc.hM0) (z3Eq_trans (z3_scale18_mul (deg - 1) 1 A0 M0) ?_))
    rw [hdeg1]
    exact z3Eq_trans (z3OfZ_mul _ _) (z3Mul_congr (z3Eq_refl _) (z3OfZ_mul A0 M0))
  have hA1M1 : z3Eq (ev deg (pMul pA1 polyM1))
                    (z3Mul (z3OfZ (zOfNat (18 ^ deg))) (z3Mul (z3OfZ A1) (z3OfZ M1))) := by
    have h1 := evalPoly_mul w0 w1 w2 wt (jdD d) (deg - 1) 1 pA1 polyM1 hdA1 rfl
    rw [hdeg1] at h1
    refine z3Eq_trans h1 (z3Eq_trans (z3Mul_congr hpA1 lc.hM1) (z3Eq_trans (z3_scale18_mul (deg - 1) 1 A1 M1) ?_))
    rw [hdeg1]
    exact z3Eq_trans (z3OfZ_mul _ _) (z3Mul_congr (z3Eq_refl _) (z3OfZ_mul A1 M1))
  have hN_eq : z3Eq (ev deg pN)
                    (z3Mul (z3OfZ (zOfNat (18 ^ deg)))
                      (z3Sub (z3Sub (z3Mul (z3OfInt 4 (-2)) (z3OfZ X)) (z3Mul (z3OfZ A0) (z3OfZ M0)))
                             (z3Mul (z3OfZ A1) (z3OfZ M1)))) := by
    rw [hpN_def]
    refine z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr h4D hA0M0) (z3Eq_symm (z3Mul_sub _ _ _)))) hA1M1)
        (z3Eq_symm (z3Mul_sub _ _ _)))
  exact z3NonNeg_of_mul_pos_Z (zLt_ofNat_pos (pow_pos2 (by decide : 0 < 18) deg)) (z3NonNeg_congr hN_eq hN_ev_nn)

private theorem z3OfZ_congr {a b : Z} (h : zEq a b) : z3Eq (z3OfZ a) (z3OfZ b) := ⟨h, rfl⟩
private theorem z3Mul_pos1_l (w : Z3) : z3Eq (z3Mul (z3OfZ (toZ 1)) w) w := z3Mul_one_l w
private theorem z3Mul_neg1_l (w : Z3) : z3Eq (z3Mul (z3OfZ (toZ (-1))) w) (z3Neg w) :=
  z3Eq_trans (z3Mul_neg_l z3One w) (z3Neg_congr (z3Mul_one_l w))

private theorem deg_polyK  : polyK.degLe 1 = true := rfl
private theorem deg_polyK2 : polyK2.degLe 2 = true := rfl
private theorem deg_polyK3 : polyK3.degLe 3 = true := rfl
private theorem deg_polyP0 : polyP0.degLe 1 = true := rfl
private theorem deg_polyP1 : polyP1.degLe 1 = true := rfl
private theorem deg_polyS0 : polyS0.degLe 1 = true := rfl
private theorem deg_polyS1 : polyS1.degLe 1 = true := rfl
private theorem deg_polyS0sq : polyS0sq.degLe 2 = true := rfl
private theorem deg_polyD0 : polyD0.degLe 1 = true := rfl
private theorem deg_polyD1 : polyD1.degLe 1 = true := rfl
private theorem deg_polyDA2 : polyDA2.degLe 2 = true := rfl
private theorem deg_polyDB3 : polyDB3.degLe 3 = true := rfl
private theorem deg_polyDC3 : polyDC3.degLe 3 = true := rfl
private theorem deg_polyDD4 : polyDD4.degLe 4 = true := rfl
private theorem deg_polyY01 : polyY01.degLe 2 = true := rfl
private theorem deg_polyZ01 : polyZ01.degLe 2 = true := rfl
private theorem deg_polyB2B : polyB2B.degLe 2 = true := rfl
private theorem deg_polyYB  : polyYB.degLe 3 = true := rfl
private theorem deg_polyZB  : polyZB.degLe 3 = true := rfl
private theorem deg_polyYC  : polyYC.degLe 3 = true := rfl
private theorem deg_polyZC  : polyZC.degLe 2 = true := rfl
private theorem deg_polyYD  : polyYD.degLe 4 = true := rfl
private theorem deg_polyZD  : polyZD.degLe 3 = true := rfl
private theorem deg_polyA0A : polyA0A.degLe 4 = true := rfl
private theorem deg_polyA1A : polyA1A.degLe 4 = true := rfl
private theorem deg_polyA0B : polyA0B.degLe 5 = true := rfl
private theorem deg_polyA1B : polyA1B.degLe 5 = true := rfl
private theorem deg_polyA0C : polyA0C.degLe 4 = true := rfl
private theorem deg_polyA1C : polyA1C.degLe 4 = true := rfl
private theorem deg_polyA0D : polyA0D.degLe 5 = true := rfl
private theorem deg_polyA1D : polyA1D.degLe 5 = true := rfl
private theorem deg_subA0A : (pSub (pMul polyY01 polyD0) (pMul polyP0 polyDA2)).degLe 3 = true := rfl
private theorem deg_subA1A : (pSub (pMul polyP1 polyDA2) (pMul polyZ01 polyD1)).degLe 3 = true := rfl
private theorem deg_mulKD0 : (pMul polyK polyD0).degLe 2 = true := rfl
private theorem deg_mulD1DA2 : (pMul polyD1 polyDA2).degLe 3 = true := rfl
private theorem deg_mulD1DB3 : (pMul polyD1 polyDB3).degLe 4 = true := rfl
private theorem deg_subA0B : (pSub (pMul polyD0 polyYB) (pMul polyP0 polyDB3)).degLe 4 = true := rfl
private theorem deg_subA1B : (pSub (pMul polyP1 polyDB3) (pMul polyZB polyD1)).degLe 4 = true := rfl
private theorem deg_addKS0 : (pAdd polyK polyS0).degLe 1 = true := rfl
private theorem deg_mulD0DC3 : (pMul polyD0 polyDC3).degLe 4 = true := rfl
private theorem deg_mulZCD0 : (pMul polyZC polyD0).degLe 3 = true := rfl
private theorem deg_subK2S0sq : (pSub polyK2 polyS0sq).degLe 2 = true := rfl

private theorem local_quadA_exact (d : JointDist) (hv : jdValid d) (lc : LocalCommon d)
    (hw1_pos : z3NonNeg (locW1 d)) (hw2_neg : z3NonNeg (z3Neg (locW2 d))) :
    HasCycleGe2Sqrt3Sub1 d := by
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (deg : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) deg p
  have hY01 : z3Eq (ev 2 polyY01) (z3OfZ (zMul (zOfNat (18 ^ 2)) (numY01 d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyK polyP1 deg_polyK deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK1 lc.hP1) (z3_scale18_mul 1 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS1 polyP0 deg_polyS1 deg_polyP0) (z3Eq_trans (z3Mul_congr lc.hS1 lc.hP0) (z3_scale18_mul 1 1 _ _))))
        (z3_scale18_add 2 _ _))
  have hZ01 : z3Eq (ev 2 polyZ01) (z3OfZ (zMul (zOfNat (18 ^ 2)) (numZ01 d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyK polyP0 deg_polyK deg_polyP0) (z3Eq_trans (z3Mul_congr lc.hK1 lc.hP0) (z3_scale18_mul 1 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS0 polyP1 deg_polyS0 deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hS0 lc.hP1) (z3_scale18_mul 1 1 _ _))))
        (z3_scale18_add 2 _ _))
  have hDenA : z3Eq (ev 5 polyDenA) (z3OfZ (zMul (zOfNat (18 ^ 5)) (zMul (jdD d) (denA d)))) := by
    have h1 : z3Eq (ev 2 (pMul polyK polyD0)) (z3OfZ (zMul (zOfNat (18 ^ 2)) (zMul (jdD d) (cycDen0 d)))) :=
      z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyK polyD0 deg_polyK deg_polyD0) (z3Eq_trans (z3Mul_congr lc.hK1 lc.hD0) (z3_scale18_mul 1 1 _ _))
    have h2 : z3Eq (ev 3 (pMul polyD1 polyDA2)) (z3OfZ (zMul (zOfNat (18 ^ 3)) (zMul (cycDen1 d) (cycDen2 d)))) :=
      z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyD1 polyDA2 deg_polyD1 deg_polyDA2) (z3Eq_trans (z3Mul_congr lc.hD1 lc.hDA2) (z3_scale18_mul 1 2 _ _))
    refine z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 3 _ _ deg_mulKD0 deg_mulD1DA2) (z3Eq_trans (z3Mul_congr h1 h2) (z3Eq_trans (z3_scale18_mul 2 3 _ _) ?_))
    exact z3OfZ_congr (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (cycDen0 d) _))
  have hA0A : z3Eq (ev 4 polyA0A) (z3OfZ (zMul (zOfNat (18 ^ 4)) (numA0A d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyD1 _ deg_polyD1 deg_subA0A)
      (z3Eq_trans (z3Mul_congr lc.hD1 (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
        (z3Eq_trans (z3Sub_congr
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyY01 polyD0 deg_polyY01 deg_polyD0) (z3Eq_trans (z3Mul_congr hY01 lc.hD0) (z3_scale18_mul 2 1 _ _)))
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyP0 polyDA2 deg_polyP0 deg_polyDA2) (z3Eq_trans (z3Mul_congr lc.hP0 lc.hDA2) (z3_scale18_mul 1 2 _ _))))
          (z3_scale18_sub 3 _ _))))
        (z3_scale18_mul 1 3 _ _))
  have hA1A : z3Eq (ev 4 polyA1A) (z3OfZ (zMul (zOfNat (18 ^ 4)) (numA1A d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyD0 _ deg_polyD0 deg_subA1A)
      (z3Eq_trans (z3Mul_congr lc.hD0 (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
        (z3Eq_trans (z3Sub_congr
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyP1 polyDA2 deg_polyP1 deg_polyDA2) (z3Eq_trans (z3Mul_congr lc.hP1 lc.hDA2) (z3_scale18_mul 1 2 _ _)))
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyZ01 polyD1 deg_polyZ01 deg_polyD1) (z3Eq_trans (z3Mul_congr hZ01 lc.hD1) (z3_scale18_mul 2 1 _ _))))
          (z3_scale18_sub 3 _ _))))
        (z3_scale18_mul 1 3 _ _))
  obtain ⟨hok0, hok1⟩ := bool_and_elim local_a01_A_ok
  have hA0_pos : zLt (0, 0) (numA0A d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 4 polyA0A _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA0A hok0
  have hA1_pos : zLt (0, 0) (numA1A d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 4 polyA1A _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA1A hok1
  have hNA_ev := evalPoly_nonneg_of_checkQuad w0 w1 w2 wt (jdD d) lc.hD 5 polyNA 1 (-1) rfl rfl
    lc.hw0 lc.hw1 lc.hw2 lc.hwt lc.hw0_nn
    (z3NonNeg_congr (z3Eq_symm (z3Mul_pos1_l w1)) hw1_pos)
    (z3NonNeg_congr (z3Eq_symm (z3Mul_neg1_l w2)) hw2_neg) local_quadA_ok
  have hNA_nn := local_N_nonneg d lc 5 polyDenA polyA0A polyA1A polyNA (zMul (jdD d) (denA d)) (numA0A d) (numA1A d)
    hDenA hA0A hA1A rfl deg_polyA0A deg_polyA1A rfl hNA_ev
  have hcore := combo_z3_ge_of_N_nonneg d hv (zMul (jdD d) (denA d)) (numA0A d) (numA1A d) hA0_pos hA1_pos hNA_nn
  obtain ⟨hi0, hi1, hi2, hd0, hd1, hd2, hcost⟩ := comboA_identity d hv lc.hc0_pos lc.hc1_pos lc.hc2_pos
  have h4D_pos : zLt (0, 0) (zMul (4, 0) (jdD d)) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) lc.hD
  have hscaled := z3NonNeg_mul_Z (zLe_of_zLt h4D_pos) hcore
  let k0 := zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))
  let k1 := zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))
  let k2 := zMul (cycDen0 d) (cycDen1 d)
  let c0 := (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2
  let c1 := (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2
  let c2 := (jdCycleWalk d true [false, true] (jdCycleWalk d true [false, true] 0 1).1 (jdCycleWalk d true [false, true] 1 0).2.1).2.2
  let d0 := 1 * ((jdCycleWalk d false [false] 0 1).1 + (jdCycleWalk d false [false] 1 0).2.1) * d.D ^ 1
  let d1 := 1 * ((jdCycleWalk d true [true] 0 1).1 + (jdCycleWalk d true [true] 1 0).2.1) * d.D ^ 1
  let d2 := 2 * ((jdCycleWalk d true [false, true] 0 1).1 + (jdCycleWalk d true [false, true] 1 0).2.1) * d.D ^ 2
  have hdtot : zEq (zAdd (zMul k0 (zOfNat d0)) (zAdd (zMul k1 (zOfNat d1)) (zMul k2 (zOfNat d2))))
                   (zMul (zMul (4, 0) (jdD d)) (zMul (jdD d) (denA d))) := by
    let Y := zMul (zMul (jdD d) (jdD d)) (denA d)
    have h12 : zEq (zAdd Y (zMul (2, 0) Y)) (zMul (3, 0) Y) :=
      zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (2, 0) Y))
    have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
      zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
    exact zEq_trans (zAdd_congr hd0 (zAdd_congr hd1 hd2))
      (zEq_trans (zAdd_congr (zEq_refl Y) h12)
        (zEq_trans h13 (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (denA d)))
          (zEq_symm (zMul_assoc (4, 0) (jdD d) _)))))
  have hge3 : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k0) (z3OfZ (zOfNat c0)))
                                     (z3Add (z3Mul (z3OfZ k1) (z3OfZ (zOfNat c1))) (z3Mul (z3OfZ k2) (z3OfZ (zOfNat c2)))))
                              (z3Mul (z3OfInt (-1) 2)
                                (z3Add (z3Mul (z3OfZ k0) (z3OfZ (zOfNat d0)))
                                       (z3Add (z3Mul (z3OfZ k1) (z3OfZ (zOfNat d1))) (z3Mul (z3OfZ k2) (z3OfZ (zOfNat d2))))))) := by
    refine z3NonNeg_congr ?_ hscaled
    refine z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr ?_ ?_)
    · refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ?_
      refine z3Eq_trans (z3OfZ_congr (zEq_symm (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))) ?_
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))))
    · refine z3Eq_trans (z3Mul_swap_mid _ (z3OfInt (-1) 2) _) (z3Mul_congr (z3Eq_refl _) ?_)
      refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_trans (z3OfZ_congr (zEq_symm hdtot)) ?_)
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))))
  rcases exact_from_weighted_sum3 k0 k1 k2 (zOfNat c0) (zOfNat d0) (zOfNat c1) (zOfNat d1) (zOfNat c2) (zOfNat d2)
    (zMul_pos_pos lc.hD (zMul_pos_pos lc.hc1_pos lc.hc2_pos))
    (zMul_pos_pos lc.hD (zMul_pos_pos lc.hc0_pos lc.hc2_pos))
    (zMul_pos_pos lc.hc0_pos lc.hc1_pos) hge3 with h | h | h
  · exact ⟨[false], List.Mem.head _, _, _, hi0, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c0 d0 h⟩
  · exact ⟨[true], List.Mem.tail _ (List.Mem.head _), _, _, hi1, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c1 d1 h⟩
  · exact ⟨[false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, _, hi2, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c2 d2 h⟩

private theorem local_quadB_exact (d : JointDist) (hv : jdValid d) (lc : LocalCommon d)
    (hw1_pos : z3NonNeg (locW1 d)) (hw2_pos : z3NonNeg (locW2 d)) :
    HasCycleGe2Sqrt3Sub1 d := by
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (deg : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) deg p
  have hB2B : z3Eq (ev 2 polyB2B) (z3OfZ (zMul (zOfNat (18 ^ 2)) (b2B d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyP0 _ deg_polyP0 deg_addKS0)
      (z3Eq_trans (z3Mul_congr lc.hP0 (z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Eq_trans (z3Add_congr lc.hK1 lc.hS0) (z3_scale18_add 1 _ _))))
        (z3_scale18_mul 1 1 _ _))
  have hYB : z3Eq (ev 3 polyYB) (z3OfZ (zMul (zOfNat (18 ^ 3)) (numYB d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyK2 polyP1 deg_polyK2 deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK2 lc.hP1) (z3_scale18_mul 2 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyS1 polyB2B deg_polyS1 deg_polyB2B) (z3Eq_trans (z3Mul_congr lc.hS1 hB2B) (z3_scale18_mul 1 2 _ _))))
        (z3_scale18_add 3 _ _))
  have hZB : z3Eq (ev 3 polyZB) (z3OfZ (zMul (zOfNat (18 ^ 3)) (numZB d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyK polyB2B deg_polyK deg_polyB2B) (z3Eq_trans (z3Mul_congr lc.hK1 hB2B) (z3_scale18_mul 1 2 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyS0sq polyP1 deg_polyS0sq deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hS0sq lc.hP1) (z3_scale18_mul 2 1 _ _))))
        (z3_scale18_add 3 _ _))
  have hDenB : z3Eq (ev 6 polyDenB) (z3OfZ (zMul (zOfNat (18 ^ 6)) (zMul (jdD d) (denB d)))) := by
    have h2 : z3Eq (ev 4 (pMul polyD1 polyDB3)) (z3OfZ (zMul (zOfNat (18 ^ 4)) (zMul (cycDen1 d) (cycDen3 d)))) :=
      z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyD1 polyDB3 deg_polyD1 deg_polyDB3) (z3Eq_trans (z3Mul_congr lc.hD1 lc.hDB3) (z3_scale18_mul 1 3 _ _))
    refine z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 4 polyK2 _ deg_polyK2 deg_mulD1DB3) (z3Eq_trans (z3Mul_congr lc.hK2 h2) (z3Eq_trans (z3_scale18_mul 2 4 _ _) ?_))
    exact z3OfZ_congr (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) _))
  have hA0B : z3Eq (ev 5 polyA0B) (z3OfZ (zMul (zOfNat (18 ^ 5)) (numA0B d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 4 polyD1 _ deg_polyD1 deg_subA0B)
      (z3Eq_trans (z3Mul_congr lc.hD1 (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
        (z3Eq_trans (z3Sub_congr
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyD0 polyYB deg_polyD0 deg_polyYB) (z3Eq_trans (z3Mul_congr lc.hD0 hYB) (z3_scale18_mul 1 3 _ _)))
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyP0 polyDB3 deg_polyP0 deg_polyDB3) (z3Eq_trans (z3Mul_congr lc.hP0 lc.hDB3) (z3_scale18_mul 1 3 _ _))))
          (z3_scale18_sub 4 _ _))))
        (z3_scale18_mul 1 4 _ _))
  have hA1B : z3Eq (ev 5 polyA1B) (z3OfZ (zMul (zOfNat (18 ^ 5)) (numA1B d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 4 polyK _ deg_polyK deg_subA1B)
      (z3Eq_trans (z3Mul_congr lc.hK1 (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
        (z3Eq_trans (z3Sub_congr
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyP1 polyDB3 deg_polyP1 deg_polyDB3) (z3Eq_trans (z3Mul_congr lc.hP1 lc.hDB3) (z3_scale18_mul 1 3 _ _)))
          (z3Eq_trans (evalPoly_mul _ _ _ _ _ 3 1 polyZB polyD1 deg_polyZB deg_polyD1) (z3Eq_trans (z3Mul_congr hZB lc.hD1) (z3_scale18_mul 3 1 _ _))))
          (z3_scale18_sub 4 _ _))))
        (z3_scale18_mul 1 4 _ _))
  obtain ⟨hok0, hok1⟩ := bool_and_elim local_a01_B_ok
  have hA0_pos : zLt (0, 0) (numA0B d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 5 polyA0B _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA0B hok0
  have hA1_pos : zLt (0, 0) (numA1B d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 5 polyA1B _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA1B hok1
  have hNB_ev := evalPoly_nonneg_of_checkQuad w0 w1 w2 wt (jdD d) lc.hD 6 polyNB 1 1 rfl rfl
    lc.hw0 lc.hw1 lc.hw2 lc.hwt lc.hw0_nn
    (z3NonNeg_congr (z3Eq_symm (z3Mul_pos1_l w1)) hw1_pos)
    (z3NonNeg_congr (z3Eq_symm (z3Mul_pos1_l w2)) hw2_pos) local_quadB_ok
  have hNB_nn := local_N_nonneg d lc 6 polyDenB polyA0B polyA1B polyNB (zMul (jdD d) (denB d)) (numA0B d) (numA1B d)
    hDenB hA0B hA1B rfl deg_polyA0B deg_polyA1B rfl hNB_ev
  have hcore := combo_z3_ge_of_N_nonneg d hv (zMul (jdD d) (denB d)) (numA0B d) (numA1B d) hA0_pos hA1_pos hNB_nn
  obtain ⟨hi1, hi3, hd1, hd3, hcost⟩ := comboB_identity d hv lc.hc1_pos lc.hc3_pos
  have h4D_pos : zLt (0, 0) (zMul (4, 0) (jdD d)) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) lc.hD
  have hscaled := z3NonNeg_mul_Z (zLe_of_zLt h4D_pos) hcore
  let k1 := zMul (zMul (jdD d) (jdD d)) (cycDen3 d)
  let k3 := cycDen1 d
  let c1 := (jdCycleWalk d true [true] (jdCycleWalk d true [true] 0 1).1 (jdCycleWalk d true [true] 1 0).2.1).2.2
  let c3 := (jdCycleWalk d true [false, false, true] (jdCycleWalk d true [false, false, true] 0 1).1 (jdCycleWalk d true [false, false, true] 1 0).2.1).2.2
  let d1 := 1 * ((jdCycleWalk d true [true] 0 1).1 + (jdCycleWalk d true [true] 1 0).2.1) * d.D ^ 1
  let d3 := 3 * ((jdCycleWalk d true [false, false, true] 0 1).1 + (jdCycleWalk d true [false, false, true] 1 0).2.1) * d.D ^ 3
  have hdtot : zEq (zAdd (zMul k1 (zOfNat d1)) (zMul k3 (zOfNat d3)))
                   (zMul (zMul (4, 0) (jdD d)) (zMul (jdD d) (denB d))) := by
    let Y := zMul (zMul (jdD d) (jdD d)) (denB d)
    have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
      zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
    exact zEq_trans (zAdd_congr hd1 hd3)
      (zEq_trans h13 (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (denB d))) (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))
  have hge2 : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k1) (z3OfZ (zOfNat c1))) (z3Mul (z3OfZ k3) (z3OfZ (zOfNat c3))))
                              (z3Mul (z3OfInt (-1) 2) (z3Add (z3Mul (z3OfZ k1) (z3OfZ (zOfNat d1))) (z3Mul (z3OfZ k3) (z3OfZ (zOfNat d3)))))) := by
    refine z3NonNeg_congr ?_ hscaled
    refine z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr ?_ ?_)
    · refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ?_
      refine z3Eq_trans (z3OfZ_congr (zEq_symm (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))) ?_
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))
    · refine z3Eq_trans (z3Mul_swap_mid _ (z3OfInt (-1) 2) _) (z3Mul_congr (z3Eq_refl _) ?_)
      refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_trans (z3OfZ_congr (zEq_symm hdtot)) ?_)
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))
  cases exact_from_weighted_sum2 k1 k3 (zOfNat c1) (zOfNat d1) (zOfNat c3) (zOfNat d3)
    (zMul_pos_pos (zMul_pos_pos lc.hD lc.hD) lc.hc3_pos) lc.hc1_pos hge2 with
  | inl h => exact ⟨[true], List.Mem.tail _ (List.Mem.head _), _, _, hi1, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c1 d1 h⟩
  | inr h => exact ⟨[false, false, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, _, hi3, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c3 d3 h⟩

private theorem local_quadC_exact (d : JointDist) (hv : jdValid d) (lc : LocalCommon d)
    (hw1_neg : z3NonNeg (z3Neg (locW1 d))) (hw2_neg : z3NonNeg (z3Neg (locW2 d))) :
    HasCycleGe2Sqrt3Sub1 d := by
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (deg : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) deg p
  have hY01 : z3Eq (ev 2 polyY01) (z3OfZ (zMul (zOfNat (18 ^ 2)) (numY01 d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyK polyP1 deg_polyK deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK1 lc.hP1) (z3_scale18_mul 1 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyS1 polyP0 deg_polyS1 deg_polyP0) (z3Eq_trans (z3Mul_congr lc.hS1 lc.hP0) (z3_scale18_mul 1 1 _ _))))
        (z3_scale18_add 2 _ _))
  have hYC : z3Eq (ev 3 polyYC) (z3OfZ (zMul (zOfNat (18 ^ 3)) (numYC d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyK2 polyP1 deg_polyK2 deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK2 lc.hP1) (z3_scale18_mul 2 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyS1 polyY01 deg_polyS1 deg_polyY01) (z3Eq_trans (z3Mul_congr lc.hS1 hY01) (z3_scale18_mul 1 2 _ _))))
        (z3_scale18_add 3 _ _))
  have hZC : z3Eq (ev 2 polyZC) (z3OfZ (zMul (zOfNat (18 ^ 2)) (numZC d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyP1 polyD0 deg_polyP1 deg_polyD0) (z3Eq_trans (z3Mul_congr lc.hP1 lc.hD0) (z3_scale18_mul 1 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyP0 polyD1 deg_polyP0 deg_polyD1) (z3Eq_trans (z3Mul_congr lc.hP0 lc.hD1) (z3_scale18_mul 1 1 _ _))))
        (z3_scale18_sub 2 _ _))
  have hDenC : z3Eq (ev 5 polyDenC) (z3OfZ (zMul (zOfNat (18 ^ 5)) (zMul (jdD d) (denC d)))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 4 polyK _ deg_polyK deg_mulD0DC3)
      (z3Eq_trans (z3Mul_congr lc.hK1
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyD0 polyDC3 deg_polyD0 deg_polyDC3) (z3Eq_trans (z3Mul_congr lc.hD0 lc.hDC3) (z3_scale18_mul 1 3 _ _))))
        (z3_scale18_mul 1 4 _ _))
  have hA0C : z3Eq (ev 4 polyA0C) (z3OfZ (zMul (zOfNat (18 ^ 4)) (numA0C d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 3 1 polyYC polyD0 deg_polyYC deg_polyD0) (z3Eq_trans (z3Mul_congr hYC lc.hD0) (z3_scale18_mul 3 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyP0 polyDC3 deg_polyP0 deg_polyDC3) (z3Eq_trans (z3Mul_congr lc.hP0 lc.hDC3) (z3_scale18_mul 1 3 _ _))))
        (z3_scale18_sub 4 _ _))
  have hA1C : z3Eq (ev 4 polyA1C) (z3OfZ (zMul (zOfNat (18 ^ 4)) (numA1C d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyK _ deg_polyK deg_mulZCD0)
      (z3Eq_trans (z3Mul_congr lc.hK1
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyZC polyD0 deg_polyZC deg_polyD0) (z3Eq_trans (z3Mul_congr hZC lc.hD0) (z3_scale18_mul 2 1 _ _))))
        (z3_scale18_mul 1 3 _ _))
  obtain ⟨hok0, hok1⟩ := bool_and_elim local_a01_C_ok
  have hA0_pos : zLt (0, 0) (numA0C d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 4 polyA0C _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA0C hok0
  have hA1_pos : zLt (0, 0) (numA1C d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 4 polyA1C _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA1C hok1
  have hNC_ev := evalPoly_nonneg_of_checkQuad w0 w1 w2 wt (jdD d) lc.hD 5 polyNC (-1) (-1) rfl rfl
    lc.hw0 lc.hw1 lc.hw2 lc.hwt lc.hw0_nn
    (z3NonNeg_congr (z3Eq_symm (z3Mul_neg1_l w1)) hw1_neg)
    (z3NonNeg_congr (z3Eq_symm (z3Mul_neg1_l w2)) hw2_neg) local_quadC_ok
  have hNC_nn := local_N_nonneg d lc 5 polyDenC polyA0C polyA1C polyNC (zMul (jdD d) (denC d)) (numA0C d) (numA1C d)
    hDenC hA0C hA1C rfl deg_polyA0C deg_polyA1C rfl hNC_ev
  have hcore := combo_z3_ge_of_N_nonneg d hv (zMul (jdD d) (denC d)) (numA0C d) (numA1C d) hA0_pos hA1_pos hNC_nn
  obtain ⟨hi0, hi4, hd0, hd4, hcost⟩ := comboC_identity d hv lc.hc0_pos lc.hc4_pos
  have h4D2_pos : zLt (0, 0) (zMul (4, 0) (zMul (jdD d) (jdD d))) :=
    zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) (zMul_pos_pos lc.hD lc.hD)
  have hscaled := z3NonNeg_mul_Z (zLe_of_zLt h4D2_pos) hcore
  let k0 := zMul (zMul (jdD d) (jdD d)) (cycDen4 d)
  let k4 := cycDen0 d
  let c0 := (jdCycleWalk d false [false] (jdCycleWalk d false [false] 0 1).1 (jdCycleWalk d false [false] 1 0).2.1).2.2
  let c4 := (jdCycleWalk d true [false, true, true] (jdCycleWalk d true [false, true, true] 0 1).1 (jdCycleWalk d true [false, true, true] 1 0).2.1).2.2
  let d0 := 1 * ((jdCycleWalk d false [false] 0 1).1 + (jdCycleWalk d false [false] 1 0).2.1) * d.D ^ 1
  let d4 := 3 * ((jdCycleWalk d true [false, true, true] 0 1).1 + (jdCycleWalk d true [false, true, true] 1 0).2.1) * d.D ^ 3
  have hdtot : zEq (zAdd (zMul k0 (zOfNat d0)) (zMul k4 (zOfNat d4)))
                   (zMul (zMul (4, 0) (zMul (jdD d) (jdD d))) (zMul (jdD d) (denC d))) := by
    let Y := zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (denC d)
    have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
      zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
    refine zEq_trans (zAdd_congr hd0 hd4) (zEq_trans h13 ?_)
    refine zEq_trans (zMul_congr (zEq_refl _) ?_) (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _))
    exact zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) (zMul_assoc _ (jdD d) (denC d))
  have hge2 : z3NonNeg (z3Sub (z3Add (z3Mul (z3OfZ k0) (z3OfZ (zOfNat c0))) (z3Mul (z3OfZ k4) (z3OfZ (zOfNat c4))))
                              (z3Mul (z3OfInt (-1) 2) (z3Add (z3Mul (z3OfZ k0) (z3OfZ (zOfNat d0))) (z3Mul (z3OfZ k4) (z3OfZ (zOfNat d4)))))) := by
    refine z3NonNeg_congr ?_ hscaled
    refine z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr ?_ ?_)
    · refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) ?_
      refine z3Eq_trans (z3OfZ_congr (zEq_symm (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _))))) ?_
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))
    · refine z3Eq_trans (z3Mul_swap_mid _ (z3OfInt (-1) 2) _) (z3Mul_congr (z3Eq_refl _) ?_)
      refine z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) (z3Eq_trans (z3OfZ_congr (zEq_symm hdtot)) ?_)
      exact z3Eq_trans (z3OfZ_add _ _) (z3Add_congr (z3OfZ_mul _ _) (z3OfZ_mul _ _))
  cases exact_from_weighted_sum2 k0 k4 (zOfNat c0) (zOfNat d0) (zOfNat c4) (zOfNat d4)
    (zMul_pos_pos (zMul_pos_pos lc.hD lc.hD) lc.hc4_pos) lc.hc0_pos hge2 with
  | inl h => exact ⟨[false], List.Mem.head _, _, _, hi0, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c0 d0 h⟩
  | inr h => exact ⟨[false, true, true], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, _, hi4, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c4 d4 h⟩

private theorem local_quadD_exact (d : JointDist) (hv : jdValid d) (lc : LocalCommon d)
    (hw1_neg : z3NonNeg (z3Neg (locW1 d))) (hw2_pos : z3NonNeg (locW2 d)) :
    HasCycleGe2Sqrt3Sub1 d := by
  let w0 := locW0 d; let w1 := locW1 d; let w2 := locW2 d; let wt := locWT d
  let ev (deg : Nat) (p : Z3Poly) := evalPoly w0 w1 w2 wt (jdD d) deg p
  have hB2B : z3Eq (ev 2 polyB2B) (z3OfZ (zMul (zOfNat (18 ^ 2)) (b2B d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 1 polyP0 _ deg_polyP0 deg_addKS0)
      (z3Eq_trans (z3Mul_congr lc.hP0 (z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _) (z3Eq_trans (z3Add_congr lc.hK1 lc.hS0) (z3_scale18_add 1 _ _))))
        (z3_scale18_mul 1 1 _ _))
  have hYB : z3Eq (ev 3 polyYB) (z3OfZ (zMul (zOfNat (18 ^ 3)) (numYB d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyK2 polyP1 deg_polyK2 deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK2 lc.hP1) (z3_scale18_mul 2 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyS1 polyB2B deg_polyS1 deg_polyB2B) (z3Eq_trans (z3Mul_congr lc.hS1 hB2B) (z3_scale18_mul 1 2 _ _))))
        (z3_scale18_add 3 _ _))
  have hYD : z3Eq (ev 4 polyYD) (z3OfZ (zMul (zOfNat (18 ^ 4)) (numYD d))) :=
    z3Eq_trans (evalPoly_add _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Add_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 3 1 polyK3 polyP1 deg_polyK3 deg_polyP1) (z3Eq_trans (z3Mul_congr lc.hK3 lc.hP1) (z3_scale18_mul 3 1 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 3 polyS1 polyYB deg_polyS1 deg_polyYB) (z3Eq_trans (z3Mul_congr lc.hS1 hYB) (z3_scale18_mul 1 3 _ _))))
        (z3_scale18_add 4 _ _))
  have hZD : z3Eq (ev 3 polyZD) (z3OfZ (zMul (zOfNat (18 ^ 3)) (numZD d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 2 polyP1 _ deg_polyP1 deg_subK2S0sq)
          (z3Eq_trans (z3Mul_congr lc.hP1 (z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _) (z3Eq_trans (z3Sub_congr lc.hK2 lc.hS0sq) (z3_scale18_sub 2 _ _))))
            (z3_scale18_mul 1 2 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 1 polyB2B polyD1 deg_polyB2B deg_polyD1) (z3Eq_trans (z3Mul_congr hB2B lc.hD1) (z3_scale18_mul 2 1 _ _))))
        (z3_scale18_sub 3 _ _))
  have hDenD : z3Eq (ev 6 polyDenD) (z3OfZ (zMul (zOfNat (18 ^ 6)) (zMul (jdD d) (denD d)))) := by
    refine z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 4 polyK2 polyDD4 deg_polyK2 deg_polyDD4) (z3Eq_trans (z3Mul_congr lc.hK2 lc.hDD4) (z3Eq_trans (z3_scale18_mul 2 4 _ _) ?_))
    exact z3OfZ_congr (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (cycDen5 d)))
  have hA0D : z3Eq (ev 5 polyA0D) (z3OfZ (zMul (zOfNat (18 ^ 5)) (numA0D d))) :=
    z3Eq_trans (evalPoly_sub _ _ _ _ _ _ _ _)
      (z3Eq_trans (z3Sub_congr
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 4 polyD0 polyYD deg_polyD0 deg_polyYD) (z3Eq_trans (z3Mul_congr lc.hD0 hYD) (z3_scale18_mul 1 4 _ _)))
        (z3Eq_trans (evalPoly_mul _ _ _ _ _ 1 4 polyP0 polyDD4 deg_polyP0 deg_polyDD4) (z3Eq_trans (z3Mul_congr lc.hP0 lc.hDD4) (z3_scale18_mul 1 4 _ _))))
        (z3_scale18_sub 5 _ _))
  have hA1D : z3Eq (ev 5 polyA1D) (z3OfZ (zMul (zOfNat (18 ^ 5)) (numA1D d))) :=
    z3Eq_trans (evalPoly_mul _ _ _ _ _ 2 3 polyK2 polyZD deg_polyK2 deg_polyZD) (z3Eq_trans (z3Mul_congr lc.hK2 hZD) (z3_scale18_mul 2 3 _ _))
  obtain ⟨hok0, hok1⟩ := bool_and_elim local_a01_D_ok
  have hA0_pos : zLt (0, 0) (numA0D d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 5 polyA0D _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA0D hok0
  have hA1_pos : zLt (0, 0) (numA1D d) := zLt_of_polyPos_scale18 w0 w1 w2 wt (jdD d) lc.hD 5 polyA1D _ lc.hw0 lc.hw1 lc.hw2 lc.hwt hA1D hok1
  have hND_ev := evalPoly_nonneg_of_checkQuad w0 w1 w2 wt (jdD d) lc.hD 6 polyND (-1) 1 rfl rfl
    lc.hw0 lc.hw1 lc.hw2 lc.hwt lc.hw0_nn
    (z3NonNeg_congr (z3Eq_symm (z3Mul_neg1_l w1)) hw1_neg)
    (z3NonNeg_congr (z3Eq_symm (z3Mul_pos1_l w2)) hw2_pos) local_quadD_ok
  have hND_nn := local_N_nonneg d lc 6 polyDenD polyA0D polyA1D polyND (zMul (jdD d) (denD d)) (numA0D d) (numA1D d)
    hDenD hA0D hA1D rfl deg_polyA0D deg_polyA1D rfl hND_ev
  have hcore := combo_z3_ge_of_N_nonneg d hv (zMul (jdD d) (denD d)) (numA0D d) (numA1D d) hA0_pos hA1_pos hND_nn
  obtain ⟨hi5, hd5, hcost⟩ := comboD_identity d hv lc.hc5_pos
  have h4D2_pos : zLt (0, 0) (zMul (4, 0) (zMul (jdD d) (jdD d))) :=
    zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) (zMul_pos_pos lc.hD lc.hD)
  have hscaled := z3NonNeg_mul_Z (zLe_of_zLt h4D2_pos) hcore
  let c5 := (jdCycleWalk d true [false, false, true, true] (jdCycleWalk d true [false, false, true, true] 0 1).1 (jdCycleWalk d true [false, false, true, true] 1 0).2.1).2.2
  let d5 := 4 * ((jdCycleWalk d true [false, false, true, true] 0 1).1 + (jdCycleWalk d true [false, false, true, true] 1 0).2.1) * d.D ^ 4
  have hdtot : zEq (zOfNat d5) (zMul (zMul (4, 0) (zMul (jdD d) (jdD d))) (zMul (jdD d) (denD d))) :=
    zEq_trans hd5 (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) (zMul_assoc _ (jdD d) (denD d))))
      (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _)))
  have hge1 : z3NonNeg (z3Sub (z3OfZ (zOfNat c5)) (z3Mul (z3OfInt (-1) 2) (z3OfZ (zOfNat d5)))) := by
    refine z3NonNeg_congr ?_ hscaled
    refine z3Eq_trans (z3Mul_sub _ _ _) (z3Sub_congr ?_ ?_)
    · exact z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) (z3OfZ_congr (zEq_symm (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _)))))
    · exact z3Eq_trans (z3Mul_swap_mid _ (z3OfInt (-1) 2) _) (z3Mul_congr (z3Eq_refl _) (z3Eq_trans (z3Eq_symm (z3OfZ_mul _ _)) (z3OfZ_congr (zEq_symm hdtot))))
  exact ⟨[false, false, true, true],
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
    _, _, hi5, cycleCostGe2Sqrt3Sub1_of_z3NonNeg c5 d5 hge1⟩

/-- Master Local Box Exact Theorem (Part A Finale):
    For EVERY valid `d : JointDist` inside the dyadic local box
    `B_loc = [0, 1/128] × [80/128, 82/128] × [53/128, 55/128] × [80/128, 82/128]`,
    there exists a cycle in `Σ₆` with exact invariant stationary cost `≥ 2√3 - 1`! -/
theorem local_box_exact_sound (d : JointDist) (hv : jdValid d) (hloc : inLocalBox d) :
    HasCycleGe2Sqrt3Sub1 d := by
  have lc := mkLocalCommon d hv hloc
  cases z3NonNeg_or_neg (locW1 d) with
  | inl hw1_pos =>
    cases z3NonNeg_or_neg (locW2 d) with
    | inr hw2_neg => exact local_quadA_exact d hv lc hw1_pos hw2_neg
    | inl hw2_pos => exact local_quadB_exact d hv lc hw1_pos hw2_pos
  | inr hw1_neg =>
    cases z3NonNeg_or_neg (locW2 d) with
    | inr hw2_neg => exact local_quadC_exact d hv lc hw1_neg hw2_neg
    | inl hw2_pos => exact local_quadD_exact d hv lc hw1_neg hw2_pos

/-! ## Section 4: Exact 2nd-Order Taylor Model (`Tm2`) Engine & `verifyLeafTm2_sound` (Part B) -/

def K_TM_nat   : Nat := 16
def K_TM       : Int := 16
def S2_nat     : Nat := 19660800 -- S_nat * 16 = 1228800 * 16
def S2         : Int := 19660800
def S2SQ       : Int := 386547056640000 -- S2 * S2
def EXACT_TGT2 : Int := 48446224 -- EXACT_TGT * 16

/-- Exact integer-scaled 2nd-order 4-variable Taylor Model:
    `v ≈ (c + ∑ l_i u_i + ∑_{i≤j} q_{ij} u_i u_j) / S2 ± err / S2` over `u ∈ [-1, 1]^4`. -/
structure Tm2 where
  c   : Int
  l0  : Int
  l1  : Int
  l2  : Int
  l3  : Int
  q00 : Int
  q01 : Int
  q02 : Int
  q03 : Int
  q11 : Int
  q12 : Int
  q13 : Int
  q22 : Int
  q23 : Int
  q33 : Int
  err : Int

def Tm2.pt (v : Int) : Tm2 :=
  ⟨v, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Tm2.l1Norm (a : Tm2) : Int :=
  iabs a.l0 + iabs a.l1 + iabs a.l2 + iabs a.l3

def Tm2.q1Norm (a : Tm2) : Int :=
  iabs a.q00 + iabs a.q01 + iabs a.q02 + iabs a.q03 +
  iabs a.q11 + iabs a.q12 + iabs a.q13 +
  iabs a.q22 + iabs a.q23 + iabs a.q33

def Tm2.dev (a : Tm2) : Int := a.l1Norm + a.q1Norm + a.err

def Tm2.add (a b : Tm2) : Tm2 :=
  ⟨a.c + b.c,
   a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3,
   a.q00 + b.q00, a.q01 + b.q01, a.q02 + b.q02, a.q03 + b.q03,
   a.q11 + b.q11, a.q12 + b.q12, a.q13 + b.q13,
   a.q22 + b.q22, a.q23 + b.q23, a.q33 + b.q33,
   a.err + b.err⟩

def Tm2.sub (a b : Tm2) : Tm2 :=
  ⟨a.c - b.c,
   a.l0 - b.l0, a.l1 - b.l1, a.l2 - b.l2, a.l3 - b.l3,
   a.q00 - b.q00, a.q01 - b.q01, a.q02 - b.q02, a.q03 - b.q03,
   a.q11 - b.q11, a.q12 - b.q12, a.q13 - b.q13,
   a.q22 - b.q22, a.q23 - b.q23, a.q33 - b.q33,
   a.err + b.err⟩

def Tm2.scaleInt (a : Tm2) (k : Int) : Tm2 :=
  ⟨a.c * k,
   a.l0 * k, a.l1 * k, a.l2 * k, a.l3 * k,
   a.q00 * k, a.q01 * k, a.q02 * k, a.q03 * k,
   a.q11 * k, a.q12 * k, a.q13 * k,
   a.q22 * k, a.q23 * k, a.q33 * k,
   a.err * iabs k⟩

def Tm2.divPos (a : Tm2) (d : Int) : Tm2 :=
  let c   := Int.tdiv a.c d
  let l0  := Int.tdiv a.l0 d;  let l1  := Int.tdiv a.l1 d;  let l2  := Int.tdiv a.l2 d;  let l3  := Int.tdiv a.l3 d
  let q00 := Int.tdiv a.q00 d; let q01 := Int.tdiv a.q01 d; let q02 := Int.tdiv a.q02 d; let q03 := Int.tdiv a.q03 d
  let q11 := Int.tdiv a.q11 d; let q12 := Int.tdiv a.q12 d; let q13 := Int.tdiv a.q13 d
  let q22 := Int.tdiv a.q22 d; let q23 := Int.tdiv a.q23 d; let q33 := Int.tdiv a.q33 d
  let remL := iabs (a.c - d * c) +
              iabs (a.l0 - d * l0) + iabs (a.l1 - d * l1) + iabs (a.l2 - d * l2) + iabs (a.l3 - d * l3)
  let remQ := iabs (a.q00 - d * q00) + iabs (a.q01 - d * q01) + iabs (a.q02 - d * q02) + iabs (a.q03 - d * q03) +
              iabs (a.q11 - d * q11) + iabs (a.q12 - d * q12) + iabs (a.q13 - d * q13) +
              iabs (a.q22 - d * q22) + iabs (a.q23 - d * q23) + iabs (a.q33 - d * q33)
  ⟨c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, safeDivCeil (remL + remQ + a.err) d⟩

def Tm2.mul (a b : Tm2) : Tm2 :=
  let nc := a.c * b.c
  let nl0 := a.c * b.l0 + b.c * a.l0; let nl1 := a.c * b.l1 + b.c * a.l1
  let nl2 := a.c * b.l2 + b.c * a.l2; let nl3 := a.c * b.l3 + b.c * a.l3
  let nq00 := a.c * b.q00 + b.c * a.q00 + a.l0 * b.l0
  let nq01 := a.c * b.q01 + b.c * a.q01 + a.l0 * b.l1 + a.l1 * b.l0
  let nq02 := a.c * b.q02 + b.c * a.q02 + a.l0 * b.l2 + a.l2 * b.l0
  let nq03 := a.c * b.q03 + b.c * a.q03 + a.l0 * b.l3 + a.l3 * b.l0
  let nq11 := a.c * b.q11 + b.c * a.q11 + a.l1 * b.l1
  let nq12 := a.c * b.q12 + b.c * a.q12 + a.l1 * b.l2 + a.l2 * b.l1
  let nq13 := a.c * b.q13 + b.c * a.q13 + a.l1 * b.l3 + a.l3 * b.l1
  let nq22 := a.c * b.q22 + b.c * a.q22 + a.l2 * b.l2
  let nq23 := a.c * b.q23 + b.c * a.q23 + a.l2 * b.l3 + a.l3 * b.l2
  let nq33 := a.c * b.q33 + b.c * a.q33 + a.l3 * b.l3
  let c   := Int.tdiv nc S2
  let l0  := Int.tdiv nl0 S2;  let l1  := Int.tdiv nl1 S2;  let l2  := Int.tdiv nl2 S2;  let l3  := Int.tdiv nl3 S2
  let q00 := Int.tdiv nq00 S2; let q01 := Int.tdiv nq01 S2; let q02 := Int.tdiv nq02 S2; let q03 := Int.tdiv nq03 S2
  let q11 := Int.tdiv nq11 S2; let q12 := Int.tdiv nq12 S2; let q13 := Int.tdiv nq13 S2
  let q22 := Int.tdiv nq22 S2; let q23 := Int.tdiv nq23 S2; let q33 := Int.tdiv nq33 S2
  let remL := iabs (nc - S2 * c) +
              iabs (nl0 - S2 * l0) + iabs (nl1 - S2 * l1) + iabs (nl2 - S2 * l2) + iabs (nl3 - S2 * l3)
  let remQ := iabs (nq00 - S2 * q00) + iabs (nq01 - S2 * q01) + iabs (nq02 - S2 * q02) + iabs (nq03 - S2 * q03) +
              iabs (nq11 - S2 * q11) + iabs (nq12 - S2 * q12) + iabs (nq13 - S2 * q13) +
              iabs (nq22 - S2 * q22) + iabs (nq23 - S2 * q23) + iabs (nq33 - S2 * q33)
  let l1a := a.l1Norm; let l1b := b.l1Norm
  let qea := a.q1Norm + a.err; let qeb := b.q1Norm + b.err
  let remH := iabs a.c * b.err + iabs b.c * a.err + l1a * qeb + l1b * qea + qea * qeb
  ⟨c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, safeDivCeil (remL + remQ + remH) S2⟩

def Tm2.invPos (a : Tm2) : Bool × Tm2 :=
  let d0 := a.c
  let r  := a.dev
  if iLe d0 r then (false, Tm2.pt 0)
  else
    let dmin := d0 - r
    let d0sq := d0 * d0
    let d0cb := d0sq * d0
    let c   := Int.tdiv S2SQ d0
    let nl0 := -(S2SQ * a.l0); let nl1 := -(S2SQ * a.l1); let nl2 := -(S2SQ * a.l2); let nl3 := -(S2SQ * a.l3)
    let l0  := Int.tdiv nl0 d0sq; let l1 := Int.tdiv nl1 d0sq; let l2 := Int.tdiv nl2 d0sq; let l3 := Int.tdiv nl3 d0sq
    let remD2 := d0 * iabs (S2SQ - d0 * c) +
                 iabs (nl0 - d0sq * l0) + iabs (nl1 - d0sq * l1) + iabs (nl2 - d0sq * l2) + iabs (nl3 - d0sq * l3) +
                 S2SQ * a.err
    let nq00 := -(S2SQ * d0 * a.q00) + S2SQ * (a.l0 * a.l0)
    let nq01 := -(S2SQ * d0 * a.q01) + 2 * S2SQ * (a.l0 * a.l1)
    let nq02 := -(S2SQ * d0 * a.q02) + 2 * S2SQ * (a.l0 * a.l2)
    let nq03 := -(S2SQ * d0 * a.q03) + 2 * S2SQ * (a.l0 * a.l3)
    let nq11 := -(S2SQ * d0 * a.q11) + S2SQ * (a.l1 * a.l1)
    let nq12 := -(S2SQ * d0 * a.q12) + 2 * S2SQ * (a.l1 * a.l2)
    let nq13 := -(S2SQ * d0 * a.q13) + 2 * S2SQ * (a.l1 * a.l3)
    let nq22 := -(S2SQ * d0 * a.q22) + S2SQ * (a.l2 * a.l2)
    let nq23 := -(S2SQ * d0 * a.q23) + 2 * S2SQ * (a.l2 * a.l3)
    let nq33 := -(S2SQ * d0 * a.q33) + S2SQ * (a.l3 * a.l3)
    let q00 := Int.tdiv nq00 d0cb; let q01 := Int.tdiv nq01 d0cb; let q02 := Int.tdiv nq02 d0cb; let q03 := Int.tdiv nq03 d0cb
    let q11 := Int.tdiv nq11 d0cb; let q12 := Int.tdiv nq12 d0cb; let q13 := Int.tdiv nq13 d0cb
    let q22 := Int.tdiv nq22 d0cb; let q23 := Int.tdiv nq23 d0cb; let q33 := Int.tdiv nq33 d0cb
    let remQ := iabs (nq00 - d0cb * q00) + iabs (nq01 - d0cb * q01) + iabs (nq02 - d0cb * q02) + iabs (nq03 - d0cb * q03) +
                iabs (nq11 - d0cb * q11) + iabs (nq12 - d0cb * q12) + iabs (nq13 - d0cb * q13) +
                iabs (nq22 - d0cb * q22) + iabs (nq23 - d0cb * q23) + iabs (nq33 - d0cb * q33)
    let l1n := a.l1Norm
    let qe  := a.q1Norm + a.err
    let remD3 := remQ + S2SQ * (2 * l1n * qe + qe * qe)
    let err := safeDivCeil remD2 d0sq + safeDivCeil remD3 d0cb + safeDivCeil (S2SQ * r * r * r) (d0cb * dmin)
    (true, ⟨c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, err⟩)

/-- Exact integer lower bound for the 1D quadratic `li * u + qi * u^2` over `u ∈ [-1, 1]`. -/
def diagMin (li qi : Int) : Int :=
  if iLt 0 qi && iLe (iabs li) (2 * qi) then -(safeDivCeil (li * li) (4 * qi))
  else qi - iabs li

/-- Separable quadratic lower bound on `Tm2` over `u ∈ [-1, 1]^4` (scaled by `S2`). -/
def Tm2.loSep (a : Tm2) : Int :=
  a.c - a.err +
  diagMin a.l0 a.q00 + diagMin a.l1 a.q11 + diagMin a.l2 a.q22 + diagMin a.l3 a.q33 -
  iabs a.q01 - iabs a.q02 - iabs a.q03 - iabs a.q12 - iabs a.q13 - iabs a.q23

/-! ### `Tm2` Exact Evaluation & Enclosure Invariant (`Enc2`) -/

def evalLin4 (ctx : NoiseCtx) (l0 l1 l2 l3 : Int) : Z :=
  zAdd (zMul (toZ l0) ctx.t0)
    (zAdd (zMul (toZ l1) ctx.t1)
      (zAdd (zMul (toZ l2) ctx.t2) (zMul (toZ l3) ctx.t3)))

def evalQuad10 (ctx : NoiseCtx) (q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 : Int) : Z :=
  zAdd (zMul (toZ q00) (zMul ctx.t0 ctx.t0))
    (zAdd (zMul (toZ q01) (zMul ctx.t0 ctx.t1))
      (zAdd (zMul (toZ q02) (zMul ctx.t0 ctx.t2))
        (zAdd (zMul (toZ q03) (zMul ctx.t0 ctx.t3))
          (zAdd (zMul (toZ q11) (zMul ctx.t1 ctx.t1))
            (zAdd (zMul (toZ q12) (zMul ctx.t1 ctx.t2))
              (zAdd (zMul (toZ q13) (zMul ctx.t1 ctx.t3))
                (zAdd (zMul (toZ q22) (zMul ctx.t2 ctx.t2))
                  (zAdd (zMul (toZ q23) (zMul ctx.t2 ctx.t3))
                        (zMul (toZ q33) (zMul ctx.t3 ctx.t3))))))))))

def Tm2.evalLinPart (ctx : NoiseCtx) (a : Tm2) : Z :=
  evalLin4 ctx a.l0 a.l1 a.l2 a.l3

def Tm2.evalQuadPart (ctx : NoiseCtx) (a : Tm2) : Z :=
  evalQuad10 ctx a.q00 a.q01 a.q02 a.q03 a.q11 a.q12 a.q13 a.q22 a.q23 a.q33

def Tm2.eval (ctx : NoiseCtx) (a : Tm2) : Z :=
  zAdd (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.c))
    (zAdd (zMul (zOfNat ctx.M) (a.evalLinPart ctx)) (a.evalQuadPart ctx))

/-- Core 2nd-Order Taylor Model Enclosure Invariant (pure `Z`, 0 axioms):
    `a` encloses `vNum / vDen` (`0 < vDen`) under `ctx` iff `0 ≤ a.err` and
    `|S2 * M^2 * vNum - vDen * a.eval ctx| ≤ vDen * M^2 * a.err`. -/
def Enc2 (ctx : NoiseCtx) (a : Tm2) (vNum vDen : Z) : Prop :=
  zLt (0, 0) vDen ∧
  zLe (0, 0) (toZ a.err) ∧
  zAbsLe
    (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) vNum) (zMul vDen (a.eval ctx)))
    (zMul vDen (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.err)))

/-! ### Reusable `Z` Helpers for `Tm2` Proofs -/

private theorem zMul_swap4 (u1 u2 v1 v2 : Z) :
    zEq (zMul (zMul u1 u2) (zMul v1 v2)) (zMul (zMul u1 v1) (zMul u2 v2)) :=
  zEq_trans (zMul_assoc u1 u2 (zMul v1 v2))
    (zEq_trans (zMul_congr (zEq_refl u1) (zMul_swap_mid u2 v1 v2))
      (zEq_symm (zMul_assoc u1 v1 (zMul u2 v2))))

private theorem zEq_sub_add_cancel_r (a b : Z) : zEq (zSub (zAdd a b) b) a :=
  zEq_trans (zSub_congr (zAdd_comm a b) (zEq_refl b)) (zSub_add_cancel_l b a)

private theorem zAbsLe_neg {x b : Z} (h : zAbsLe x b) : zAbsLe (zNeg x) b :=
  ⟨zLe_neg h.2, zLe_congr (zEq_refl _) (zNeg_neg b) (zLe_neg h.1)⟩

private theorem zEq_sub_of_add {u v w : Z} (h : zEq (zAdd u v) w) : zEq u (zSub w v) :=
  zEq_trans (zEq_symm (zEq_sub_add_cancel_r u v)) (zSub_congr h (zEq_refl v))

private theorem zLe_of_iLt_bool (a b : Int) (h : iLt a b = true) : zLt (toZ a) (toZ b) :=
  zLt_of_iLt a b h

private theorem toZ_sum4_2 (a b c d : Int) :
    zEq (toZ (a + b + c + d)) (zAdd (toZ a) (zAdd (toZ b) (zAdd (toZ c) (toZ d)))) :=
  zEq_trans (toZ_add (a + b + c) d)
    (zEq_trans (zAdd_congr (zEq_trans (toZ_add (a + b) c) (zAdd_congr (toZ_add a b) (zEq_refl _))) (zEq_refl _))
      (zEq_trans (zAdd_congr (zAdd_assoc _ _ _) (zEq_refl _))
        (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _)))))

private theorem toZ_sum5_2 (a b c d e : Int) :
    zEq (toZ (a + b + c + d + e)) (zAdd (toZ a) (zAdd (toZ b) (zAdd (toZ c) (zAdd (toZ d) (toZ e))))) :=
  zEq_trans (toZ_add _ e)
    (zEq_trans (zAdd_congr (toZ_sum4_2 a b c d) (zEq_refl _))
      (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))))

private theorem toZ_sum10_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) :
    zEq (toZ (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9))
        (zAdd (toZ a0) (zAdd (toZ a1) (zAdd (toZ a2) (zAdd (toZ a3) (zAdd (toZ a4)
          (zAdd (toZ a5) (zAdd (toZ a6) (zAdd (toZ a7) (zAdd (toZ a8) (toZ a9)))))))))) := by
  have hstep (s x : Int) : zEq (toZ (s + x)) (zAdd (toZ s) (toZ x)) := toZ_add s x
  have push (u v w : Z) : zEq (zAdd (zAdd u v) w) (zAdd u (zAdd v w)) := zAdd_assoc u v w
  -- Right-associate step by step from 5 + 5!
  have h5 := toZ_sum5_2 a0 a1 a2 a3 a4
  have h6 : zEq (toZ (a0 + a1 + a2 + a3 + a4 + a5))
      (zAdd (toZ a0) (zAdd (toZ a1) (zAdd (toZ a2) (zAdd (toZ a3) (zAdd (toZ a4) (toZ a5)))))) :=
    zEq_trans (hstep _ a5) (zEq_trans (zAdd_congr h5 (zEq_refl _))
      (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (push _ _ _))))))))
  have h7 : zEq (toZ (a0 + a1 + a2 + a3 + a4 + a5 + a6))
      (zAdd (toZ a0) (zAdd (toZ a1) (zAdd (toZ a2) (zAdd (toZ a3) (zAdd (toZ a4) (zAdd (toZ a5) (toZ a6))))))) :=
    zEq_trans (hstep _ a6) (zEq_trans (zAdd_congr h6 (zEq_refl _))
      (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (push _ _ _))))))))))
  have h8 : zEq (toZ (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7))
      (zAdd (toZ a0) (zAdd (toZ a1) (zAdd (toZ a2) (zAdd (toZ a3) (zAdd (toZ a4) (zAdd (toZ a5) (zAdd (toZ a6) (toZ a7)))))))) :=
    zEq_trans (hstep _ a7) (zEq_trans (zAdd_congr h7 (zEq_refl _))
      (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
          (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (push _ _ _))))))))))))
  have h9 : zEq (toZ (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8))
      (zAdd (toZ a0) (zAdd (toZ a1) (zAdd (toZ a2) (zAdd (toZ a3) (zAdd (toZ a4) (zAdd (toZ a5) (zAdd (toZ a6) (zAdd (toZ a7) (toZ a8))))))))) :=
    zEq_trans (hstep _ a8) (zEq_trans (zAdd_congr h8 (zEq_refl _))
      (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
          (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (push _ _ _))))))))))))))
  exact zEq_trans (hstep _ a9) (zEq_trans (zAdd_congr h9 (zEq_refl _))
    (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
      (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
        (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _)
          (zEq_trans (push _ _ _) (zAdd_congr (zEq_refl _) (push _ _ _))))))))))))))))

private theorem evalLin4_bound (ctx : NoiseCtx) (l0 l1 l2 l3 : Int) :
    zAbsLe (evalLin4 ctx l0 l1 l2 l3)
           (zMul (zOfNat ctx.M) (toZ (iabs l0 + iabs l1 + iabs l2 + iabs l3))) := by
  have b0 := zAbsLe_mul (zAbsLe_iabs l0) ctx.ht0
  have b1 := zAbsLe_mul (zAbsLe_iabs l1) ctx.ht1
  have b2 := zAbsLe_mul (zAbsLe_iabs l2) ctx.ht2
  have b3 := zAbsLe_mul (zAbsLe_iabs l3) ctx.ht3
  have bsum := zAbsLe_add b0 (zAbsLe_add b1 (zAbsLe_add b2 b3))
  refine zAbsLe_congr (zEq_refl _) ?_ bsum
  refine zEq_trans (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zAdd_congr (zMul_comm _ _) (zMul_comm _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat ctx.M) _ _))) ?_
  exact zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (toZ_sum4_2 _ _ _ _)))

private theorem evalQuad10_bound (ctx : NoiseCtx) (q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 : Int) :
    zAbsLe (evalQuad10 ctx q00 q01 q02 q03 q11 q12 q13 q22 q23 q33)
           (zMul (zOfNat (ctx.M * ctx.M))
             (toZ (iabs q00 + iabs q01 + iabs q02 + iabs q03 + iabs q11 +
                   iabs q12 + iabs q13 + iabs q22 + iabs q23 + iabs q33))) := by
  have m2eq : zEq (zMul (zOfNat ctx.M) (zOfNat ctx.M)) (zOfNat (ctx.M * ctx.M)) := zMul_ofNat ctx.M ctx.M
  have qt (q : Int) (ti tj : Z) (hi : zAbsLe ti (zOfNat ctx.M)) (hj : zAbsLe tj (zOfNat ctx.M)) :
      zAbsLe (zMul (toZ q) (zMul ti tj)) (zMul (zOfNat (ctx.M * ctx.M)) (toZ (iabs q))) :=
    zAbsLe_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) m2eq) (zMul_comm _ _))
      (zAbsLe_mul (zAbsLe_iabs q) (zAbsLe_mul hi hj))
  have b00 := qt q00 ctx.t0 ctx.t0 ctx.ht0 ctx.ht0
  have b01 := qt q01 ctx.t0 ctx.t1 ctx.ht0 ctx.ht1
  have b02 := qt q02 ctx.t0 ctx.t2 ctx.ht0 ctx.ht2
  have b03 := qt q03 ctx.t0 ctx.t3 ctx.ht0 ctx.ht3
  have b11 := qt q11 ctx.t1 ctx.t1 ctx.ht1 ctx.ht1
  have b12 := qt q12 ctx.t1 ctx.t2 ctx.ht1 ctx.ht2
  have b13 := qt q13 ctx.t1 ctx.t3 ctx.ht1 ctx.ht3
  have b22 := qt q22 ctx.t2 ctx.t2 ctx.ht2 ctx.ht2
  have b23 := qt q23 ctx.t2 ctx.t3 ctx.ht2 ctx.ht3
  have b33 := qt q33 ctx.t3 ctx.t3 ctx.ht3 ctx.ht3
  have bsum := zAbsLe_add b00 (zAbsLe_add b01 (zAbsLe_add b02 (zAbsLe_add b03
    (zAbsLe_add b11 (zAbsLe_add b12 (zAbsLe_add b13 (zAbsLe_add b22 (zAbsLe_add b23 b33))))))))
  refine zAbsLe_congr (zEq_refl _) ?_ bsum
  let m2 := zOfNat (ctx.M * ctx.M)
  have f (u v : Z) : zEq (zAdd (zMul m2 u) (zMul m2 v)) (zMul m2 (zAdd u v)) := zEq_symm (zMul_add m2 u v)
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (f _ _)))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (f _ _)) ?_
  exact zEq_trans (f _ _) (zMul_congr (zEq_refl _) (zEq_symm (toZ_sum10_2 _ _ _ _ _ _ _ _ _ _)))

private theorem evalLin4_add (ctx : NoiseCtx) (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    zEq (evalLin4 ctx (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3))
        (zAdd (evalLin4 ctx a0 a1 a2 a3) (evalLin4 ctx b0 b1 b2 b3)) := by
  dsimp [evalLin4]
  have t (x y : Int) (v : Z) : zEq (zMul (toZ (x + y)) v) (zAdd (zMul (toZ x) v) (zMul (toZ y) v)) :=
    zEq_trans (zMul_congr (toZ_add x y) (zEq_refl v)) (zAdd_mul _ _ v)
  refine zEq_trans (zAdd_congr (t a0 b0 ctx.t0) (zAdd_congr (t a1 b1 ctx.t1) (zAdd_congr (t a2 b2 ctx.t2) (t a3 b3 ctx.t3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)) (zAdd_swap4 _ _ _ _)

private theorem evalLin4_sub (ctx : NoiseCtx) (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    zEq (evalLin4 ctx (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3))
        (zSub (evalLin4 ctx a0 a1 a2 a3) (evalLin4 ctx b0 b1 b2 b3)) := by
  dsimp [evalLin4]
  have t (x y : Int) (v : Z) : zEq (zMul (toZ (x - y)) v) (zSub (zMul (toZ x) v) (zMul (toZ y) v)) :=
    zEq_trans (zMul_congr (toZ_sub x y) (zEq_refl v)) (zSub_mul _ _ v)
  refine zEq_trans (zAdd_congr (t a0 b0 ctx.t0) (zAdd_congr (t a1 b1 ctx.t1) (zAdd_congr (t a2 b2 ctx.t2) (t a3 b3 ctx.t3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _)) (zEq_add_sub_sub _ _ _ _)

private theorem evalLin4_scale (ctx : NoiseCtx) (k l0 l1 l2 l3 : Int) :
    zEq (evalLin4 ctx (l0 * k) (l1 * k) (l2 * k) (l3 * k))
        (zMul (toZ k) (evalLin4 ctx l0 l1 l2 l3)) := by
  dsimp [evalLin4]
  have t (x : Int) (v : Z) : zEq (zMul (toZ (x * k)) v) (zMul (toZ k) (zMul (toZ x) v)) :=
    zEq_trans (zMul_congr (zEq_trans (toZ_mul x k) (zMul_comm _ _)) (zEq_refl v)) (zMul_assoc (toZ k) (toZ x) v)
  refine zEq_trans (zAdd_congr (t l0 ctx.t0) (zAdd_congr (t l1 ctx.t1) (zAdd_congr (t l2 ctx.t2) (t l3 ctx.t3)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))) (zEq_symm (zMul_add (toZ k) _ _))

private theorem evalQuad10_add (ctx : NoiseCtx)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Int) :
    zEq (evalQuad10 ctx (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) (a9 + b9))
        (zAdd (evalQuad10 ctx a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (evalQuad10 ctx b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) := by
  dsimp [evalQuad10]
  have t (x y : Int) (v : Z) : zEq (zMul (toZ (x + y)) v) (zAdd (zMul (toZ x) v) (zMul (toZ y) v)) :=
    zEq_trans (zMul_congr (toZ_add x y) (zEq_refl v)) (zAdd_mul _ _ v)
  refine zEq_trans (zAdd_congr (t a0 b0 _) (zAdd_congr (t a1 b1 _) (zAdd_congr (t a2 b2 _) (zAdd_congr (t a3 b3 _)
    (zAdd_congr (t a4 b4 _) (zAdd_congr (t a5 b5 _) (zAdd_congr (t a6 b6 _) (zAdd_congr (t a7 b7 _)
      (zAdd_congr (t a8 b8 _) (t a9 b9 _)))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_swap4 _ _ _ _)) (zAdd_swap4 _ _ _ _)

private theorem evalQuad10_sub (ctx : NoiseCtx)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Int) :
    zEq (evalQuad10 ctx (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) (a5 - b5) (a6 - b6) (a7 - b7) (a8 - b8) (a9 - b9))
        (zSub (evalQuad10 ctx a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (evalQuad10 ctx b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) := by
  dsimp [evalQuad10]
  have t (x y : Int) (v : Z) : zEq (zMul (toZ (x - y)) v) (zSub (zMul (toZ x) v) (zMul (toZ y) v)) :=
    zEq_trans (zMul_congr (toZ_sub x y) (zEq_refl v)) (zSub_mul _ _ v)
  refine zEq_trans (zAdd_congr (t a0 b0 _) (zAdd_congr (t a1 b1 _) (zAdd_congr (t a2 b2 _) (zAdd_congr (t a3 b3 _)
    (zAdd_congr (t a4 b4 _) (zAdd_congr (t a5 b5 _) (zAdd_congr (t a6 b6 _) (zAdd_congr (t a7 b7 _)
      (zAdd_congr (t a8 b8 _) (t a9 b9 _)))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _)))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _)))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_add_sub_sub _ _ _ _)) (zEq_add_sub_sub _ _ _ _)

private theorem evalQuad10_scale (ctx : NoiseCtx) (k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) :
    zEq (evalQuad10 ctx (a0 * k) (a1 * k) (a2 * k) (a3 * k) (a4 * k) (a5 * k) (a6 * k) (a7 * k) (a8 * k) (a9 * k))
        (zMul (toZ k) (evalQuad10 ctx a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  dsimp [evalQuad10]
  have t (x : Int) (v : Z) : zEq (zMul (toZ (x * k)) v) (zMul (toZ k) (zMul (toZ x) v)) :=
    zEq_trans (zMul_congr (zEq_trans (toZ_mul x k) (zMul_comm _ _)) (zEq_refl v)) (zMul_assoc (toZ k) (toZ x) v)
  have f (u v : Z) : zEq (zAdd (zMul (toZ k) u) (zMul (toZ k) v)) (zMul (toZ k) (zAdd u v)) := zEq_symm (zMul_add (toZ k) u v)
  refine zEq_trans (zAdd_congr (t a0 _) (zAdd_congr (t a1 _) (zAdd_congr (t a2 _) (zAdd_congr (t a3 _)
    (zAdd_congr (t a4 _) (zAdd_congr (t a5 _) (zAdd_congr (t a6 _) (zAdd_congr (t a7 _)
      (zAdd_congr (t a8 _) (t a9 _)))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (f _ _)))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))) ?_
  exact zEq_trans (zAdd_congr (zEq_refl _) (f _ _)) (f _ _)

private theorem evalQuad10_scale_l (ctx : NoiseCtx) (k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) :
    zEq (evalQuad10 ctx (k * a0) (k * a1) (k * a2) (k * a3) (k * a4) (k * a5) (k * a6) (k * a7) (k * a8) (k * a9))
        (zMul (toZ k) (evalQuad10 ctx a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  dsimp [evalQuad10]
  have t (x : Int) (v : Z) : zEq (zMul (toZ (k * x)) v) (zMul (toZ k) (zMul (toZ x) v)) :=
    zEq_trans (zMul_congr (toZ_mul k x) (zEq_refl v)) (zMul_assoc (toZ k) (toZ x) v)
  have f (u v : Z) : zEq (zAdd (zMul (toZ k) u) (zMul (toZ k) v)) (zMul (toZ k) (zAdd u v)) := zEq_symm (zMul_add (toZ k) u v)
  refine zEq_trans (zAdd_congr (t a0 _) (zAdd_congr (t a1 _) (zAdd_congr (t a2 _) (zAdd_congr (t a3 _)
    (zAdd_congr (t a4 _) (zAdd_congr (t a5 _) (zAdd_congr (t a6 _) (zAdd_congr (t a7 _)
      (zAdd_congr (t a8 _) (t a9 _)))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _)
    (zAdd_congr (zEq_refl _) (f _ _)))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _)))) ?_
  refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (f _ _))) ?_
  exact zEq_trans (zAdd_congr (zEq_refl _) (f _ _)) (f _ _)

private theorem evalLin4_mul_evalLin4 (ctx : NoiseCtx) (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    zEq (zMul (evalLin4 ctx a0 a1 a2 a3) (evalLin4 ctx b0 b1 b2 b3))
        (evalQuad10 ctx
          (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a2 * b0) (a0 * b3 + a3 * b0)
          (a1 * b1) (a1 * b2 + a2 * b1) (a1 * b3 + a3 * b1)
          (a2 * b2) (a2 * b3 + a3 * b2) (a3 * b3)) := by
  -- Expand `(A0+A1+A2+A3)*(B0+B1+B2+B3)` into 10 grouped quadratic monomials!
  let A0 := zMul (toZ a0) ctx.t0; let A1 := zMul (toZ a1) ctx.t1
  let A2 := zMul (toZ a2) ctx.t2; let A3 := zMul (toZ a3) ctx.t3
  let B0 := zMul (toZ b0) ctx.t0; let B1 := zMul (toZ b1) ctx.t1
  let B2 := zMul (toZ b2) ctx.t2; let B3 := zMul (toZ b3) ctx.t3
  have hdiag (a b : Int) (t : Z) : zEq (zMul (zMul (toZ a) t) (zMul (toZ b) t)) (zMul (toZ (a * b)) (zMul t t)) :=
    zEq_trans (zMul_swap4 (toZ a) t (toZ b) t) (zMul_congr (zEq_symm (toZ_mul a b)) (zEq_refl _))
  have hoff (ai aj bi bj : Int) (ti tj : Z) :
      zEq (zAdd (zMul (zMul (toZ ai) ti) (zMul (toZ bj) tj)) (zMul (zMul (toZ aj) tj) (zMul (toZ bi) ti)))
          (zMul (toZ (ai * bj + aj * bi)) (zMul ti tj)) := by
    have e1 : zEq (zMul (zMul (toZ ai) ti) (zMul (toZ bj) tj)) (zMul (toZ (ai * bj)) (zMul ti tj)) :=
      zEq_trans (zMul_swap4 (toZ ai) ti (toZ bj) tj) (zMul_congr (zEq_symm (toZ_mul ai bj)) (zEq_refl _))
    have e2 : zEq (zMul (zMul (toZ aj) tj) (zMul (toZ bi) ti)) (zMul (toZ (aj * bi)) (zMul ti tj)) :=
      zEq_trans (zMul_swap4 (toZ aj) tj (toZ bi) ti) (zMul_congr (zEq_symm (toZ_mul aj bi)) (zMul_comm tj ti))
    exact zEq_trans (zAdd_congr e1 e2) (zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr (zEq_symm (toZ_add _ _)) (zEq_refl _)))
  -- Row expansion:
  have hexp (u : Z) : zEq (zMul u (zAdd B0 (zAdd B1 (zAdd B2 B3))))
      (zAdd (zMul u B0) (zAdd (zMul u B1) (zAdd (zMul u B2) (zMul u B3)))) :=
    zEq_trans (zMul_add u _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zMul_add u _ _) (zAdd_congr (zEq_refl _) (zMul_add u _ _))))
  have hrows : zEq (zMul (zAdd A0 (zAdd A1 (zAdd A2 A3))) (zAdd B0 (zAdd B1 (zAdd B2 B3))))
      (zAdd (zAdd (zMul A0 B0) (zAdd (zMul A0 B1) (zAdd (zMul A0 B2) (zMul A0 B3))))
        (zAdd (zAdd (zMul A1 B0) (zAdd (zMul A1 B1) (zAdd (zMul A1 B2) (zMul A1 B3))))
          (zAdd (zAdd (zMul A2 B0) (zAdd (zMul A2 B1) (zAdd (zMul A2 B2) (zMul A2 B3))))
                (zAdd (zMul A3 B0) (zAdd (zMul A3 B1) (zAdd (zMul A3 B2) (zMul A3 B3))))))) :=
    zEq_trans (zAdd_mul A0 _ _) (zAdd_congr (hexp A0)
      (zEq_trans (zAdd_mul A1 _ _) (zAdd_congr (hexp A1)
        (zEq_trans (zAdd_mul A2 A3 _) (zAdd_congr (hexp A2) (hexp A3))))))
  -- Pull off row 0 + col 0, then row 1 + col 1, then row 2 + col 2, then (3,3)!
  -- First combine (row 2 + row 3): (A2B0+A2B1+A2B2+A2B3) + (A3B0+A3B1+A3B2+A3B3)
  -- = A2B0 + A3B0 + A2B1 + A3B1 + A2B2 + (A2B3 + A3B2) + A3B3
  have hr23 : zEq (zAdd (zAdd (zMul A2 B0) (zAdd (zMul A2 B1) (zAdd (zMul A2 B2) (zMul A2 B3))))
                        (zAdd (zMul A3 B0) (zAdd (zMul A3 B1) (zAdd (zMul A3 B2) (zMul A3 B3)))))
                  (zAdd (zMul A2 B0) (zAdd (zMul A3 B0) (zAdd (zMul A2 B1) (zAdd (zMul A3 B1)
                    (zAdd (zMul A2 B2) (zAdd (zAdd (zMul A2 B3) (zMul A3 B2)) (zMul A3 B3))))))) := by
    refine zEq_trans (zAdd_swap4 _ _ _ _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) ?_)))
    refine zEq_trans (zAdd_swap4 _ _ _ _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) ?_)))
    exact zEq_trans (zAdd_swap4 _ _ _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_refl _))
      (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zEq_symm (zAdd_assoc _ _ _)) (zAdd_congr (zAdd_comm _ _) (zEq_refl _))))))
  -- Combine row 1 + hr23:
  -- = A1B0 + A2B0 + A3B0 + A1B1 + (A1B2+A2B1) + (A1B3+A3B1) + A2B2 + (A2B3+A3B2) + A3B3
  have hr123 : zEq (zAdd (zAdd (zMul A1 B0) (zAdd (zMul A1 B1) (zAdd (zMul A1 B2) (zMul A1 B3))))
                         (zAdd (zMul A2 B0) (zAdd (zMul A3 B0) (zAdd (zMul A2 B1) (zAdd (zMul A3 B1)
                           (zAdd (zMul A2 B2) (zAdd (zAdd (zMul A2 B3) (zMul A3 B2)) (zMul A3 B3))))))))
                   (zAdd (zMul A1 B0) (zAdd (zMul A2 B0) (zAdd (zMul A3 B0)
                     (zAdd (zMul A1 B1) (zAdd (zAdd (zMul A1 B2) (zMul A2 B1)) (zAdd (zAdd (zMul A1 B3) (zMul A3 B1))
                       (zAdd (zMul A2 B2) (zAdd (zAdd (zMul A2 B3) (zMul A3 B2)) (zMul A3 B3))))))))) := by
    refine zEq_trans (zAdd_assoc (zMul A1 B0) _ _) (zAdd_congr (zEq_refl _) ?_)
    -- swap (A1B1 + (A1B2 + A1B3)) with (A2B0 + (A3B0 + ...))
    refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc (zMul A2 B0) _ _) (zAdd_congr (zEq_refl _) ?_))
    refine zEq_trans (zAdd_assoc (zMul A3 B0) _ _) (zAdd_congr (zEq_refl _) ?_)
    refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc (zMul A1 B1) _ _) (zAdd_congr (zEq_refl _) ?_))
    -- now (A1B2 + A1B3) + (A2B1 + (A3B1 + tail))
    refine zEq_trans (zAdd_swap4 (zMul A1 B2) (zMul A1 B3) (zMul A2 B1) _) (zAdd_congr (zEq_refl _) ?_)
    exact zEq_trans (zEq_symm (zAdd_assoc (zMul A1 B3) (zMul A3 B1) _)) (zEq_refl _)
  -- Combine row 0 + hr123:
  have hr0123 : zEq (zAdd (zAdd (zMul A0 B0) (zAdd (zMul A0 B1) (zAdd (zMul A0 B2) (zMul A0 B3))))
                          (zAdd (zMul A1 B0) (zAdd (zMul A2 B0) (zAdd (zMul A3 B0)
                            (zAdd (zMul A1 B1) (zAdd (zAdd (zMul A1 B2) (zMul A2 B1)) (zAdd (zAdd (zMul A1 B3) (zMul A3 B1))
                              (zAdd (zMul A2 B2) (zAdd (zAdd (zMul A2 B3) (zMul A3 B2)) (zMul A3 B3))))))))))
                    (zAdd (zMul A0 B0) (zAdd (zAdd (zMul A0 B1) (zMul A1 B0))
                      (zAdd (zAdd (zMul A0 B2) (zMul A2 B0)) (zAdd (zAdd (zMul A0 B3) (zMul A3 B0))
                        (zAdd (zMul A1 B1) (zAdd (zAdd (zMul A1 B2) (zMul A2 B1)) (zAdd (zAdd (zMul A1 B3) (zMul A3 B1))
                          (zAdd (zMul A2 B2) (zAdd (zAdd (zMul A2 B3) (zMul A3 B2)) (zMul A3 B3)))))))))) := by
    refine zEq_trans (zAdd_assoc (zMul A0 B0) _ _) (zAdd_congr (zEq_refl _) ?_)
    refine zEq_trans (zAdd_swap4 (zMul A0 B1) _ (zMul A1 B0) _) (zAdd_congr (zEq_refl _) ?_)
    refine zEq_trans (zAdd_swap4 (zMul A0 B2) (zMul A0 B3) (zMul A2 B0) _) (zAdd_congr (zEq_refl _) ?_)
    exact zEq_symm (zAdd_assoc (zMul A0 B3) (zMul A3 B0) _)
  refine zEq_trans hrows (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) hr23) hr123)) (zEq_trans hr0123 ?_))
  exact zAdd_congr (hdiag a0 b0 ctx.t0) (zAdd_congr (hoff a0 a1 b0 b1 ctx.t0 ctx.t1)
    (zAdd_congr (hoff a0 a2 b0 b2 ctx.t0 ctx.t2) (zAdd_congr (hoff a0 a3 b0 b3 ctx.t0 ctx.t3)
      (zAdd_congr (hdiag a1 b1 ctx.t1) (zAdd_congr (hoff a1 a2 b1 b2 ctx.t1 ctx.t2)
        (zAdd_congr (hoff a1 a3 b1 b3 ctx.t1 ctx.t3) (zAdd_congr (hdiag a2 b2 ctx.t2)
          (zAdd_congr (hoff a2 a3 b2 b3 ctx.t2 ctx.t3) (hdiag a3 b3 ctx.t3)))))))))

private theorem evalLin4_sq (ctx : NoiseCtx) (a0 a1 a2 a3 : Int) :
    zEq (zMul (evalLin4 ctx a0 a1 a2 a3) (evalLin4 ctx a0 a1 a2 a3))
        (evalQuad10 ctx
          (a0 * a0) (2 * (a0 * a1)) (2 * (a0 * a2)) (2 * (a0 * a3))
          (a1 * a1) (2 * (a1 * a2)) (2 * (a1 * a3))
          (a2 * a2) (2 * (a2 * a3)) (a3 * a3)) := by
  refine zEq_trans (evalLin4_mul_evalLin4 ctx a0 a1 a2 a3 a0 a1 a2 a3) ?_
  have h2 (x y : Int) (v : Z) : zEq (zMul (toZ (x * y + y * x)) v) (zMul (toZ (2 * (x * y))) v) := by
    refine zMul_congr ?_ (zEq_refl v)
    have hxy : zEq (toZ (x * y + y * x)) (zAdd (zMul (toZ x) (toZ y)) (zMul (toZ x) (toZ y))) :=
      zEq_trans (toZ_add _ _) (zAdd_congr (toZ_mul x y) (zEq_trans (toZ_mul y x) (zMul_comm _ _)))
    refine zEq_trans hxy (zEq_trans ?_ (zEq_symm (zEq_trans (toZ_mul 2 (x * y)) (zMul_congr (zEq_refl _) (toZ_mul x y)))))
    exact zEq_trans (zAdd_congr (zEq_symm (zMul_one_l _)) (zEq_symm (zMul_one_l _))) (zEq_symm (zAdd_mul (1, 0) (1, 0) _))
  exact zAdd_congr (zEq_refl _) (zAdd_congr (h2 a0 a1 _) (zAdd_congr (h2 a0 a2 _) (zAdd_congr (h2 a0 a3 _)
    (zAdd_congr (zEq_refl _) (zAdd_congr (h2 a1 a2 _) (zAdd_congr (h2 a1 a3 _)
      (zAdd_congr (zEq_refl _) (zAdd_congr (h2 a2 a3 _) (zEq_refl _)))))))))

/-! ### `Enc2` Core Soundness Theorems (`pt`, `var`, `add`, `sub`, `scaleInt`, `divPos`, `mul`, `invPos`, `loSep`) -/

private theorem enc2_congr {ctx : NoiseCtx} {a : Tm2} {n1 n2 d1 d2 : Z}
    (hn : zEq n1 n2) (hd : zEq d1 d2) (h : Enc2 ctx a n1 d1) : Enc2 ctx a n2 d2 :=
  ⟨zLt_congr (zEq_refl _) hd h.1, h.2.1,
   zAbsLe_congr
     (zSub_congr (zMul_congr (zEq_refl _) hn) (zMul_congr hd (zEq_refl _)))
     (zMul_congr hd (zEq_refl _)) h.2.2⟩

private theorem enc2_scale_rat {ctx : NoiseCtx} {a : Tm2} {n d k : Z}
    (hk : zLt (0, 0) k) (h : Enc2 ctx a n d) : Enc2 ctx a (zMul k n) (zMul k d) := by
  refine ⟨zMul_pos_pos hk h.1, h.2.1, ?_⟩
  let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
  have h1 := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hk)) h.2.2
  refine zAbsLe_congr ?_ (zEq_symm (zMul_assoc k d _)) h1
  exact zEq_trans (zMul_sub k (zMul sm2 n) (zMul d (a.eval ctx)))
    (zSub_congr (zMul_swap_mid k sm2 n) (zEq_symm (zMul_assoc k d (a.eval ctx))))

private theorem enc2_pt (ctx : NoiseCtx) (v : Int) :
    Enc2 ctx (Tm2.pt v) (toZ v) (zOfNat S2_nat) := by
  refine ⟨zLt_ofNat_pos (by decide : 0 < S2_nat), zLe_refl (0, 0), ?_⟩
  have hz0 (u : Z) : zEq (zMul (toZ 0) u) (0, 0) := zMul_zero_l u
  have hlin0 : zEq ((Tm2.pt v).evalLinPart ctx) (0, 0) :=
    zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
  have hq0 : zEq ((Tm2.pt v).evalQuadPart ctx) (0, 0) :=
    zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _)
      (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _)
        (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)))
          (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
  have hev : zEq ((Tm2.pt v).eval ctx) (zMul (zOfNat (ctx.M * ctx.M)) (toZ v)) :=
    zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hlin0) (zMul_zero_r _)) hq0) (zAdd_zero_r _))) (zAdd_zero_r _)
  have hsub : zEq (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) (toZ v)) (zMul (zOfNat S2_nat) ((Tm2.pt v).eval ctx))) (0, 0) :=
    zEq_trans (zSub_congr (zMul_congr (zEq_symm (zMul_ofNat S2_nat _)) (zEq_refl _))
      (zEq_trans (zMul_congr (zEq_refl _) hev) (zEq_symm (zMul_assoc _ _ _)))) (zSub_self _)
  exact zAbsLe_congr (zEq_symm hsub) (zEq_symm (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_r _)) (zMul_zero_r _))) ⟨zLe_refl _, zLe_refl _⟩

private theorem enc2_p_var (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d) :
    let ctx := b.toCtx d hv hbv hin
    Enc2 ctx ⟨b.c0 * K_TM, b.r0 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (zOfNat (d.p1Num false false)) (zOfNat d.D) ∧
    Enc2 ctx ⟨b.c1 * K_TM, 0, b.r1 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (zOfNat (d.p1Num false true))  (zOfNat d.D) ∧
    Enc2 ctx ⟨b.c2 * K_TM, 0, 0, b.r2 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (zOfNat (d.p1Num true  false)) (zOfNat d.D) ∧
    Enc2 ctx ⟨b.c3 * K_TM, 0, 0, 0, b.r3 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (zOfNat (d.p1Num true  true))  (zOfNat d.D) := by
  dsimp only
  let ctx := b.toCtx d hv hbv hin
  let R0 := rPos b.r0; let R1 := rPos b.r1; let R2 := rPos b.r2; let R3 := rPos b.r3
  let K := R0 * R1 * R2 * R3
  have hDpos : zLt (0, 0) (zOfNat d.D) := zLt_ofNat_pos hv.1
  have hz0 (u : Z) : zEq (zMul (toZ 0) u) (0, 0) := zMul_zero_l u
  have hq0 : zEq (evalQuad10 ctx 0 0 0 0 0 0 0 0 0 0) (0, 0) :=
    zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _)
      (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _)
        (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)))
          (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
  have hM_eq : ctx.M = K * d.D := rfl
  have finish (a : Tm2) (p : Nat) (c : Int)
      (hlin : zEq (a.evalLinPart ctx) (zMul (toZ K_TM) (zMul (zOfNat K) (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))))))
      (hc : a.c = c * K_TM) (hq : a.evalQuadPart ctx = evalQuad10 ctx 0 0 0 0 0 0 0 0 0 0) (herr : a.err = 0) :
      Enc2 ctx a (zOfNat p) (zOfNat d.D) := by
    refine ⟨hDpos, by rw [herr]; exact zLe_refl (0, 0), ?_⟩
    have hev : zEq (a.eval ctx)
                   (zMul (zOfNat ctx.M) (zMul (toZ K_TM)
                     (zAdd (zMul (zOfNat ctx.M) (toZ c)) (zMul (zOfNat K) (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))))))) := by
      dsimp [Tm2.eval]
      rw [hc, hq]
      refine zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_symm (zMul_ofNat ctx.M ctx.M)) (zEq_trans (toZ_mul c K_TM) (zMul_comm _ _)))
        (zEq_trans (zMul_assoc (zOfNat ctx.M) (zOfNat ctx.M) _) (zMul_congr (zEq_refl _) (zMul_swap_mid (zOfNat ctx.M) (toZ K_TM) (toZ c)))))
        (zEq_trans (zAdd_congr (zMul_congr (zEq_refl _) hlin) hq0) (zAdd_zero_r _))) ?_
      exact zEq_trans (zEq_symm (zMul_add (zOfNat ctx.M) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (zMul_add (toZ K_TM) _ _)))
    have hD_ev : zEq (zMul (zOfNat d.D) (a.eval ctx)) (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) (zOfNat p)) := by
      have hDK : zEq (zMul (zOfNat d.D) (zOfNat K)) (zOfNat ctx.M) := by
        rw [hM_eq]; dsimp [zEq, zMul, zOfNat]; rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm]
      have hinner : zEq (zMul (zOfNat d.D)
                          (zAdd (zMul (zOfNat ctx.M) (toZ c)) (zMul (zOfNat K) (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))))))
                        (zMul (zOfNat ctx.M) (zOfNat (S_nat * p))) := by
        refine zEq_trans (zMul_add (zOfNat d.D) _ _) (zEq_trans (zAdd_congr (zEq_refl _)
          (zEq_trans (zEq_symm (zMul_assoc (zOfNat d.D) (zOfNat K) _))
            (zEq_trans (zMul_congr hDK (zEq_refl _))
              (zEq_trans (zMul_sub (zOfNat ctx.M) _ _) (zSub_congr (zEq_refl _)
                (zEq_trans (zMul_comm (zOfNat ctx.M) _) (zEq_trans (zMul_assoc (toZ c) (zOfNat d.D) (zOfNat ctx.M))
                  (zEq_trans (zMul_comm (toZ c) _) (zMul_assoc (zOfNat d.D) (zOfNat ctx.M) (toZ c)))))))))) (zAdd_sub_cancel_l _ _))
      refine zEq_trans (zMul_congr (zEq_refl _) hev) ?_
      refine zEq_trans (zMul_swap_mid (zOfNat d.D) (zOfNat ctx.M) _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (zOfNat d.D) (toZ K_TM) _)) ?_)
      refine zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_refl _) hinner)) ?_
      have hK16 : zEq (toZ K_TM) (zOfNat K_TM_nat) := rfl
      refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr hK16 (zEq_refl _))
        (zEq_trans (zMul_swap_mid (zOfNat K_TM_nat) (zOfNat ctx.M) _) (zMul_congr (zEq_refl _) (zMul_ofNat K_TM_nat (S_nat * p)))))) ?_
      refine zEq_trans (zEq_symm (zMul_assoc (zOfNat ctx.M) (zOfNat ctx.M) _)) (zEq_trans (zMul_congr (zMul_ofNat ctx.M ctx.M) (zEq_refl _)) ?_)
      refine zEq_trans (zMul_ofNat _ _) (zEq_trans ?_ (zEq_symm (zMul_ofNat _ _)))
      have hnat : ctx.M * ctx.M * (K_TM_nat * (S_nat * p)) = S2_nat * (ctx.M * ctx.M) * p := by
        have hS2 : K_TM_nat * S_nat = S2_nat := rfl
        rw [← assoc2 K_TM_nat S_nat p, hS2, ← assoc2 (ctx.M * ctx.M) S2_nat p, Nat.mul_comm (ctx.M * ctx.M) S2_nat]
      rw [hnat]; exact zEq_refl _
    have hsub : zEq (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) (zOfNat p)) (zMul (zOfNat d.D) (a.eval ctx))) (0, 0) :=
      zEq_trans (zSub_congr (zEq_refl _) hD_ev) (zSub_self _)
    have hR0 : zEq (0, 0) (zMul (zOfNat d.D) (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.err))) := by
      rw [herr]; exact zEq_symm (zEq_trans (zMul_congr (zEq_refl _) (zMul_zero_r _)) (zMul_zero_r _))
    exact zAbsLe_congr (zEq_symm hsub) hR0 ⟨zLe_refl _, zLe_refl _⟩
  have hmulK (r : Int) (t : Z) : zEq (zMul (toZ (r * K_TM)) t) (zMul (toZ K_TM) (zMul (toZ r) t)) :=
    zEq_trans (zMul_congr (zEq_trans (toZ_mul r K_TM) (zMul_comm _ _)) (zEq_refl t)) (zMul_assoc (toZ K_TM) (toZ r) t)
  refine ⟨finish _ _ b.c0 ?_ rfl rfl rfl, finish _ _ b.c1 ?_ rfl rfl rfl, finish _ _ b.c2 ?_ rfl rfl rfl, finish _ _ b.c3 ?_ rfl rfl rfl⟩
  · dsimp [Tm2.evalLinPart, evalLin4]
    have hspec := (mkNoiseVar_spec b.r0 hbv.1 (R1 * R2 * R3) d.D _ hin.1).2
    have hK : R0 * (R1 * R2 * R3) = K := by dsimp [K]; rw [← assoc2 R0 (R1 * R2) R3, ← assoc2 R0 R1 R2]
    rw [hK] at hspec
    exact zEq_trans (zAdd_congr (zEq_trans (hmulK _ _) (zMul_congr (zEq_refl _) hspec))
      (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_r _)
  · dsimp [Tm2.evalLinPart, evalLin4]
    have hspec := (mkNoiseVar_spec b.r1 hbv.2.1 (R0 * R2 * R3) d.D _ hin.2.1).2
    have hK : R1 * (R0 * R2 * R3) = K := by dsimp [K]; rw [← assoc2 R1 (R0 * R2) R3, ← assoc2 R1 R0 R2, Nat.mul_comm R1 R0]
    rw [hK] at hspec
    exact zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (zEq_trans (hmulK _ _) (zMul_congr (zEq_refl _) hspec))
      (zEq_trans (zAdd_congr (hz0 _) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_r _))) (zAdd_zero_l _)
  · dsimp [Tm2.evalLinPart, evalLin4]
    have hspec := (mkNoiseVar_spec b.r2 hbv.2.2.1 (R0 * R1 * R3) d.D _ hin.2.2.1).2
    have hK : R2 * (R0 * R1 * R3) = K := by dsimp [K]; rw [← assoc2 R2 (R0 * R1) R3, Nat.mul_comm R2 (R0 * R1)]
    rw [hK] at hspec
    exact zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (zEq_trans (hmulK _ _) (zMul_congr (zEq_refl _) hspec)) (hz0 _)) (zAdd_zero_r _))) (zAdd_zero_l _))) (zAdd_zero_l _)
  · dsimp [Tm2.evalLinPart, evalLin4]
    have hspec := (mkNoiseVar_spec b.r3 hbv.2.2.2 (R0 * R1 * R2) d.D _ hin.2.2.2).2
    have hK : R3 * (R0 * R1 * R2) = K := by dsimp [K]; rw [Nat.mul_comm R3 (R0 * R1 * R2)]
    rw [hK] at hspec
    exact zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (zAdd_congr (hz0 _) (zEq_trans (hmulK _ _) (zMul_congr (zEq_refl _) hspec))) (zAdd_zero_l _))) (zAdd_zero_l _))) (zAdd_zero_l _)

private theorem tm2_eval_add (ctx : NoiseCtx) (a b : Tm2) :
    zEq ((a.add b).eval ctx) (zAdd (a.eval ctx) (b.eval ctx)) := by
  dsimp [Tm2.eval, Tm2.add, Tm2.evalLinPart, Tm2.evalQuadPart]
  have hc := zEq_trans (zMul_congr (zEq_refl (zOfNat (ctx.M * ctx.M))) (toZ_add a.c b.c)) (zMul_add (zOfNat (ctx.M * ctx.M)) (toZ a.c) (toZ b.c))
  have hl := zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (evalLin4_add ctx a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3)) (zMul_add (zOfNat ctx.M) _ _)
  have hq := evalQuad10_add ctx a.q00 a.q01 a.q02 a.q03 a.q11 a.q12 a.q13 a.q22 a.q23 a.q33 b.q00 b.q01 b.q02 b.q03 b.q11 b.q12 b.q13 b.q22 b.q23 b.q33
  exact zEq_trans (zAdd_congr hc (zEq_trans (zAdd_congr hl hq) (zAdd_swap4 _ _ _ _))) (zAdd_swap4 _ _ _ _)

private theorem tm2_eval_sub (ctx : NoiseCtx) (a b : Tm2) :
    zEq ((a.sub b).eval ctx) (zSub (a.eval ctx) (b.eval ctx)) := by
  dsimp [Tm2.eval, Tm2.sub, Tm2.evalLinPart, Tm2.evalQuadPart]
  have hc := zEq_trans (zMul_congr (zEq_refl (zOfNat (ctx.M * ctx.M))) (toZ_sub a.c b.c)) (zMul_sub (zOfNat (ctx.M * ctx.M)) (toZ a.c) (toZ b.c))
  have hl := zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (evalLin4_sub ctx a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3)) (zMul_sub (zOfNat ctx.M) _ _)
  have hq := evalQuad10_sub ctx a.q00 a.q01 a.q02 a.q03 a.q11 a.q12 a.q13 a.q22 a.q23 a.q33 b.q00 b.q01 b.q02 b.q03 b.q11 b.q12 b.q13 b.q22 b.q23 b.q33
  exact zEq_trans (zAdd_congr hc (zEq_trans (zAdd_congr hl hq) (zEq_add_sub_sub _ _ _ _))) (zEq_add_sub_sub _ _ _ _)

private theorem tm2_eval_scaleInt (ctx : NoiseCtx) (a : Tm2) (k : Int) :
    zEq ((a.scaleInt k).eval ctx) (zMul (toZ k) (a.eval ctx)) := by
  dsimp [Tm2.eval, Tm2.scaleInt, Tm2.evalLinPart, Tm2.evalQuadPart]
  have hc := zEq_trans (zMul_congr (zEq_refl (zOfNat (ctx.M * ctx.M))) (zEq_trans (toZ_mul a.c k) (zMul_comm _ _))) (zMul_swap_mid (zOfNat (ctx.M * ctx.M)) (toZ k) (toZ a.c))
  have hl := zEq_trans (zMul_congr (zEq_refl (zOfNat ctx.M)) (evalLin4_scale ctx k a.l0 a.l1 a.l2 a.l3)) (zMul_swap_mid (zOfNat ctx.M) (toZ k) _)
  have hq := evalQuad10_scale ctx k a.q00 a.q01 a.q02 a.q03 a.q11 a.q12 a.q13 a.q22 a.q23 a.q33
  exact zEq_trans (zAdd_congr hc (zEq_trans (zAdd_congr hl hq) (zEq_symm (zMul_add (toZ k) _ _)))) (zEq_symm (zMul_add (toZ k) _ _))

private theorem enc2_add {ctx : NoiseCtx} {a b : Tm2} {n1 n2 d : Z}
    (ha : Enc2 ctx a n1 d) (hb : Enc2 ctx b n2 d) : Enc2 ctx (a.add b) (zAdd n1 n2) d := by
  have herr : zEq (toZ (a.add b).err) (zAdd (toZ a.err) (toZ b.err)) := toZ_add a.err b.err
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr) (zLe_add ha.2.1 hb.2.1), ?_⟩
  have hsum := zAbsLe_add ha.2.2 hb.2.2
  refine zAbsLe_congr ?_ ?_ hsum
  · exact zEq_trans (zEq_add_sub_sub _ _ _ _)
      (zSub_congr (zEq_symm (zMul_add _ n1 n2))
        (zEq_trans (zEq_symm (zMul_add d _ _)) (zMul_congr (zEq_refl d) (zEq_symm (tm2_eval_add ctx a b)))))
  · exact zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm herr))))

private theorem enc2_sub {ctx : NoiseCtx} {a b : Tm2} {n1 n2 d : Z}
    (ha : Enc2 ctx a n1 d) (hb : Enc2 ctx b n2 d) : Enc2 ctx (a.sub b) (zSub n1 n2) d := by
  have herr : zEq (toZ (a.sub b).err) (zAdd (toZ a.err) (toZ b.err)) := toZ_add a.err b.err
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr) (zLe_add ha.2.1 hb.2.1), ?_⟩
  have hdiff := zAbsLe_sub ha.2.2 hb.2.2
  have hsw (u1 u2 v1 v2 : Z) : zEq (zSub (zSub u1 u2) (zSub v1 v2)) (zSub (zSub u1 v1) (zSub u2 v2)) := by
    dsimp [zEq, zSub]
    rw [Nat.add_add_add_comm u1.1 u2.2 v1.2 v2.1, Nat.add_add_add_comm u1.2 u2.1 v1.1 v2.2]
  refine zAbsLe_congr ?_ ?_ hdiff
  · exact zEq_trans (hsw _ _ _ _)
      (zSub_congr (zEq_symm (zMul_sub _ n1 n2))
        (zEq_trans (zEq_symm (zMul_sub d _ _)) (zMul_congr (zEq_refl d) (zEq_symm (tm2_eval_sub ctx a b)))))
  · exact zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add _ _ _)) (zMul_congr (zEq_refl _) (zEq_symm herr))))

private theorem enc2_add_rat {ctx : NoiseCtx} {a b : Tm2} {n1 d1 n2 d2 : Z}
    (ha : Enc2 ctx a n1 d1) (hb : Enc2 ctx b n2 d2) :
    Enc2 ctx (a.add b) (zAdd (zMul d2 n1) (zMul d1 n2)) (zMul d1 d2) :=
  enc2_add (enc2_congr (zEq_refl _) (zMul_comm d2 d1) (enc2_scale_rat hb.1 ha)) (enc2_scale_rat ha.1 hb)

private theorem enc2_sub_rat {ctx : NoiseCtx} {a b : Tm2} {n1 d1 n2 d2 : Z}
    (ha : Enc2 ctx a n1 d1) (hb : Enc2 ctx b n2 d2) :
    Enc2 ctx (a.sub b) (zSub (zMul d2 n1) (zMul d1 n2)) (zMul d1 d2) :=
  enc2_sub (enc2_congr (zEq_refl _) (zMul_comm d2 d1) (enc2_scale_rat hb.1 ha)) (enc2_scale_rat ha.1 hb)

private theorem enc2_scaleInt {ctx : NoiseCtx} {a : Tm2} {n d : Z} (k : Int)
    (ha : Enc2 ctx a n d) : Enc2 ctx (a.scaleInt k) (zMul (toZ k) n) d := by
  have herr : zEq (toZ (a.scaleInt k).err) (zMul (toZ (iabs k)) (toZ a.err)) :=
    zEq_trans (toZ_mul a.err (iabs k)) (zMul_comm _ _)
  refine ⟨ha.1, zLe_congr (zEq_refl _) (zEq_symm herr) (zMul_nonneg (iabs_nonneg k) ha.2.1), ?_⟩
  have hm := zAbsLe_mul (zAbsLe_iabs k) ha.2.2
  refine zAbsLe_congr ?_ ?_ hm
  · exact zEq_trans (zMul_sub (toZ k) _ _)
      (zSub_congr (zMul_swap_mid (toZ k) _ n)
        (zEq_trans (zMul_swap_mid (toZ k) d _) (zMul_congr (zEq_refl d) (zEq_symm (tm2_eval_scaleInt ctx a k)))))
  · exact zEq_trans (zMul_swap_mid (toZ (iabs k)) d _)
      (zMul_congr (zEq_refl d) (zEq_trans (zMul_swap_mid (toZ (iabs k)) _ _) (zMul_congr (zEq_refl _) (zEq_symm herr))))

/-- Exact rounding error bound for linear+constant part of `Tm2` divided by `k`. -/
private theorem round_tm2_lin_bound (ctx : NoiseCtx) (k nc nl0 nl1 nl2 nl3 c l0 l1 l2 l3 : Int) :
    zAbsLe
      (zSub (zAdd (zMul (zOfNat (ctx.M * ctx.M)) (toZ nc)) (zMul (zOfNat ctx.M) (evalLin4 ctx nl0 nl1 nl2 nl3)))
            (zMul (toZ k) (zAdd (zMul (zOfNat (ctx.M * ctx.M)) (toZ c)) (zMul (zOfNat ctx.M) (evalLin4 ctx l0 l1 l2 l3)))))
      (zMul (zOfNat (ctx.M * ctx.M))
        (toZ (iabs (nc - k * c) + iabs (nl0 - k * l0) + iabs (nl1 - k * l1) + iabs (nl2 - k * l2) + iabs (nl3 - k * l3)))) := by
  let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M)
  have hm_nn : zLe (0, 0) m := zLe_of_zLt (zLt_ofNat_pos ctx.hM)
  have hm2_nn : zLe (0, 0) m2 := zLe_of_zLt (zLt_ofNat_pos (mul_pos2 ctx.hM ctx.hM))
  have hc := zAbsLe_mul (zAbsLe_nonneg_self hm2_nn) (zAbsLe_iabs (nc - k * c))
  have hl := zAbsLe_mul (zAbsLe_nonneg_self hm_nn) (evalLin4_bound ctx (nl0 - k * l0) (nl1 - k * l1) (nl2 - k * l2) (nl3 - k * l3))
  have hsum := zAbsLe_add hc hl
  refine zAbsLe_congr ?_ ?_ hsum
  · have htc : zEq (zMul m2 (toZ (nc - k * c))) (zSub (zMul m2 (toZ nc)) (zMul (toZ k) (zMul m2 (toZ c)))) :=
      zEq_trans (zMul_congr (zEq_refl m2) (zEq_trans (toZ_sub _ _) (zSub_congr (zEq_refl _) (toZ_mul k c))))
        (zEq_trans (zMul_sub m2 _ _) (zSub_congr (zEq_refl _) (zMul_swap_mid m2 (toZ k) (toZ c))))
    have htl : zEq (zMul m (evalLin4 ctx (nl0 - k * l0) (nl1 - k * l1) (nl2 - k * l2) (nl3 - k * l3)))
                   (zSub (zMul m (evalLin4 ctx nl0 nl1 nl2 nl3)) (zMul (toZ k) (zMul m (evalLin4 ctx l0 l1 l2 l3)))) := by
      have hsub := evalLin4_sub ctx nl0 nl1 nl2 nl3 (k * l0) (k * l1) (k * l2) (k * l3)
      have hsc : zEq (evalLin4 ctx (k * l0) (k * l1) (k * l2) (k * l3)) (zMul (toZ k) (evalLin4 ctx l0 l1 l2 l3)) := by
        have hm (x : Int) : zEq (toZ (k * x)) (toZ (x * k)) := zEq_trans (toZ_mul k x) (zEq_trans (zMul_comm _ _) (zEq_symm (toZ_mul x k)))
        exact zEq_trans (zAdd_congr (zMul_congr (hm l0) (zEq_refl _)) (zAdd_congr (zMul_congr (hm l1) (zEq_refl _))
          (zAdd_congr (zMul_congr (hm l2) (zEq_refl _)) (zMul_congr (hm l3) (zEq_refl _))))) (evalLin4_scale ctx k l0 l1 l2 l3)
      exact zEq_trans (zMul_congr (zEq_refl m) (zEq_trans hsub (zSub_congr (zEq_refl _) hsc)))
        (zEq_trans (zMul_sub m _ _) (zSub_congr (zEq_refl _) (zMul_swap_mid m (toZ k) _)))
    exact zEq_trans (zAdd_congr htc htl) (zEq_trans (zEq_add_sub_sub _ _ _ _) (zSub_congr (zEq_refl _) (zEq_symm (zMul_add (toZ k) _ _))))
  · have hm2 : zEq (zMul m (zMul m (toZ (iabs (nl0 - k * l0) + iabs (nl1 - k * l1) + iabs (nl2 - k * l2) + iabs (nl3 - k * l3)))))
                   (zMul m2 (toZ (iabs (nl0 - k * l0) + iabs (nl1 - k * l1) + iabs (nl2 - k * l2) + iabs (nl3 - k * l3)))) :=
      zEq_trans (zEq_symm (zMul_assoc m m _)) (zMul_congr (zMul_ofNat ctx.M ctx.M) (zEq_refl _))
    refine zEq_trans (zAdd_congr (zEq_refl _) hm2) (zEq_trans (zEq_symm (zMul_add m2 _ _)) (zMul_congr (zEq_refl m2) ?_))
    exact zEq_trans (zAdd_congr (zEq_refl _) (toZ_sum4_2 _ _ _ _)) (zEq_symm (toZ_sum5_2 _ _ _ _ _))

/-- Exact rounding error bound for quadratic part of `Tm2` divided by `k`. -/
private theorem round_tm2_quad_bound (ctx : NoiseCtx) (k n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : Int) :
    zAbsLe
      (zSub (evalQuad10 ctx n0 n1 n2 n3 n4 n5 n6 n7 n8 n9)
            (zMul (toZ k) (evalQuad10 ctx q0 q1 q2 q3 q4 q5 q6 q7 q8 q9)))
      (zMul (zOfNat (ctx.M * ctx.M))
        (toZ (iabs (n0 - k * q0) + iabs (n1 - k * q1) + iabs (n2 - k * q2) + iabs (n3 - k * q3) +
              iabs (n4 - k * q4) + iabs (n5 - k * q5) + iabs (n6 - k * q6) +
              iabs (n7 - k * q7) + iabs (n8 - k * q8) + iabs (n9 - k * q9)))) := by
  have hb := evalQuad10_bound ctx (n0 - k * q0) (n1 - k * q1) (n2 - k * q2) (n3 - k * q3) (n4 - k * q4)
                                  (n5 - k * q5) (n6 - k * q6) (n7 - k * q7) (n8 - k * q8) (n9 - k * q9)
  refine zAbsLe_congr ?_ (zEq_refl _) hb
  exact zEq_trans (evalQuad10_sub ctx n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 (k * q0) (k * q1) (k * q2) (k * q3) (k * q4) (k * q5) (k * q6) (k * q7) (k * q8) (k * q9))
    (zSub_congr (zEq_refl _) (evalQuad10_scale_l ctx k q0 q1 q2 q3 q4 q5 q6 q7 q8 q9))

/-- Combined 15-term rounding error bound for `Tm2`. -/
private theorem round_tm2_full_bound (ctx : NoiseCtx) (k : Int) (num res : Tm2) :
    zAbsLe (zSub (num.eval ctx) (zMul (toZ k) (res.eval ctx)))
      (zMul (zOfNat (ctx.M * ctx.M))
        (toZ ((iabs (num.c - k * res.c) + iabs (num.l0 - k * res.l0) + iabs (num.l1 - k * res.l1) + iabs (num.l2 - k * res.l2) + iabs (num.l3 - k * res.l3)) +
              (iabs (num.q00 - k * res.q00) + iabs (num.q01 - k * res.q01) + iabs (num.q02 - k * res.q02) + iabs (num.q03 - k * res.q03) +
               iabs (num.q11 - k * res.q11) + iabs (num.q12 - k * res.q12) + iabs (num.q13 - k * res.q13) +
               iabs (num.q22 - k * res.q22) + iabs (num.q23 - k * res.q23) + iabs (num.q33 - k * res.q33))))) := by
  have hl := round_tm2_lin_bound ctx k num.c num.l0 num.l1 num.l2 num.l3 res.c res.l0 res.l1 res.l2 res.l3
  have hq := round_tm2_quad_bound ctx k num.q00 num.q01 num.q02 num.q03 num.q11 num.q12 num.q13 num.q22 num.q23 num.q33
                                        res.q00 res.q01 res.q02 res.q03 res.q11 res.q12 res.q13 res.q22 res.q23 res.q33
  have hsum := zAbsLe_add hl hq
  refine zAbsLe_congr ?_ ?_ hsum
  · dsimp [Tm2.eval, Tm2.evalLinPart, Tm2.evalQuadPart]
    exact zEq_trans (zEq_add_sub_sub _ _ _ _)
      (zSub_congr (zAdd_assoc _ _ _) (zEq_trans (zEq_symm (zMul_add (toZ k) _ _)) (zMul_congr (zEq_refl _) (zAdd_assoc _ _ _))))
  · exact zEq_trans (zEq_symm (zMul_add (zOfNat (ctx.M * ctx.M)) _ _)) (zMul_congr (zEq_refl _) (zEq_symm (toZ_add _ _)))

private theorem enc2_divPos {ctx : NoiseCtx} {a : Tm2} {n d : Z} (k : Int) (hk : zLt (0, 0) (toZ k))
    (ha : Enc2 ctx a n d) : Enc2 ctx (a.divPos k) n (zMul (toZ k) d) := by
  let res := a.divPos k
  let remL := iabs (a.c - k * res.c) +
              iabs (a.l0 - k * res.l0) + iabs (a.l1 - k * res.l1) + iabs (a.l2 - k * res.l2) + iabs (a.l3 - k * res.l3)
  let remQ := iabs (a.q00 - k * res.q00) + iabs (a.q01 - k * res.q01) + iabs (a.q02 - k * res.q02) + iabs (a.q03 - k * res.q03) +
              iabs (a.q11 - k * res.q11) + iabs (a.q12 - k * res.q12) + iabs (a.q13 - k * res.q13) +
              iabs (a.q22 - k * res.q22) + iabs (a.q23 - k * res.q23) + iabs (a.q33 - k * res.q33)
  obtain ⟨hce_nn, hce_le⟩ := safeDivCeil_spec (remL + remQ + a.err) k hk
  refine ⟨zMul_pos_pos hk ha.1, hce_nn, ?_⟩
  let m2 := zOfNat (ctx.M * ctx.M)
  have hm2_nn : zLe (0, 0) m2 := zLe_of_zLt (zLt_ofNat_pos (mul_pos2 ctx.hM ctx.hM))
  have hrl := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt ha.1)) (round_tm2_full_bound ctx k a res)
  have hcomb := zAbsLe_add ha.2.2 hrl
  have hL : zEq (zAdd (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) n) (zMul d (a.eval ctx)))
                      (zMul d (zSub (a.eval ctx) (zMul (toZ k) (res.eval ctx)))))
                (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) n) (zMul (zMul (toZ k) d) (res.eval ctx))) :=
    zEq_trans (zAdd_congr (zEq_refl _) (zMul_sub d _ _))
      (zEq_trans (zEq_symm (zSub_eq_add_sub _ _ _))
        (zSub_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc d (toZ k) _)) (zMul_congr (zMul_comm d (toZ k)) (zEq_refl _)))))
  have hR : zEq (zAdd (zMul d (zMul m2 (toZ a.err))) (zMul d (zMul m2 (toZ (remL + remQ)))))
                (zMul d (zMul m2 (toZ (remL + remQ + a.err)))) :=
    zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add m2 _ _))
        (zMul_congr (zEq_refl m2) (zEq_trans (zAdd_comm _ _) (zEq_symm (toZ_add _ a.err))))))
  have hle : zLe (zMul d (zMul m2 (toZ (remL + remQ + a.err))))
                 (zMul (zMul (toZ k) d) (zMul m2 (toZ res.err))) := by
    have h1 := zMul_le_mul_nonneg (zLe_of_zLt ha.1) (zMul_le_mul_nonneg hm2_nn hce_le)
    refine zLe_congr (zEq_refl _) ?_ h1
    exact zEq_trans (zMul_congr (zEq_refl d) (zMul_swap_mid m2 (toZ k) _))
      (zEq_trans (zEq_symm (zMul_assoc d (toZ k) _)) (zMul_congr (zMul_comm d (toZ k)) (zEq_refl _)))
  exact zAbsLe_trans (zAbsLe_congr hL hR hcomb) hle

private theorem enc2_qe_bound {ctx : NoiseCtx} {a : Tm2} {n d : Z} (ha : Enc2 ctx a n d) :
    let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M); let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
    let A0 := zMul d (zMul m2 (toZ a.c))
    let AL := zMul d (zMul m (a.evalLinPart ctx))
    zAbsLe (zSub (zMul sm2 n) (zAdd A0 AL)) (zMul d (zMul m2 (toZ (a.q1Norm + a.err)))) := by
  dsimp only
  let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M); let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
  have hq := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt ha.1)) (evalQuad10_bound ctx a.q00 a.q01 a.q02 a.q03 a.q11 a.q12 a.q13 a.q22 a.q23 a.q33)
  have hsum := zAbsLe_add ha.2.2 hq
  refine zAbsLe_congr ?_ ?_ hsum
  · have hev_split : zEq (zMul d (a.eval ctx)) (zAdd (zAdd (zMul d (zMul m2 (toZ a.c))) (zMul d (zMul m (a.evalLinPart ctx)))) (zMul d (a.evalQuadPart ctx))) :=
      zEq_trans (zMul_add d _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zMul_add d _ _)) (zEq_symm (zAdd_assoc _ _ _)))
    have hsub_id : zEq (zSub (zMul d (a.eval ctx)) (zAdd (zMul d (zMul m2 (toZ a.c))) (zMul d (zMul m (a.evalLinPart ctx)))))
                       (zMul d (a.evalQuadPart ctx)) :=
      zEq_trans (zSub_congr hev_split (zEq_refl _)) (zSub_add_cancel_l _ _)
    exact zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm hsub_id)) (zEq_symm (zSub_eq_add_sub _ _ _))
  · exact zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add m2 _ _))
        (zMul_congr (zEq_refl m2) (zEq_trans (zAdd_comm _ _) (zEq_symm (toZ_add a.q1Norm a.err))))))

private theorem enc2_al_bound {ctx : NoiseCtx} {a : Tm2} {n d : Z} (ha : Enc2 ctx a n d) :
    zAbsLe (zMul d (zMul (zOfNat ctx.M) (a.evalLinPart ctx)))
           (zMul d (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.l1Norm))) := by
  have hm_nn : zLe (0, 0) (zOfNat ctx.M) := zLe_of_zLt (zLt_ofNat_pos ctx.hM)
  have hb := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt ha.1))
               (zAbsLe_mul (zAbsLe_nonneg_self hm_nn) (evalLin4_bound ctx a.l0 a.l1 a.l2 a.l3))
  refine zAbsLe_congr (zEq_refl _) ?_ hb
  exact zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_assoc _ _ _)) (zMul_congr (zMul_ofNat ctx.M ctx.M) (zEq_refl _)))

private theorem enc2_dev_bound {ctx : NoiseCtx} {a : Tm2} {n d : Z} (ha : Enc2 ctx a n d) :
    zAbsLe (zSub (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) n) (zMul d (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.c))))
           (zMul d (zMul (zOfNat (ctx.M * ctx.M)) (toZ a.dev))) := by
  let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M); let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
  have hsum := zAbsLe_add (enc2_al_bound ha) (enc2_qe_bound ha)
  refine zAbsLe_congr ?_ ?_ hsum
  · have h1 : zEq (zSub (zAdd (zMul d (zMul m2 (toZ a.c))) (zMul d (zMul m (a.evalLinPart ctx)))) (zMul d (zMul m2 (toZ a.c))))
                  (zMul d (zMul m (a.evalLinPart ctx))) := zSub_add_cancel_l _ _
    exact zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm h1)) (zEq_symm (zSub_eq_add_sub _ _ _)))
  · exact zEq_trans (zEq_symm (zMul_add d _ _))
      (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_add m2 _ _))
        (zMul_congr (zEq_refl m2) (zEq_trans (zAdd_congr (zEq_refl _) (toZ_add a.q1Norm a.err))
          (zEq_trans (zEq_symm (zAdd_assoc _ _ _))
            (zEq_trans (zAdd_congr (zEq_symm (toZ_add a.l1Norm a.q1Norm)) (zEq_refl _)) (zEq_symm (toZ_add _ a.err))))))))

private theorem enc2_mul {ctx : NoiseCtx} {a b : Tm2} {n1 d1 n2 d2 : Z}
    (ha : Enc2 ctx a n1 d1) (hb : Enc2 ctx b n2 d2) :
    Enc2 ctx (a.mul b) (zMul n1 n2) (zMul d1 d2) := by
  let nc := a.c * b.c
  let nl0 := a.c * b.l0 + b.c * a.l0; let nl1 := a.c * b.l1 + b.c * a.l1
  let nl2 := a.c * b.l2 + b.c * a.l2; let nl3 := a.c * b.l3 + b.c * a.l3
  let nq00 := a.c * b.q00 + b.c * a.q00 + a.l0 * b.l0
  let nq01 := a.c * b.q01 + b.c * a.q01 + a.l0 * b.l1 + a.l1 * b.l0
  let nq02 := a.c * b.q02 + b.c * a.q02 + a.l0 * b.l2 + a.l2 * b.l0
  let nq03 := a.c * b.q03 + b.c * a.q03 + a.l0 * b.l3 + a.l3 * b.l0
  let nq11 := a.c * b.q11 + b.c * a.q11 + a.l1 * b.l1
  let nq12 := a.c * b.q12 + b.c * a.q12 + a.l1 * b.l2 + a.l2 * b.l1
  let nq13 := a.c * b.q13 + b.c * a.q13 + a.l1 * b.l3 + a.l3 * b.l1
  let nq22 := a.c * b.q22 + b.c * a.q22 + a.l2 * b.l2
  let nq23 := a.c * b.q23 + b.c * a.q23 + a.l2 * b.l3 + a.l3 * b.l2
  let nq33 := a.c * b.q33 + b.c * a.q33 + a.l3 * b.l3
  let num : Tm2 := ⟨nc, nl0, nl1, nl2, nl3, nq00, nq01, nq02, nq03, nq11, nq12, nq13, nq22, nq23, nq33, 0⟩
  let res := a.mul b
  let remL := iabs (nc - S2 * res.c) +
              iabs (nl0 - S2 * res.l0) + iabs (nl1 - S2 * res.l1) + iabs (nl2 - S2 * res.l2) + iabs (nl3 - S2 * res.l3)
  let remQ := iabs (nq00 - S2 * res.q00) + iabs (nq01 - S2 * res.q01) + iabs (nq02 - S2 * res.q02) + iabs (nq03 - S2 * res.q03) +
              iabs (nq11 - S2 * res.q11) + iabs (nq12 - S2 * res.q12) + iabs (nq13 - S2 * res.q13) +
              iabs (nq22 - S2 * res.q22) + iabs (nq23 - S2 * res.q23) + iabs (nq33 - S2 * res.q33)
  let l1a := a.l1Norm; let l1b := b.l1Norm
  let qea := a.q1Norm + a.err; let qeb := b.q1Norm + b.err
  let remH := iabs a.c * b.err + iabs b.c * a.err + l1a * qeb + l1b * qea + qea * qeb
  have hS2pos : zLt (0, 0) (toZ S2) := zLt_ofNat_pos (by decide : 0 < S2_nat)
  obtain ⟨hce_nn, hce_le⟩ := safeDivCeil_spec (remL + remQ + remH) S2 hS2pos
  refine ⟨zMul_pos_pos ha.1 hb.1, hce_nn, ?_⟩
  let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M); let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
  have hm2_pos : zLt (0, 0) m2 := zLt_ofNat_pos (mul_pos2 ctx.hM ctx.hM)
  have hsm2_pos : zLt (0, 0) sm2 := zLt_ofNat_pos (mul_pos2 (by decide : 0 < S2_nat) (mul_pos2 ctx.hM ctx.hM))
  have hsm2_eq : zEq sm2 (zMul (toZ S2) m2) := zEq_symm (zMul_ofNat S2_nat (ctx.M * ctx.M))
  let D12 := zMul d1 d2; let M4 := zMul m2 m2
  have hD12_nn : zLe (0, 0) D12 := zMul_nonneg (zLe_of_zLt ha.1) (zLe_of_zLt hb.1)
  have hm2_nn : zLe (0, 0) m2 := zLe_of_zLt hm2_pos
  let X := zMul sm2 n1; let Y := zMul sm2 n2
  let A0 := zMul d1 (zMul m2 (toZ a.c)); let B0 := zMul d2 (zMul m2 (toZ b.c))
  let AL := zMul d1 (zMul m (a.evalLinPart ctx)); let BL := zMul d2 (zMul m (b.evalLinPart ctx))
  let AQ := zMul d1 (a.evalQuadPart ctx); let BQ := zMul d2 (b.evalQuadPart ctx)
  let AE := zSub X (zMul d1 (a.eval ctx)); let BE := zSub Y (zMul d2 (b.eval ctx))
  let AQE := zSub X (zAdd A0 AL); let BQE := zSub Y (zAdd B0 BL)
  -- Helper: reshape `(d1 * (m2 * u)) * (d2 * (m2 * v)) = D12 * (M4 * (u * v))`
  have hprod_rhs (u v : Int) :
      zEq (zMul (zMul d1 (zMul m2 (toZ u))) (zMul d2 (zMul m2 (toZ v))))
          (zMul D12 (zMul M4 (toZ (u * v)))) :=
    zEq_trans (zMul_swap4 d1 _ d2 _)
      (zMul_congr (zEq_refl D12) (zEq_trans (zMul_swap4 m2 (toZ u) m2 (toZ v)) (zMul_congr (zEq_refl M4) (zEq_symm (toZ_mul u v)))))
  -- 1..5: Bound the 5 high-order/error terms!
  have hA0 : zAbsLe A0 (zMul d1 (zMul m2 (toZ (iabs a.c)))) :=
    zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt ha.1)) (zAbsLe_mul (zAbsLe_nonneg_self hm2_nn) (zAbsLe_iabs a.c))
  have hB0 : zAbsLe B0 (zMul d2 (zMul m2 (toZ (iabs b.c)))) :=
    zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hb.1)) (zAbsLe_mul (zAbsLe_nonneg_self hm2_nn) (zAbsLe_iabs b.c))
  have hT1 := zAbsLe_congr (zEq_refl _) (hprod_rhs (iabs a.c) b.err) (zAbsLe_mul hA0 hb.2.2)
  have hT2 : zAbsLe (zMul B0 AE) (zMul D12 (zMul M4 (toZ (iabs b.c * a.err)))) :=
    zAbsLe_congr (zEq_refl _)
      (zEq_trans (zMul_swap4 d2 _ d1 _) (zMul_congr (zMul_comm d2 d1)
        (zEq_trans (zMul_swap4 m2 _ m2 _) (zMul_congr (zEq_refl M4) (zEq_symm (toZ_mul (iabs b.c) a.err))))))
      (zAbsLe_mul hB0 ha.2.2)
  have hT3 := zAbsLe_congr (zEq_refl _) (hprod_rhs l1a qeb) (zAbsLe_mul (enc2_al_bound ha) (enc2_qe_bound hb))
  have hT4 : zAbsLe (zMul BL AQE) (zMul D12 (zMul M4 (toZ (l1b * qea)))) :=
    zAbsLe_congr (zEq_refl _)
      (zEq_trans (zMul_swap4 d2 _ d1 _) (zMul_congr (zMul_comm d2 d1)
        (zEq_trans (zMul_swap4 m2 _ m2 _) (zMul_congr (zEq_refl M4) (zEq_symm (toZ_mul l1b qea))))))
      (zAbsLe_mul (enc2_al_bound hb) (enc2_qe_bound ha))
  have hT5 := zAbsLe_congr (zEq_refl _) (hprod_rhs qea qeb) (zAbsLe_mul (enc2_qe_bound ha) (enc2_qe_bound hb))
  -- 6: Rounding term `D12 * m2 * (num.eval - S2 * res.eval)`
  have hT6 : zAbsLe (zMul (zMul D12 m2) (zSub (num.eval ctx) (zMul (toZ S2) (res.eval ctx))))
                    (zMul D12 (zMul M4 (toZ (remL + remQ)))) :=
    zAbsLe_congr (zEq_refl _) (zEq_trans (zMul_assoc D12 m2 _) (zMul_congr (zEq_refl D12) (zEq_symm (zMul_assoc m2 m2 _))))
      (zAbsLe_mul (zAbsLe_nonneg_self (zMul_nonneg hD12_nn hm2_nn)) (round_tm2_full_bound ctx S2 num res))
  -- 7: Exact identity `D12 * m2 * num.eval = A0*B0 + (A0*BL + B0*AL) + (A0*BQ + B0*AQ + AL*BL)`!
  have hNum_id : zEq (zMul (zMul D12 m2) (num.eval ctx))
                     (zAdd (zMul A0 B0) (zAdd (zAdd (zMul A0 BL) (zMul B0 AL)) (zAdd (zAdd (zMul A0 BQ) (zMul B0 AQ)) (zMul AL BL)))) := by
    have hC : zEq (zMul (zMul D12 m2) (zMul m2 (toZ nc))) (zMul A0 B0) :=
      zEq_symm (zEq_trans (zMul_swap4 d1 _ d2 _)
        (zEq_trans (zMul_congr (zEq_refl D12) (zEq_trans (zMul_swap4 m2 (toZ a.c) m2 (toZ b.c)) (zMul_congr (zEq_refl M4) (zEq_symm (toZ_mul a.c b.c)))))
          (zEq_trans (zMul_congr (zEq_refl D12) (zMul_assoc m2 m2 _)) (zEq_symm (zMul_assoc D12 m2 _)))))
    have hL : zEq (zMul (zMul D12 m2) (zMul m (num.evalLinPart ctx))) (zAdd (zMul A0 BL) (zMul B0 AL)) := by
      have hlin : zEq (num.evalLinPart ctx) (zAdd (zMul (toZ a.c) (b.evalLinPart ctx)) (zMul (toZ b.c) (a.evalLinPart ctx))) := by
        dsimp [num, Tm2.evalLinPart]
        refine zEq_trans (evalLin4_add ctx (a.c * b.l0) (a.c * b.l1) (a.c * b.l2) (a.c * b.l3) (b.c * a.l0) (b.c * a.l1) (b.c * a.l2) (b.c * a.l3)) ?_
        have hsc (k x0 x1 x2 x3 : Int) : zEq (evalLin4 ctx (k * x0) (k * x1) (k * x2) (k * x3)) (zMul (toZ k) (evalLin4 ctx x0 x1 x2 x3)) := by
          have hm (x : Int) : zEq (toZ (k * x)) (toZ (x * k)) := zEq_trans (toZ_mul k x) (zEq_trans (zMul_comm _ _) (zEq_symm (toZ_mul x k)))
          exact zEq_trans (zAdd_congr (zMul_congr (hm x0) (zEq_refl _)) (zAdd_congr (zMul_congr (hm x1) (zEq_refl _))
            (zAdd_congr (zMul_congr (hm x2) (zEq_refl _)) (zMul_congr (hm x3) (zEq_refl _))))) (evalLin4_scale ctx k x0 x1 x2 x3)
        exact zAdd_congr (hsc a.c b.l0 b.l1 b.l2 b.l3) (hsc b.c a.l0 a.l1 a.l2 a.l3)
      refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl m) hlin) (zMul_add m _ _))) (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_))
      · exact zEq_symm (zEq_trans (zMul_swap4 d1 _ d2 _)
          (zEq_trans (zMul_congr (zEq_refl D12) (zEq_trans (zMul_assoc m2 (toZ a.c) _) (zMul_congr (zEq_refl m2) (zMul_swap_mid (toZ a.c) m _))))
            (zEq_symm (zMul_assoc D12 m2 _))))
      · exact zEq_symm (zEq_trans (zMul_swap4 d2 _ d1 _)
          (zEq_trans (zMul_congr (zMul_comm d2 d1) (zEq_trans (zMul_assoc m2 (toZ b.c) _) (zMul_congr (zEq_refl m2) (zMul_swap_mid (toZ b.c) m _))))
            (zEq_symm (zMul_assoc D12 m2 _))))
    have hQ : zEq (zMul (zMul D12 m2) (num.evalQuadPart ctx)) (zAdd (zAdd (zMul A0 BQ) (zMul B0 AQ)) (zMul AL BL)) := by
      have hq_split : zEq (num.evalQuadPart ctx)
                          (zAdd (zAdd (zMul (toZ a.c) (b.evalQuadPart ctx)) (zMul (toZ b.c) (a.evalQuadPart ctx)))
                                (zMul (a.evalLinPart ctx) (b.evalLinPart ctx))) := by
        dsimp [num, Tm2.evalQuadPart]
        have hadd3 (u v w1 w2 : Int) : zEq (toZ (u + v + w1 + w2)) (toZ ((u + v) + (w1 + w2))) :=
          zEq_trans (toZ_add _ w2) (zEq_trans (zAdd_congr (toZ_add _ w1) (zEq_refl _))
            (zEq_trans (zAdd_assoc _ _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (toZ_add w1 w2))) (zEq_symm (toZ_add _ _)))))
        have hnorm : zEq (evalQuad10 ctx nq00 nq01 nq02 nq03 nq11 nq12 nq13 nq22 nq23 nq33)
                         (evalQuad10 ctx
                           ((a.c * b.q00 + b.c * a.q00) + a.l0 * b.l0)
                           ((a.c * b.q01 + b.c * a.q01) + (a.l0 * b.l1 + a.l1 * b.l0))
                           ((a.c * b.q02 + b.c * a.q02) + (a.l0 * b.l2 + a.l2 * b.l0))
                           ((a.c * b.q03 + b.c * a.q03) + (a.l0 * b.l3 + a.l3 * b.l0))
                           ((a.c * b.q11 + b.c * a.q11) + a.l1 * b.l1)
                           ((a.c * b.q12 + b.c * a.q12) + (a.l1 * b.l2 + a.l2 * b.l1))
                           ((a.c * b.q13 + b.c * a.q13) + (a.l1 * b.l3 + a.l3 * b.l1))
                           ((a.c * b.q22 + b.c * a.q22) + a.l2 * b.l2)
                           ((a.c * b.q23 + b.c * a.q23) + (a.l2 * b.l3 + a.l3 * b.l2))
                           ((a.c * b.q33 + b.c * a.q33) + a.l3 * b.l3)) :=
          zAdd_congr (zEq_refl _) (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _))
            (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _)) (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _))
              (zAdd_congr (zEq_refl _) (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _))
                (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _)) (zAdd_congr (zEq_refl _)
                  (zAdd_congr (zMul_congr (hadd3 _ _ _ _) (zEq_refl _)) (zEq_refl _)))))))))
        refine zEq_trans hnorm (zEq_trans (evalQuad10_add ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (zAdd_congr ?_ (zEq_symm (evalLin4_mul_evalLin4 ctx a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3))))
        exact zEq_trans (evalQuad10_add ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (zAdd_congr (evalQuad10_scale_l ctx a.c _ _ _ _ _ _ _ _ _ _) (evalQuad10_scale_l ctx b.c _ _ _ _ _ _ _ _ _ _))
      refine zEq_trans (zMul_congr (zEq_refl _) hq_split) (zEq_trans (zMul_add _ _ _) (zAdd_congr (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_)) ?_))
      · exact zEq_symm (zEq_trans (zMul_swap4 d1 _ d2 _) (zEq_trans (zMul_congr (zEq_refl D12) (zMul_assoc m2 (toZ a.c) _)) (zEq_symm (zMul_assoc D12 m2 _))))
      · exact zEq_symm (zEq_trans (zMul_swap4 d2 _ d1 _) (zEq_trans (zMul_congr (zMul_comm d2 d1) (zMul_assoc m2 (toZ b.c) _)) (zEq_symm (zMul_assoc D12 m2 _))))
      · exact zEq_symm (zEq_trans (zMul_swap4 d1 _ d2 _) (zEq_trans (zMul_congr (zEq_refl D12)
          (zEq_trans (zMul_swap4 m _ m _) (zMul_congr (zMul_ofNat ctx.M ctx.M) (zEq_refl _)))) (zEq_symm (zMul_assoc D12 m2 _))))
    dsimp [Tm2.eval]
    exact zEq_trans (zMul_add _ _ _) (zAdd_congr hC (zEq_trans (zMul_add _ _ _) (zAdd_congr hL hQ)))
  -- 8: Exact algebraic expansion `X*Y - D12*m2*num.eval = A0*BE + B0*AE + AL*BQE + BL*AQE + AQE*BQE`!
  have hXY_id : zEq (zAdd (zMul A0 BE) (zAdd (zMul B0 AE) (zAdd (zMul AL BQE) (zAdd (zMul BL AQE) (zMul AQE BQE)))))
                    (zSub (zMul X Y) (zMul (zMul D12 m2) (num.eval ctx))) := by
    apply zEq_sub_of_add
    refine zEq_trans (zAdd_congr (zEq_refl _) hNum_id) ?_
    have hBE : zEq (zAdd BE BQ) BQE := by
      have hevB : zEq (zMul d2 (b.eval ctx)) (zAdd (zAdd B0 BL) BQ) :=
        zEq_trans (zMul_add d2 _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zMul_add d2 _ _)) (zEq_symm (zAdd_assoc _ _ _)))
      have h1 : zEq (zSub (zMul d2 (b.eval ctx)) (zAdd B0 BL)) BQ := zEq_trans (zSub_congr hevB (zEq_refl _)) (zSub_add_cancel_l _ _)
      exact zEq_trans (zAdd_congr (zEq_refl BE) (zEq_symm h1)) (zEq_symm (zSub_eq_add_sub Y _ _))
    have hAE : zEq (zAdd AE AQ) AQE := by
      have hevA : zEq (zMul d1 (a.eval ctx)) (zAdd (zAdd A0 AL) AQ) :=
        zEq_trans (zMul_add d1 _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zMul_add d1 _ _)) (zEq_symm (zAdd_assoc _ _ _)))
      have h1 : zEq (zSub (zMul d1 (a.eval ctx)) (zAdd A0 AL)) AQ := zEq_trans (zSub_congr hevA (zEq_refl _)) (zSub_add_cancel_l _ _)
      exact zEq_trans (zAdd_congr (zEq_refl AE) (zEq_symm h1)) (zEq_symm (zSub_eq_add_sub X _ _))
    have hA_rec : zEq (zAdd (zAdd A0 AL) AQE) X := zAdd_sub_cancel_l (zAdd A0 AL) X
    have hB_rec : zEq (zAdd (zAdd B0 BL) BQE) Y := zAdd_sub_cancel_l (zAdd B0 BL) Y
    have hprod_exp : zEq (zMul (zAdd (zAdd A0 AL) AQE) (zAdd (zAdd B0 BL) BQE))
                         (zAdd (zAdd (zAdd (zMul A0 B0) (zMul A0 BL)) (zMul A0 BQE))
                           (zAdd (zAdd (zAdd (zMul AL B0) (zMul AL BL)) (zMul AL BQE))
                                 (zAdd (zAdd (zMul AQE B0) (zMul AQE BL)) (zMul AQE BQE)))) := by
      have hr (u : Z) : zEq (zMul u (zAdd (zAdd B0 BL) BQE)) (zAdd (zAdd (zMul u B0) (zMul u BL)) (zMul u BQE)) :=
        zEq_trans (zMul_add u _ BQE) (zAdd_congr (zMul_add u B0 BL) (zEq_refl _))
      exact zEq_trans (zAdd_mul _ AQE _) (zEq_trans (zAdd_congr (zEq_trans (zAdd_mul A0 AL _) (zAdd_congr (hr A0) (hr AL))) (hr AQE)) (zAdd_assoc _ _ _))
    -- Rearrange LHS directly to match `hprod_exp`!
    have hA0_comb : zEq (zAdd (zMul A0 BE) (zMul A0 BQ)) (zMul A0 BQE) :=
      zEq_trans (zEq_symm (zMul_add A0 BE BQ)) (zMul_congr (zEq_refl A0) hBE)
    have hB0_comb : zEq (zAdd (zMul B0 AE) (zMul B0 AQ)) (zMul AQE B0) :=
      zEq_trans (zEq_symm (zMul_add B0 AE AQ)) (zEq_trans (zMul_congr (zEq_refl B0) hAE) (zMul_comm B0 AQE))
    -- Combine `(t1 + (t2 + (t3 + (t4 + t5)))) + (p0 + ((p1 + p2) + ((q1 + q2) + p3)))`
    -- = ((p0 + p1) + (t1 + q1)) + (((p2 + p3) + t3) + (((t2 + q2) + t4) + t5))
    have hrearr (t1 t2 t3 t4 t5 p0 p1 p2 q1 q2 p3 : Z) :
        zEq (zAdd (zAdd t1 (zAdd t2 (zAdd t3 (zAdd t4 t5))))
                  (zAdd p0 (zAdd (zAdd p1 p2) (zAdd (zAdd q1 q2) p3))))
            (zAdd (zAdd (zAdd p0 p1) (zAdd t1 q1))
              (zAdd (zAdd (zAdd p2 p3) t3)
                    (zAdd (zAdd (zAdd t2 q2) t4) t5))) := by
      have s1 : zEq (zAdd (zAdd p1 p2) (zAdd (zAdd q1 q2) p3))
                    (zAdd (zAdd p1 q1) (zAdd (zAdd p2 p3) q2)) :=
        zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc q1 q2 p3) (zAdd_congr (zEq_refl q1) (zAdd_comm q2 p3))))
          (zEq_trans (zAdd_swap4 p1 p2 q1 (zAdd p3 q2)) (zAdd_congr (zEq_refl _) (zEq_symm (zAdd_assoc p2 p3 q2))))
      have s2 : zEq (zAdd p0 (zAdd (zAdd p1 q1) (zAdd (zAdd p2 p3) q2)))
                    (zAdd (zAdd (zAdd p0 p1) q1) (zAdd (zAdd p2 p3) q2)) :=
        zEq_trans (zEq_symm (zAdd_assoc p0 (zAdd p1 q1) _)) (zAdd_congr (zEq_symm (zAdd_assoc p0 p1 q1)) (zEq_refl _))
      have s3 : zEq (zAdd t1 (zAdd t2 (zAdd t3 (zAdd t4 t5))))
                    (zAdd t1 (zAdd t3 (zAdd (zAdd t2 t4) t5))) :=
        zAdd_congr (zEq_refl t1)
          (zEq_trans (zEq_symm (zAdd_assoc t2 t3 _))
            (zEq_trans (zAdd_congr (zAdd_comm t2 t3) (zEq_refl _))
              (zEq_trans (zAdd_assoc t3 t2 _) (zAdd_congr (zEq_refl t3) (zEq_symm (zAdd_assoc t2 t4 t5))))))
      refine zEq_trans (zAdd_congr s3 (zEq_trans (zAdd_congr (zEq_refl p0) s1) s2)) ?_
      refine zEq_trans (zAdd_swap4 t1 _ (zAdd (zAdd p0 p1) q1) _) (zAdd_congr ?_ ?_)
      · exact zEq_trans (zAdd_comm t1 _) (zAdd_assoc (zAdd p0 p1) q1 t1 |> fun h => zEq_trans h (zAdd_congr (zEq_refl _) (zAdd_comm q1 t1)))
      · refine zEq_trans (zAdd_swap4 t3 _ (zAdd p2 p3) q2) (zAdd_congr (zAdd_comm t3 _) ?_)
        exact zEq_trans (zAdd_comm _ q2) (zEq_trans (zEq_symm (zAdd_assoc q2 (zAdd t2 t4) t5))
          (zAdd_congr (zEq_trans (zEq_symm (zAdd_assoc q2 t2 t4)) (zAdd_congr (zAdd_comm q2 t2) (zEq_refl t4))) (zEq_refl t5)))
    refine zEq_trans (hrearr _ _ _ _ _ _ _ _ _ _ _) ?_
    refine zEq_trans (zAdd_congr (zAdd_congr (zEq_refl _) hA0_comb)
      (zAdd_congr (zAdd_congr (zAdd_congr (zMul_comm B0 AL) (zEq_refl _)) (zEq_refl _))
        (zAdd_congr (zAdd_congr hB0_comb (zMul_comm BL AQE)) (zEq_refl _)))) ?_
    exact zEq_trans (zEq_symm hprod_exp) (zMul_congr hA_rec hB_rec)
  -- 9: Combine hT1..hT6 and cancel sm2 > 0!
  have h12345 := zAbsLe_add hT1 (zAbsLe_add hT2 (zAbsLe_add hT3 (zAbsLe_add hT4 hT5)))
  have h16 := zAbsLe_add h12345 hT6
  have hL_fin : zEq (zAdd (zAdd (zMul A0 BE) (zAdd (zMul B0 AE) (zAdd (zMul AL BQE) (zAdd (zMul BL AQE) (zMul AQE BQE)))))
                          (zMul (zMul D12 m2) (zSub (num.eval ctx) (zMul (toZ S2) (res.eval ctx)))))
                    (zMul sm2 (zSub (zMul sm2 (zMul n1 n2)) (zMul D12 (res.eval ctx)))) := by
    have hXY_sm : zEq (zMul X Y) (zMul sm2 (zMul sm2 (zMul n1 n2))) :=
      zEq_trans (zMul_assoc sm2 n1 (zMul sm2 n2)) (zMul_congr (zEq_refl sm2) (zMul_swap_mid n1 sm2 n2))
    have hS_sm : zEq (zMul (zMul D12 m2) (zMul (toZ S2) (res.eval ctx))) (zMul sm2 (zMul D12 (res.eval ctx))) :=
      zEq_trans (zMul_assoc D12 m2 _)
        (zEq_trans (zMul_congr (zEq_refl D12) (zEq_trans (zEq_symm (zMul_assoc m2 (toZ S2) _))
          (zMul_congr (zEq_trans (zMul_comm m2 (toZ S2)) (zEq_symm hsm2_eq)) (zEq_refl _))))
          (zMul_swap_mid D12 sm2 _))
    exact zEq_trans (zAdd_congr hXY_id (zMul_sub _ _ _))
      (zEq_trans (zEq_symm (zSub_eq_add_sub _ _ _)) (zEq_trans (zSub_congr hXY_sm hS_sm) (zEq_symm (zMul_sub sm2 _ _))))
  have hR_fin : zEq (zAdd (zAdd (zMul D12 (zMul M4 (toZ (iabs a.c * b.err))))
                                (zAdd (zMul D12 (zMul M4 (toZ (iabs b.c * a.err))))
                                  (zAdd (zMul D12 (zMul M4 (toZ (l1a * qeb))))
                                    (zAdd (zMul D12 (zMul M4 (toZ (l1b * qea))))
                                          (zMul D12 (zMul M4 (toZ (qea * qeb))))))))
                          (zMul D12 (zMul M4 (toZ (remL + remQ)))))
                    (zMul D12 (zMul M4 (toZ (remL + remQ + remH)))) := by
    have fac (u v : Z) : zEq (zAdd (zMul D12 (zMul M4 u)) (zMul D12 (zMul M4 v))) (zMul D12 (zMul M4 (zAdd u v))) :=
      zEq_trans (zEq_symm (zMul_add D12 _ _)) (zMul_congr (zEq_refl D12) (zEq_symm (zMul_add M4 u v)))
    refine zEq_trans (zAdd_congr (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _)
      (zEq_trans (zAdd_congr (zEq_refl _) (fac _ _)) (fac _ _))) (fac _ _))) (fac _ _)) (zEq_refl _)) ?_
    refine zEq_trans (fac _ _) (zMul_congr (zEq_refl D12) (zMul_congr (zEq_refl M4) ?_))
    exact zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (toZ_sum5_2 _ _ _ _ _))) (zEq_symm (toZ_add _ _)))
  have hR_le : zLe (zMul D12 (zMul M4 (toZ (remL + remQ + remH))))
                   (zMul sm2 (zMul D12 (zMul m2 (toZ res.err)))) := by
    have h1 := zMul_le_mul_nonneg hD12_nn (zMul_le_mul_nonneg (zMul_nonneg hm2_nn hm2_nn) hce_le)
    refine zLe_congr (zEq_refl _) ?_ h1
    refine zEq_trans (zMul_congr (zEq_refl D12)
      (zEq_trans (zMul_assoc m2 m2 (zMul (toZ S2) (toZ res.err)))
        (zMul_congr (zEq_refl m2) (zEq_trans (zEq_symm (zMul_assoc m2 (toZ S2) _))
          (zMul_congr (zEq_trans (zMul_comm m2 (toZ S2)) (zEq_symm hsm2_eq)) (zEq_refl _)))))) ?_
    exact zEq_trans (zMul_congr (zEq_refl D12) (zMul_swap_mid m2 sm2 _)) (zMul_swap_mid D12 sm2 _)
  exact zAbsLe_of_mul_pos hsm2_pos (zAbsLe_trans (zAbsLe_congr hL_fin hR_fin h16) hR_le)

private theorem enc2_invPos {ctx : NoiseCtx} {a : Tm2} {n d : Z}
    (ha : Enc2 ctx a n d) (hok : (a.invPos).1 = true) :
    zLt (0, 0) n ∧ Enc2 ctx (a.invPos).2 d n := by
  dsimp [Tm2.invPos] at hok ⊢
  let d0 := a.c; let r := a.dev
  cases hle : iLe d0 r with
  | true => rw [hle] at hok; exact Bool.noConfusion hok
  | false =>
    let dmin := d0 - r; let d0sq := d0 * d0; let d0cb := d0sq * d0
    let c := Int.tdiv S2SQ d0
    let nl0 := -(S2SQ * a.l0); let nl1 := -(S2SQ * a.l1); let nl2 := -(S2SQ * a.l2); let nl3 := -(S2SQ * a.l3)
    let l0 := Int.tdiv nl0 d0sq; let l1 := Int.tdiv nl1 d0sq; let l2 := Int.tdiv nl2 d0sq; let l3 := Int.tdiv nl3 d0sq
    let remD2 := d0 * iabs (S2SQ - d0 * c) +
                 iabs (nl0 - d0sq * l0) + iabs (nl1 - d0sq * l1) + iabs (nl2 - d0sq * l2) + iabs (nl3 - d0sq * l3) +
                 S2SQ * a.err
    let nq00 := -(S2SQ * d0 * a.q00) + S2SQ * (a.l0 * a.l0)
    let nq01 := -(S2SQ * d0 * a.q01) + 2 * S2SQ * (a.l0 * a.l1)
    let nq02 := -(S2SQ * d0 * a.q02) + 2 * S2SQ * (a.l0 * a.l2)
    let nq03 := -(S2SQ * d0 * a.q03) + 2 * S2SQ * (a.l0 * a.l3)
    let nq11 := -(S2SQ * d0 * a.q11) + S2SQ * (a.l1 * a.l1)
    let nq12 := -(S2SQ * d0 * a.q12) + 2 * S2SQ * (a.l1 * a.l2)
    let nq13 := -(S2SQ * d0 * a.q13) + 2 * S2SQ * (a.l1 * a.l3)
    let nq22 := -(S2SQ * d0 * a.q22) + S2SQ * (a.l2 * a.l2)
    let nq23 := -(S2SQ * d0 * a.q23) + 2 * S2SQ * (a.l2 * a.l3)
    let nq33 := -(S2SQ * d0 * a.q33) + S2SQ * (a.l3 * a.l3)
    let q00 := Int.tdiv nq00 d0cb; let q01 := Int.tdiv nq01 d0cb; let q02 := Int.tdiv nq02 d0cb; let q03 := Int.tdiv nq03 d0cb
    let q11 := Int.tdiv nq11 d0cb; let q12 := Int.tdiv nq12 d0cb; let q13 := Int.tdiv nq13 d0cb
    let q22 := Int.tdiv nq22 d0cb; let q23 := Int.tdiv nq23 d0cb; let q33 := Int.tdiv nq33 d0cb
    let remQ := iabs (nq00 - d0cb * q00) + iabs (nq01 - d0cb * q01) + iabs (nq02 - d0cb * q02) + iabs (nq03 - d0cb * q03) +
                iabs (nq11 - d0cb * q11) + iabs (nq12 - d0cb * q12) + iabs (nq13 - d0cb * q13) +
                iabs (nq22 - d0cb * q22) + iabs (nq23 - d0cb * q23) + iabs (nq33 - d0cb * q33)
    let l1n := a.l1Norm; let qe := a.q1Norm + a.err
    let remD3 := remQ + S2SQ * (2 * l1n * qe + qe * qe)
    let qD2 := safeDivCeil remD2 d0sq
    let qD3 := safeDivCeil remD3 d0cb
    let qRem := safeDivCeil (S2SQ * r * r * r) (d0cb * dmin)
    let res : Tm2 := ⟨c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, qD2 + qD3 + qRem⟩
    -- 1: Positivity facts
    have hr_lt : zLt (toZ r) (toZ d0) := zLt_of_iLe_false d0 r hle
    have hl1_nn : zLe (0, 0) (toZ l1n) :=
      zLe_congr (zEq_refl _) (zEq_symm (toZ_sum4_2 _ _ _ _))
        (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (iabs_nonneg _))))
    have hq1_nn : zLe (0, 0) (toZ a.q1Norm) :=
      zLe_congr (zEq_refl _) (zEq_symm (toZ_sum10_2 _ _ _ _ _ _ _ _ _ _))
        (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _)
          (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _) (zLe_add (iabs_nonneg _)
            (zLe_add (iabs_nonneg _) (iabs_nonneg _))))))))))
    have hr_nn : zLe (0, 0) (toZ r) :=
      zLe_congr (zEq_refl _) (zEq_symm (zEq_trans (toZ_add _ a.err) (zAdd_congr (toZ_add _ _) (zEq_refl _))))
        (zLe_add (zLe_add hl1_nn hq1_nn) ha.2.1)
    have hd0_pos : zLt (0, 0) (toZ d0) := zLt_of_le_lt hr_nn hr_lt
    have hdmin_pos : zLt (0, 0) (toZ dmin) :=
      zLt_congr (zEq_refl _) (zEq_symm (toZ_sub d0 r))
        (by dsimp [zLt, zSub]; rw [Nat.zero_add, Nat.add_comm (toZ d0).2 (toZ r).1]; exact hr_lt)
    have hd0sq_eq : zEq (toZ d0sq) (zMul (toZ d0) (toZ d0)) := toZ_mul d0 d0
    have hd0sq_pos : zLt (0, 0) (toZ d0sq) := zLt_congr (zEq_refl _) (zEq_symm hd0sq_eq) (zMul_pos_pos hd0_pos hd0_pos)
    have hd0cb_eq : zEq (toZ d0cb) (zMul (toZ d0sq) (toZ d0)) := toZ_mul d0sq d0
    have hd0cb_pos : zLt (0, 0) (toZ d0cb) := zLt_congr (zEq_refl _) (zEq_symm hd0cb_eq) (zMul_pos_pos hd0sq_pos hd0_pos)
    have hden_pos : zLt (0, 0) (toZ (d0cb * dmin)) :=
      zLt_congr (zEq_refl _) (zEq_symm (toZ_mul d0cb dmin)) (zMul_pos_pos hd0cb_pos hdmin_pos)
    have hs2sq_eq : zEq (toZ S2SQ) (zMul (zOfNat S2_nat) (zOfNat S2_nat)) := rfl
    have hs2sq_nn : zLe (0, 0) (toZ S2SQ) := by dsimp [zLe, toZ]; exact Nat.zero_le _
    let m := zOfNat ctx.M; let m2 := zOfNat (ctx.M * ctx.M); let sm2 := zOfNat (S2_nat * (ctx.M * ctx.M))
    have hm2_pos : zLt (0, 0) m2 := zLt_ofNat_pos (mul_pos2 ctx.hM ctx.hM)
    have hsm2_pos : zLt (0, 0) sm2 := zLt_ofNat_pos (mul_pos2 (by decide : 0 < S2_nat) (mul_pos2 ctx.hM ctx.hM))
    let dm := zMul d m2
    have hdm_pos : zLt (0, 0) dm := zMul_pos_pos ha.1 hm2_pos
    have hdm_nn : zLe (0, 0) dm := zLe_of_zLt hdm_pos
    let X := zMul sm2 n
    let A0 := zMul dm (toZ d0)
    let AL := zMul d (zMul m (a.evalLinPart ctx))
    let AQ := zMul d (a.evalQuadPart ctx)
    let AE := zSub X (zMul d (a.eval ctx))
    let AQE := zSub X (zAdd A0 AL)
    let Δ := zSub X A0
    have hdev : zAbsLe Δ (zMul dm (toZ r)) :=
      zAbsLe_congr (zSub_congr (zEq_refl X) (zEq_symm (zMul_assoc d m2 (toZ d0)))) (zEq_symm (zMul_assoc d m2 (toZ r))) (enc2_dev_bound ha)
    -- 2: Lower bound `dm * dmin ≤ X`, hence `0 < n`!
    have hX_lb : zLe (zMul dm (toZ dmin)) X := by
      have h1 := zLe_add_r A0 hdev.1
      refine zLe_congr ?_ (zAdd_sub_cancel X A0) h1
      exact zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zMul_sub dm (toZ d0) (toZ r))) (zMul_congr (zEq_refl dm) (zEq_symm (toZ_sub d0 r))))
    have hX_pos : zLt (0, 0) X := zLt_of_lt_of_le (zMul_pos_pos hdm_pos hdmin_pos) hX_lb
    have hn_pos : zLt (0, 0) n := zLt_of_mul_pos hsm2_pos (zLt_congr (zEq_symm (zMul_zero_r sm2)) (zEq_refl X) hX_pos)
    obtain ⟨hqD2_nn, hqD2_le⟩ := safeDivCeil_spec remD2 d0sq hd0sq_pos
    obtain ⟨hqD3_nn, hqD3_le⟩ := safeDivCeil_spec remD3 d0cb hd0cb_pos
    obtain ⟨hqRem_nn, hqRem_le⟩ := safeDivCeil_spec (S2SQ * r * r * r) (d0cb * dmin) hden_pos
    have herr_nn : zLe (0, 0) (toZ res.err) :=
      zLe_congr (zEq_refl _) (zEq_symm (zEq_trans (toZ_add _ qRem) (zAdd_congr (toZ_add qD2 qD3) (zEq_refl _))))
        (zLe_add (zLe_add hqD2_nn hqD3_nn) hqRem_nn)
    refine ⟨hn_pos, hn_pos, herr_nn, ?_⟩
    -- 3: Three error bounds (cubic remainder, linear/d0sq rounding+AE, quadratic/d0cb rounding+high)
    let dm2 := zMul dm dm
    have hdm2_nn : zLe (0, 0) dm2 := zMul_nonneg hdm_nn hdm_nn
    -- 3a: Cubic remainder: `|S2SQ * (-Δ³)| ≤ X * dm2 * (d0cb * qRem)`!
    have hCub : zAbsLe (zMul (toZ S2SQ) (zNeg (zMul Δ (zMul Δ Δ))))
                       (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qRem)))) := by
      have hd3 := zAbsLe_mul hdev (zAbsLe_mul hdev hdev)
      have hs := zAbsLe_mul (zAbsLe_nonneg_self hs2sq_nn) (zAbsLe_neg hd3)
      have hR1 : zEq (zMul (toZ S2SQ) (zMul (zMul dm (toZ r)) (zMul (zMul dm (toZ r)) (zMul dm (toZ r)))))
                     (zMul (zMul dm dm2) (toZ (S2SQ * r * r * r))) := by
        have hrr : zEq (zMul (zMul dm (toZ r)) (zMul dm (toZ r))) (zMul dm2 (toZ (r * r))) :=
          zEq_trans (zMul_swap4 dm (toZ r) dm (toZ r)) (zMul_congr (zEq_refl dm2) (zEq_symm (toZ_mul r r)))
        have hrrr : zEq (zMul (zMul dm (toZ r)) (zMul dm2 (toZ (r * r)))) (zMul (zMul dm dm2) (zMul (toZ r) (toZ (r * r)))) :=
          zMul_swap4 dm (toZ r) dm2 (toZ (r * r))
        refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) hrr) hrrr)) ?_
        refine zEq_trans (zMul_swap_mid (toZ S2SQ) (zMul dm dm2) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zEq_symm (zMul_assoc (toZ S2SQ) (toZ r) _)) (zEq_trans (zMul_congr (zEq_symm (toZ_mul S2SQ r)) (toZ_mul r r)) ?_)
        exact zEq_trans (zEq_symm (zMul_assoc _ (toZ r) (toZ r)))
          (zEq_trans (zMul_congr (zEq_symm (toZ_mul _ r)) (zEq_refl _)) (zEq_symm (toZ_mul _ r)))
      have hle1 : zLe (zMul (zMul dm dm2) (toZ (S2SQ * r * r * r)))
                      (zMul (zMul dm (toZ dmin)) (zMul dm2 (zMul (toZ d0cb) (toZ qRem)))) := by
        have h1 := zMul_le_mul_nonneg (zMul_nonneg hdm_nn hdm2_nn) hqRem_le
        refine zLe_congr (zEq_refl _) ?_ h1
        refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (toZ_mul d0cb dmin) (zEq_refl _)) (zMul_assoc (toZ d0cb) (toZ dmin) _))) ?_
        refine zEq_trans (zMul_congr (zEq_refl _) (zMul_swap_mid (toZ d0cb) (toZ dmin) _)) ?_
        exact zEq_trans (zMul_assoc dm dm2 _) (zEq_trans (zMul_congr (zEq_refl dm) (zMul_swap_mid dm2 (toZ dmin) _)) (zEq_symm (zMul_assoc dm (toZ dmin) _)))
      have hle2 : zLe (zMul (zMul dm (toZ dmin)) (zMul dm2 (zMul (toZ d0cb) (toZ qRem))))
                      (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qRem)))) :=
        zLe_congr (zMul_comm _ _) (zMul_comm _ _)
          (zMul_le_mul_nonneg (zMul_nonneg hdm2_nn (zMul_nonneg (zLe_of_zLt hd0cb_pos) hqRem_nn)) hX_lb)
      exact zAbsLe_trans (zAbsLe_congr (zEq_refl _) hR1 hs) (zLe_trans hle1 hle2)
    -- 3b: `remD2` term (const + linear rounding + AE):
    let LresLin := zAdd (zMul m2 (toZ c)) (zMul m (evalLin4 ctx l0 l1 l2 l3))
    have hE2_in_bound : zAbsLe (zSub (zSub (zMul (toZ S2SQ) A0) (zMul (toZ S2SQ) AL))
                                     (zAdd (zMul (toZ S2SQ) AE) (zMul (zMul d (toZ d0sq)) LresLin)))
                               (zMul dm (toZ remD2)) := by
      -- Bound const term `dm * d0 * (S2SQ - d0 * c)` directly without Int iabs-eq!
      have hc_b : zAbsLe (zSub (zMul (toZ S2SQ) A0) (zMul (zMul d (toZ d0sq)) (zMul m2 (toZ c))))
                         (zMul dm (toZ (d0 * iabs (S2SQ - d0 * c)))) := by
        have hb := zAbsLe_mul (zAbsLe_nonneg_self hdm_nn)
                     (zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hd0_pos)) (zAbsLe_iabs (S2SQ - d0 * c)))
        refine zAbsLe_congr ?_ (zMul_congr (zEq_refl dm) (zEq_symm (toZ_mul d0 _))) hb
        refine zEq_trans (zMul_congr (zEq_refl dm) (zMul_congr (zEq_refl (toZ d0)) (zEq_trans (toZ_sub _ _) (zSub_congr (zEq_refl _) (toZ_mul d0 c))))) ?_
        refine zEq_trans (zMul_congr (zEq_refl dm) (zMul_sub (toZ d0) _ _)) (zEq_trans (zMul_sub dm _ _) (zSub_congr ?_ ?_))
        · exact zEq_trans (zMul_congr (zEq_refl dm) (zMul_comm (toZ d0) (toZ S2SQ))) (zMul_swap_mid dm (toZ S2SQ) (toZ d0))
        · exact zEq_trans (zMul_congr (zEq_refl dm) (zEq_trans (zEq_symm (zMul_assoc (toZ d0) (toZ d0) (toZ c))) (zMul_congr (zEq_symm hd0sq_eq) (zEq_refl _))))
            (zEq_trans (zMul_assoc d m2 _) (zEq_trans (zMul_congr (zEq_refl d) (zMul_swap_mid m2 (toZ d0sq) (toZ c))) (zEq_symm (zMul_assoc d (toZ d0sq) _))))
      -- Bound linear term `d * m * (evalLin4(nl) - d0sq * evalLin4(l))`:
      have hl_b : zAbsLe (zSub (zNeg (zMul (toZ S2SQ) AL)) (zMul (zMul d (toZ d0sq)) (zMul m (evalLin4 ctx l0 l1 l2 l3))))
                         (zMul dm (toZ (iabs (nl0 - d0sq * l0) + iabs (nl1 - d0sq * l1) + iabs (nl2 - d0sq * l2) + iabs (nl3 - d0sq * l3)))) := by
        have hm_nn : zLe (0, 0) m := zLe_of_zLt (zLt_ofNat_pos ctx.hM)
        have hb := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt ha.1))
                     (zAbsLe_mul (zAbsLe_nonneg_self hm_nn) (evalLin4_bound ctx (nl0 - d0sq * l0) (nl1 - d0sq * l1) (nl2 - d0sq * l2) (nl3 - d0sq * l3)))
        refine zAbsLe_congr ?_ ?_ hb
        · have hsub := evalLin4_sub ctx nl0 nl1 nl2 nl3 (d0sq * l0) (d0sq * l1) (d0sq * l2) (d0sq * l3)
          have hsc : zEq (evalLin4 ctx (d0sq * l0) (d0sq * l1) (d0sq * l2) (d0sq * l3)) (zMul (toZ d0sq) (evalLin4 ctx l0 l1 l2 l3)) := by
            have hm (x : Int) : zEq (toZ (d0sq * x)) (toZ (x * d0sq)) := zEq_trans (toZ_mul d0sq x) (zEq_trans (zMul_comm _ _) (zEq_symm (toZ_mul x d0sq)))
            exact zEq_trans (zAdd_congr (zMul_congr (hm l0) (zEq_refl _)) (zAdd_congr (zMul_congr (hm l1) (zEq_refl _))
              (zAdd_congr (zMul_congr (hm l2) (zEq_refl _)) (zMul_congr (hm l3) (zEq_refl _))))) (evalLin4_scale ctx d0sq l0 l1 l2 l3)
          have hneg_lin (x : Int) (v : Z) : zEq (zMul (toZ (-(S2SQ * x))) v) (zNeg (zMul (toZ S2SQ) (zMul (toZ x) v))) :=
            zEq_trans (zMul_congr (zEq_trans (toZ_neg _) (zNeg_congr (toZ_mul S2SQ x))) (zEq_refl v))
              (zEq_trans (zMul_neg_l _ v) (zNeg_congr (zMul_assoc (toZ S2SQ) (toZ x) v)))
          have hna (u v : Z) : zEq (zAdd (zNeg u) (zNeg v)) (zNeg (zAdd u v)) := rfl
          have hnl : zEq (evalLin4 ctx nl0 nl1 nl2 nl3) (zNeg (zMul (toZ S2SQ) (a.evalLinPart ctx))) := by
            dsimp [evalLin4, Tm2.evalLinPart]
            refine zEq_trans (zAdd_congr (hneg_lin a.l0 ctx.t0) (zAdd_congr (hneg_lin a.l1 ctx.t1) (zAdd_congr (hneg_lin a.l2 ctx.t2) (hneg_lin a.l3 ctx.t3)))) ?_
            refine zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zEq_trans (hna _ _) (zNeg_congr (zEq_symm (zMul_add (toZ S2SQ) _ _)))))) ?_
            refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (hna _ _) (zNeg_congr (zEq_symm (zMul_add (toZ S2SQ) _ _))))) ?_
            exact zEq_trans (hna _ _) (zNeg_congr (zEq_symm (zMul_add (toZ S2SQ) _ _)))
          refine zEq_trans (zMul_congr (zEq_refl d) (zEq_trans (zMul_congr (zEq_refl m) (zEq_trans hsub (zSub_congr hnl hsc))) (zMul_sub m _ _))) ?_
          exact zEq_trans (zMul_sub d _ _) (zSub_congr
            (zEq_trans (zMul_congr (zEq_refl d) (zEq_trans (zMul_neg_r m _) (zNeg_congr (zMul_swap_mid m (toZ S2SQ) _))))
              (zEq_trans (zMul_neg_r d _) (zNeg_congr (zMul_swap_mid d (toZ S2SQ) _))))
            (zEq_trans (zMul_congr (zEq_refl d) (zMul_swap_mid m (toZ d0sq) _)) (zEq_symm (zMul_assoc d (toZ d0sq) _))))
        · exact zEq_trans (zMul_congr (zEq_refl d) (zEq_trans (zEq_symm (zMul_assoc m m _)) (zMul_congr (zMul_ofNat ctx.M ctx.M) (zEq_refl _))))
            (zEq_symm (zMul_assoc d m2 _))
      have hAE_b : zAbsLe (zNeg (zMul (toZ S2SQ) AE)) (zMul dm (toZ (S2SQ * a.err))) := by
        have h1 := zAbsLe_mul (zAbsLe_nonneg_self hs2sq_nn) (zAbsLe_neg ha.2.2)
        exact zAbsLe_congr (zMul_neg_r (toZ S2SQ) AE)
          (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (zMul_assoc d m2 _)))
            (zEq_trans (zMul_swap_mid (toZ S2SQ) dm (toZ a.err)) (zMul_congr (zEq_refl dm) (zEq_symm (toZ_mul S2SQ a.err))))) h1
      have hsum := zAbsLe_add (zAbsLe_add hc_b hl_b) hAE_b
      refine zAbsLe_congr ?_ ?_ hsum
      · have hsub_add_neg (u v w : Z) : zEq (zAdd (zSub u v) (zNeg w)) (zSub u (zAdd w v)) := by
          dsimp [zEq, zAdd, zSub, zNeg]
          rw [Nat.add_comm w.2 v.2, Nat.add_assoc u.1 v.2 w.2, Nat.add_comm w.1 v.1, Nat.add_assoc u.2 v.1 w.1]
        have hcl : zEq (zAdd (zSub (zMul (toZ S2SQ) A0) (zMul (zMul d (toZ d0sq)) (zMul m2 (toZ c))))
                             (zSub (zNeg (zMul (toZ S2SQ) AL)) (zMul (zMul d (toZ d0sq)) (zMul m (evalLin4 ctx l0 l1 l2 l3)))))
                       (zSub (zSub (zMul (toZ S2SQ) A0) (zMul (toZ S2SQ) AL)) (zMul (zMul d (toZ d0sq)) LresLin)) :=
          zEq_trans (zEq_add_sub_sub _ _ _ _) (zSub_congr (rfl : zEq (zAdd _ (zNeg _)) (zSub _ _)) (zEq_symm (zMul_add (zMul d (toZ d0sq)) _ _)))
        exact zEq_trans (zAdd_congr hcl (zEq_refl _)) (hsub_add_neg _ _ _)
      · refine zEq_trans (zAdd_congr (zEq_symm (zMul_add dm _ _)) (zEq_refl _)) (zEq_trans (zEq_symm (zMul_add dm _ _)) (zMul_congr (zEq_refl dm) ?_))
        exact zEq_trans (zAdd_congr (zEq_trans (zAdd_congr (zEq_refl _) (toZ_sum4_2 _ _ _ _)) (zEq_symm (toZ_sum5_2 _ _ _ _ _))) (zEq_refl _))
          (zEq_symm (toZ_add _ _))
    have hE2 : zAbsLe (zMul X (zMul A0 (zSub (zSub (zMul (toZ S2SQ) A0) (zMul (toZ S2SQ) AL))
                                             (zAdd (zMul (toZ S2SQ) AE) (zMul (zMul d (toZ d0sq)) LresLin)))))
                      (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qD2)))) := by
      have h1 := zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hX_pos)) (zAbsLe_mul (zAbsLe_nonneg_self (zMul_nonneg hdm_nn (zLe_of_zLt hd0_pos))) hE2_in_bound)
      have hle := zMul_le_mul_nonneg (zLe_of_zLt hX_pos)
        (zMul_le_mul_nonneg (zMul_nonneg hdm2_nn (zLe_of_zLt hd0_pos)) hqD2_le)
      refine zAbsLe_trans (zAbsLe_congr (zEq_refl _) ?_ h1) (zLe_congr (zEq_refl _) ?_ hle)
      · exact zMul_congr (zEq_refl X)
          (zEq_trans (zMul_swap4 dm (toZ d0) dm (toZ remD2)) (zEq_symm (zMul_assoc dm2 (toZ d0) (toZ remD2))))
      · refine zMul_congr (zEq_refl X) (zEq_trans (zMul_assoc dm2 (toZ d0) _) (zMul_congr (zEq_refl dm2) ?_))
        exact zEq_trans (zEq_symm (zMul_assoc (toZ d0) (toZ d0sq) _)) (zMul_congr (zEq_trans (zMul_comm (toZ d0) (toZ d0sq)) (zEq_symm hd0cb_eq)) (zEq_refl _))
    -- 3c: `remD3` term (quadratic rounding + `S2SQ*(2*AL*AQE + AQE²)`):
    let Qres := evalQuad10 ctx q00 q01 q02 q03 q11 q12 q13 q22 q23 q33
    have hE3_in : zAbsLe (zAdd (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL)))
                                     (zMul (zMul dm (zMul d (toZ d0cb))) Qres))
                               (zMul (toZ S2SQ) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE))))
                         (zMul dm2 (toZ remD3)) := by
      have hq_num : zEq (zMul (zMul dm d) (evalQuad10 ctx nq00 nq01 nq02 nq03 nq11 nq12 nq13 nq22 nq23 nq33))
                        (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL))) := by
        have hq_sp : zEq (evalQuad10 ctx nq00 nq01 nq02 nq03 nq11 nq12 nq13 nq22 nq23 nq33)
                         (zAdd (zNeg (zMul (toZ (S2SQ * d0)) (a.evalQuadPart ctx)))
                               (zMul (toZ S2SQ) (zMul (a.evalLinPart ctx) (a.evalLinPart ctx)))) := by
          refine zEq_trans (evalQuad10_add ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (zAdd_congr ?_ ?_)
          · have hneg1 (x : Int) : zEq (toZ (-(S2SQ * d0 * x))) (toZ ((-(S2SQ * d0)) * x)) :=
              zEq_trans (toZ_neg _) (zEq_trans (zNeg_congr (toZ_mul (S2SQ * d0) x))
                (zEq_trans (zEq_symm (zMul_neg_l _ _)) (zEq_trans (zMul_congr (zEq_symm (toZ_neg _)) (zEq_refl _)) (zEq_symm (toZ_mul _ x)))))
            have hneg_all : zEq (evalQuad10 ctx (-(S2SQ * d0 * a.q00)) (-(S2SQ * d0 * a.q01)) (-(S2SQ * d0 * a.q02)) (-(S2SQ * d0 * a.q03))
                                                (-(S2SQ * d0 * a.q11)) (-(S2SQ * d0 * a.q12)) (-(S2SQ * d0 * a.q13))
                                                (-(S2SQ * d0 * a.q22)) (-(S2SQ * d0 * a.q23)) (-(S2SQ * d0 * a.q33)))
                                (evalQuad10 ctx ((-(S2SQ * d0)) * a.q00) ((-(S2SQ * d0)) * a.q01) ((-(S2SQ * d0)) * a.q02) ((-(S2SQ * d0)) * a.q03)
                                                ((-(S2SQ * d0)) * a.q11) ((-(S2SQ * d0)) * a.q12) ((-(S2SQ * d0)) * a.q13)
                                                ((-(S2SQ * d0)) * a.q22) ((-(S2SQ * d0)) * a.q23) ((-(S2SQ * d0)) * a.q33)) :=
              zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _)) (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _))
                (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _)) (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _))
                  (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _)) (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _))
                    (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _)) (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _))
                      (zAdd_congr (zMul_congr (hneg1 _) (zEq_refl _)) (zMul_congr (hneg1 _) (zEq_refl _))))))))))
            exact zEq_trans hneg_all (zEq_trans (evalQuad10_scale_l ctx (-(S2SQ * d0)) _ _ _ _ _ _ _ _ _ _)
              (zEq_trans (zMul_congr (toZ_neg _) (zEq_refl _)) (zMul_neg_l _ _)))
          · have h2s (x y : Int) : zEq (toZ (2 * S2SQ * (x * y))) (toZ (S2SQ * (2 * (x * y)))) :=
              zEq_trans (toZ_mul (2 * S2SQ) (x * y)) (zEq_trans (zMul_congr (toZ_mul 2 S2SQ) (zEq_refl _))
                (zEq_trans (zMul_assoc (toZ 2) (toZ S2SQ) (toZ (x * y)))
                  (zEq_trans (zMul_swap_mid (toZ 2) (toZ S2SQ) (toZ (x * y)))
                    (zEq_trans (zMul_congr (zEq_refl _) (zEq_symm (toZ_mul 2 (x * y)))) (zEq_symm (toZ_mul S2SQ _))))))
            have hnorm : zEq (evalQuad10 ctx (S2SQ * (a.l0 * a.l0)) (2 * S2SQ * (a.l0 * a.l1)) (2 * S2SQ * (a.l0 * a.l2)) (2 * S2SQ * (a.l0 * a.l3))
                                             (S2SQ * (a.l1 * a.l1)) (2 * S2SQ * (a.l1 * a.l2)) (2 * S2SQ * (a.l1 * a.l3))
                                             (S2SQ * (a.l2 * a.l2)) (2 * S2SQ * (a.l2 * a.l3)) (S2SQ * (a.l3 * a.l3)))
                             (evalQuad10 ctx (S2SQ * (a.l0 * a.l0)) (S2SQ * (2 * (a.l0 * a.l1))) (S2SQ * (2 * (a.l0 * a.l2))) (S2SQ * (2 * (a.l0 * a.l3)))
                                             (S2SQ * (a.l1 * a.l1)) (S2SQ * (2 * (a.l1 * a.l2))) (S2SQ * (2 * (a.l1 * a.l3)))
                                             (S2SQ * (a.l2 * a.l2)) (S2SQ * (2 * (a.l2 * a.l3))) (S2SQ * (a.l3 * a.l3))) :=
              zAdd_congr (zEq_refl _) (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _))
                (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _)) (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _))
                  (zAdd_congr (zEq_refl _) (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _))
                    (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _)) (zAdd_congr (zEq_refl _)
                      (zAdd_congr (zMul_congr (h2s _ _) (zEq_refl _)) (zEq_refl _)))))))))
            exact zEq_trans hnorm (zEq_trans (evalQuad10_scale_l ctx S2SQ _ _ _ _ _ _ _ _ _ _)
              (zMul_congr (zEq_refl _) (zEq_symm (evalLin4_sq ctx a.l0 a.l1 a.l2 a.l3))))
        refine zEq_trans (zMul_congr (zEq_refl _) hq_sp) (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_))
        · refine zEq_trans (zMul_neg_r _ _) (zNeg_congr ?_)
          exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (toZ_mul S2SQ d0) (zEq_refl _)) (zMul_assoc (toZ S2SQ) (toZ d0) _)))
            (zEq_trans (zMul_swap_mid (zMul dm d) (toZ S2SQ) _)
              (zMul_congr (zEq_refl _) (zMul_swap4 dm d (toZ d0) (a.evalQuadPart ctx))))
        · refine zEq_trans (zMul_swap_mid (zMul dm d) (toZ S2SQ) _) (zMul_congr (zEq_refl _) ?_)
          have hdmd : zEq (zMul dm d) (zMul (zMul d m) (zMul d m)) :=
            zEq_trans (zMul_congr (zMul_congr (zEq_refl d) (zEq_symm (zMul_ofNat ctx.M ctx.M))) (zEq_refl d))
              (zEq_trans (zMul_assoc d (zMul m m) d)
                (zEq_trans (zMul_congr (zEq_refl d) (zEq_trans (zMul_assoc m m d) (zMul_congr (zEq_refl m) (zMul_comm m d))))
                  (zEq_symm (zMul_assoc d m (zMul d m)))))
          exact zEq_trans (zMul_congr hdmd (zEq_refl _))
            (zEq_trans (zMul_swap4 (zMul d m) (zMul d m) _ _) (zMul_congr (zMul_assoc d m _) (zMul_assoc d m _)))
      have hq_rnd := zAbsLe_mul (zAbsLe_nonneg_self (zMul_nonneg hdm_nn (zLe_of_zLt ha.1)))
        (round_tm2_quad_bound ctx d0cb nq00 nq01 nq02 nq03 nq11 nq12 nq13 nq22 nq23 nq33 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33)
      have hq_rnd' : zAbsLe (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL)))
                                  (zMul (zMul dm (zMul d (toZ d0cb))) Qres))
                            (zMul dm2 (toZ remQ)) := by
        refine zAbsLe_congr ?_ ?_ hq_rnd
        · exact zEq_trans (zMul_sub (zMul dm d) _ _) (zSub_congr hq_num (zEq_trans (zEq_symm (zMul_assoc (zMul dm d) (toZ d0cb) Qres))
            (zMul_congr (zMul_assoc dm d (toZ d0cb)) (zEq_refl Qres))))
        · exact zEq_trans (zEq_symm (zMul_assoc (zMul dm d) m2 _)) (zMul_congr (zMul_assoc dm d m2) (zEq_refl _))
      have hAL_b : zAbsLe AL (zMul dm (toZ l1n)) :=
        zAbsLe_congr (zEq_refl _) (zEq_symm (zMul_assoc d m2 (toZ l1n))) (enc2_al_bound ha)
      have hAQE_b : zAbsLe AQE (zMul dm (toZ qe)) :=
        zAbsLe_congr (zSub_congr (zEq_refl X) (zAdd_congr (zEq_symm (zMul_assoc d m2 (toZ d0))) (zEq_refl AL)))
          (zEq_symm (zMul_assoc d m2 (toZ qe))) (enc2_qe_bound ha)
      have hhi1 : zAbsLe (zMul (2, 0) (zMul AL AQE)) (zMul dm2 (toZ (2 * l1n * qe))) := by
        have h1 := zAbsLe_mul (zAbsLe_nonneg_self (by dsimp [zLe]; exact Nat.zero_le _ : zLe (0, 0) (2, 0))) (zAbsLe_mul hAL_b hAQE_b)
        refine zAbsLe_congr (zEq_refl _) ?_ h1
        exact zEq_trans (zMul_congr (zEq_refl _) (zMul_swap4 dm (toZ l1n) dm (toZ qe)))
          (zEq_trans (zMul_swap_mid (2, 0) dm2 _) (zMul_congr (zEq_refl dm2)
            (zEq_trans (zEq_symm (zMul_assoc (toZ 2) (toZ l1n) (toZ qe)))
              (zEq_trans (zMul_congr (zEq_symm (toZ_mul 2 l1n)) (zEq_refl _)) (zEq_symm (toZ_mul (2 * l1n) qe))))))
      have hhi2 : zAbsLe (zMul AQE AQE) (zMul dm2 (toZ (qe * qe))) :=
        zAbsLe_congr (zEq_refl _) (zEq_trans (zMul_swap4 dm (toZ qe) dm (toZ qe)) (zMul_congr (zEq_refl dm2) (zEq_symm (toZ_mul qe qe))))
          (zAbsLe_mul hAQE_b hAQE_b)
      have hhi := zAbsLe_mul (zAbsLe_nonneg_self hs2sq_nn) (zAbsLe_add hhi1 hhi2)
      have hhi' : zAbsLe (zMul (toZ S2SQ) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE)))
                         (zMul dm2 (toZ (S2SQ * (2 * l1n * qe + qe * qe)))) := by
        refine zAbsLe_congr (zEq_refl _) ?_ hhi
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_add dm2 _ _)) (zMul_congr (zEq_refl dm2) (zEq_symm (toZ_add _ _)))))
          (zEq_trans (zMul_swap_mid (toZ S2SQ) dm2 _) (zMul_congr (zEq_refl dm2) (zEq_symm (toZ_mul S2SQ _))))
      exact zAbsLe_congr (zEq_refl _)
        (zEq_trans (zEq_symm (zMul_add dm2 _ _)) (zMul_congr (zEq_refl dm2) (zEq_symm (toZ_add _ _))))
        (zAbsLe_add hq_rnd' hhi')
    have hE3 : zAbsLe (zMul X (zAdd (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL)))
                                          (zMul (zMul dm (zMul d (toZ d0cb))) Qres))
                                    (zMul (toZ S2SQ) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE)))))
                      (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qD3)))) :=
      zAbsLe_trans (zAbsLe_mul (zAbsLe_nonneg_self (zLe_of_zLt hX_pos)) hE3_in)
        (zMul_le_mul_nonneg (zLe_of_zLt hX_pos) (zMul_le_mul_nonneg hdm2_nn hqD3_le))
    -- 4: Master 3rd-order identity:
    -- `hCub + hE2 + hE3 = (dm * (d * d0cb * sm2)) * (sm2 * d - n * res.eval)`!
    let K := zMul dm (zMul d (zMul (toZ d0cb) sm2))
    have hK_pos : zLt (0, 0) K := zMul_pos_pos hdm_pos (zMul_pos_pos ha.1 (zMul_pos_pos hd0cb_pos hsm2_pos))
    have hSum3 := zAbsLe_add hCub (zAbsLe_add hE2 hE3)
    have hR_tot : zEq (zAdd (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qRem))))
                            (zAdd (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qD2))))
                                  (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ qD3))))))
                      (zMul K (zMul n (zMul m2 (toZ res.err)))) := by
      have fac (u v : Z) : zEq (zAdd (zMul X (zMul dm2 (zMul (toZ d0cb) u))) (zMul X (zMul dm2 (zMul (toZ d0cb) v))))
                               (zMul X (zMul dm2 (zMul (toZ d0cb) (zAdd u v)))) :=
        zEq_trans (zEq_symm (zMul_add X _ _)) (zMul_congr (zEq_refl X) (zEq_trans (zEq_symm (zMul_add dm2 _ _)) (zMul_congr (zEq_refl dm2) (zEq_symm (zMul_add (toZ d0cb) u v)))))
      refine zEq_trans (zAdd_congr (zEq_refl _) (fac _ _)) (zEq_trans (fac _ _) ?_)
      have herr_eq : zEq (zAdd (toZ qRem) (zAdd (toZ qD2) (toZ qD3))) (toZ res.err) :=
        zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_congr (zEq_symm (toZ_add qD2 qD3)) (zEq_refl _)) (zEq_symm (toZ_add _ qRem)))
      refine zEq_trans (zMul_congr (zEq_refl X) (zMul_congr (zEq_refl dm2) (zMul_congr (zEq_refl _) herr_eq))) ?_
      -- Rewrite `X * (dm2 * (d0cb * err)) = (dm * (d * (d0cb * sm2))) * (n * (m2 * err))`!
      have hX_rearr : zEq (zMul X (zMul dm2 (zMul (toZ d0cb) (toZ res.err))))
                          (zMul K (zMul n (zMul m2 (toZ res.err)))) := by
        -- X * ((dm * (d * m2)) * (d0cb * err)) = (dm * (d * (d0cb * sm2))) * (n * (m2 * err))
        have h1 : zEq (zMul (zMul dm (zMul d m2)) (zMul (toZ d0cb) (toZ res.err)))
                      (zMul (zMul dm (zMul d (toZ d0cb))) (zMul m2 (toZ res.err))) :=
          zEq_trans (zMul_assoc dm (zMul d m2) _)
            (zEq_trans (zMul_congr (zEq_refl dm)
              (zEq_trans (zMul_assoc d m2 _)
                (zEq_trans (zMul_congr (zEq_refl d) (zMul_swap_mid m2 (toZ d0cb) (toZ res.err)))
                  (zEq_symm (zMul_assoc d (toZ d0cb) _)))))
              (zEq_symm (zMul_assoc dm (zMul d (toZ d0cb)) _)))
        refine zEq_trans (zMul_congr (zEq_refl X) h1) ?_
        refine zEq_trans (zMul_swap4 sm2 n (zMul dm (zMul d (toZ d0cb))) (zMul m2 (toZ res.err))) ?_
        refine zMul_congr ?_ (zEq_refl _)
        exact zEq_trans (zMul_comm sm2 _)
          (zEq_trans (zMul_assoc dm (zMul d (toZ d0cb)) sm2)
            (zMul_congr (zEq_refl dm) (zMul_assoc d (toZ d0cb) sm2)))
      exact hX_rearr
    have hL_tot : zEq (zAdd (zMul (toZ S2SQ) (zNeg (zMul Δ (zMul Δ Δ))))
                            (zAdd (zMul X (zMul A0 (zSub (zSub (zMul (toZ S2SQ) A0) (zMul (toZ S2SQ) AL))
                                                         (zAdd (zMul (toZ S2SQ) AE) (zMul (zMul d (toZ d0sq)) LresLin)))))
                                  (zMul X (zAdd (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL)))
                                                      (zMul (zMul dm (zMul d (toZ d0cb))) Qres))
                                                (zMul (toZ S2SQ) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE)))))))
                      (zMul K (zSub (zMul sm2 d) (zMul n (res.eval ctx)))) := by
      -- Step A: Combine the two `X * (...)` terms into `X * (S2SQ * (A0² - A0*Δ + Δ²) - (dm*d*d0cb) * res.eval)`!
      have hAQE_eq : zEq (zAdd AE AQ) AQE := by
        have hevA : zEq (zMul d (a.eval ctx)) (zAdd (zAdd A0 AL) AQ) :=
          zEq_trans (zMul_add d _ _) (zEq_trans (zAdd_congr (zEq_symm (zMul_assoc d m2 (toZ d0))) (zMul_add d _ _)) (zEq_symm (zAdd_assoc _ _ _)))
        have h1 : zEq (zSub (zMul d (a.eval ctx)) (zAdd A0 AL)) AQ := zEq_trans (zSub_congr hevA (zEq_refl _)) (zSub_add_cancel_l _ _)
        exact zEq_trans (zAdd_congr (zEq_refl AE) (zEq_symm h1)) (zEq_symm (zSub_eq_add_sub X _ _))
      have hΔ_eq : zEq (zAdd AL AQE) Δ := by
        have h1 : zEq (zSub (zAdd A0 AL) A0) AL := zSub_add_cancel_l A0 AL
        exact zEq_trans (zAdd_comm AL AQE) (zEq_trans (zAdd_congr (zEq_refl AQE) (zEq_symm h1)) (zEq_symm (zSub_eq_add_sub X (zAdd A0 AL) A0)))
      have hA0_Lres : zEq (zMul A0 (zMul (zMul d (toZ d0sq)) LresLin)) (zMul (zMul dm (zMul d (toZ d0cb))) LresLin) := by
        refine zEq_trans (zMul_assoc dm (toZ d0) _) (zEq_trans (zMul_congr (zEq_refl dm) ?_) (zEq_symm (zMul_assoc dm (zMul d (toZ d0cb)) LresLin)))
        refine zEq_trans (zEq_symm (zMul_assoc (toZ d0) (zMul d (toZ d0sq)) LresLin)) (zMul_congr ?_ (zEq_refl LresLin))
        exact zEq_trans (zMul_swap_mid (toZ d0) d (toZ d0sq)) (zMul_congr (zEq_refl d) (zEq_trans (zMul_comm (toZ d0) (toZ d0sq)) (zEq_symm hd0cb_eq)))
      have hE2_exp : zEq (zMul A0 (zSub (zSub (zMul (toZ S2SQ) A0) (zMul (toZ S2SQ) AL))
                                        (zAdd (zMul (toZ S2SQ) AE) (zMul (zMul d (toZ d0sq)) LresLin))))
                         (zSub (zSub (zMul (toZ S2SQ) (zMul A0 A0))
                                     (zMul (toZ S2SQ) (zAdd (zMul A0 AL) (zMul A0 AE))))
                               (zMul (zMul dm (zMul d (toZ d0cb))) LresLin)) := by
        have hm1 (u : Z) : zEq (zMul A0 (zMul (toZ S2SQ) u)) (zMul (toZ S2SQ) (zMul A0 u)) := zMul_swap_mid A0 (toZ S2SQ) u
        have hsub3 (p q r s : Z) : zEq (zSub (zSub p q) (zAdd r s)) (zSub (zSub p (zAdd q r)) s) := by
          dsimp [zEq, zAdd, zSub]
          rw [Nat.add_assoc p.1 q.2 (r.2 + s.2), ← Nat.add_assoc q.2 r.2 s.2,
              Nat.add_assoc p.2 q.1 (r.1 + s.1), ← Nat.add_assoc q.1 r.1 s.1,
              ← Nat.add_assoc p.1 (q.2 + r.2) s.2, ← Nat.add_assoc p.2 (q.1 + r.1) s.1]
        refine zEq_trans (zMul_sub A0 _ _) (zEq_trans (zSub_congr (zEq_trans (zMul_sub A0 _ _) (zSub_congr (hm1 A0) (hm1 AL)))
          (zEq_trans (zMul_add A0 _ _) (zAdd_congr (hm1 AE) hA0_Lres))) ?_)
        exact zEq_trans (hsub3 _ _ _ _) (zSub_congr (zSub_congr (zEq_refl _) (zEq_symm (zMul_add (toZ S2SQ) _ _))) (zEq_refl _))
      have hE3_exp : zEq (zAdd (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul AL AL)))
                                     (zMul (zMul dm (zMul d (toZ d0cb))) Qres))
                               (zMul (toZ S2SQ) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE))))
                         (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul Δ Δ)))
                               (zMul (zMul dm (zMul d (toZ d0cb))) Qres)) := by
        have hsq : zEq (zAdd (zMul AL AL) (zAdd (zMul (2, 0) (zMul AL AQE)) (zMul AQE AQE))) (zMul Δ Δ) := by
          have h2 : zEq (zMul (2, 0) (zMul AL AQE)) (zAdd (zMul AL AQE) (zMul AQE AL)) :=
            zEq_trans (zEq_trans (zAdd_mul (1, 0) (1, 0) (zMul AL AQE)) (zAdd_congr (zMul_one_l _) (zMul_one_l _)))
              (zAdd_congr (zEq_refl _) (zMul_comm AL AQE))
          have hexp : zEq (zMul (zAdd AL AQE) (zAdd AL AQE))
                          (zAdd (zMul AL AL) (zAdd (zAdd (zMul AL AQE) (zMul AQE AL)) (zMul AQE AQE))) :=
            zEq_trans (zAdd_mul AL AQE _) (zEq_trans (zAdd_congr (zMul_add AL AL AQE) (zMul_add AQE AL AQE))
              (zEq_trans (zAdd_assoc (zMul AL AL) (zMul AL AQE) _) (zAdd_congr (zEq_refl _) (zEq_symm (zAdd_assoc _ _ _)))))
          exact zEq_trans (zAdd_congr (zEq_refl _) (zAdd_congr h2 (zEq_refl _))) (zEq_trans (zEq_symm hexp) (zMul_congr hΔ_eq hΔ_eq))
        have hsub_add_r (u v w : Z) : zEq (zAdd (zSub u v) w) (zSub (zAdd u w) v) := by
          dsimp [zEq, zAdd, zSub]
          rw [Nat.add_assoc u.1 v.2 w.1, Nat.add_comm v.2 w.1, ← Nat.add_assoc u.1 w.1 v.2,
              Nat.add_assoc u.2 v.1 w.2, Nat.add_comm v.1 w.2, ← Nat.add_assoc u.2 w.2 v.1]
        refine zEq_trans (hsub_add_r _ _ _) (zSub_congr ?_ (zEq_refl _))
        exact zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_add (toZ S2SQ) _ _)) (zMul_congr (zEq_refl _) hsq)))
      have hE23_in : zEq (zAdd (zSub (zSub (zMul (toZ S2SQ) (zMul A0 A0))
                                           (zMul (toZ S2SQ) (zAdd (zMul A0 AL) (zMul A0 AE))))
                                     (zMul (zMul dm (zMul d (toZ d0cb))) LresLin))
                               (zSub (zAdd (zNeg (zMul (toZ S2SQ) (zMul A0 AQ))) (zMul (toZ S2SQ) (zMul Δ Δ)))
                                     (zMul (zMul dm (zMul d (toZ d0cb))) Qres)))
                         (zSub (zMul (toZ S2SQ) (zAdd (zSub (zMul A0 A0) (zMul A0 Δ)) (zMul Δ Δ)))
                               (zMul (zMul dm (zMul d (toZ d0cb))) (res.eval ctx))) := by
        refine zEq_trans (zEq_add_sub_sub _ _ _ _) (zSub_congr ?_ ?_)
        · have hre (a1 a2 a3 a4 : Z) : zEq (zAdd (zSub a1 a2) (zAdd (zNeg a3) a4)) (zAdd (zSub a1 (zAdd a2 a3)) a4) := by
            dsimp [zEq, zAdd, zSub, zNeg]
            rw [Nat.add_assoc a1.1 a2.2 (a3.2 + a4.1), ← Nat.add_assoc a2.2 a3.2 a4.1, Nat.add_comm (a2.2 + a3.2) a4.1,
                ← Nat.add_assoc a1.1 a4.1 (a2.2 + a3.2), Nat.add_comm a1.1 a4.1, Nat.add_assoc a4.1 a1.1 (a2.2 + a3.2),
                Nat.add_comm a4.1 (a1.1 + (a2.2 + a3.2)),
                Nat.add_assoc a1.2 a2.1 (a3.1 + a4.2), ← Nat.add_assoc a2.1 a3.1 a4.2, Nat.add_comm (a2.1 + a3.1) a4.2,
                ← Nat.add_assoc a1.2 a4.2 (a2.1 + a3.1), Nat.add_comm a1.2 a4.2, Nat.add_assoc a4.2 a1.2 (a2.1 + a3.1),
                Nat.add_comm a4.2 (a1.2 + (a2.1 + a3.1))]
          have hA0Δ : zEq (zAdd (zMul (toZ S2SQ) (zAdd (zMul A0 AL) (zMul A0 AE))) (zMul (toZ S2SQ) (zMul A0 AQ)))
                          (zMul (toZ S2SQ) (zMul A0 Δ)) :=
            zEq_trans (zEq_symm (zMul_add (toZ S2SQ) _ _))
              (zMul_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _)
                (zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_add A0 AE AQ)) (zMul_congr (zEq_refl A0) hAQE_eq)))
                  (zEq_trans (zEq_symm (zMul_add A0 AL AQE)) (zMul_congr (zEq_refl A0) hΔ_eq)))))
          exact zEq_trans (hre _ _ _ _) (zEq_trans (zAdd_congr (zEq_trans (zSub_congr (zEq_refl _) hA0Δ) (zEq_symm (zMul_sub (toZ S2SQ) _ _))) (zEq_refl _))
            (zEq_symm (zMul_add (toZ S2SQ) _ _)))
        · have hev_res : zEq (zAdd LresLin Qres) (res.eval ctx) := zAdd_assoc _ _ _
          exact zEq_trans (zEq_symm (zMul_add (zMul dm (zMul d (toZ d0cb))) LresLin Qres)) (zMul_congr (zEq_refl _) hev_res)
      -- Step B: `S2SQ * (-Δ³) + X * (S2SQ * (A0² - A0*Δ + Δ²)) = S2SQ * A0³`!
      have hCub_add : zEq (zAdd (zMul (toZ S2SQ) (zNeg (zMul Δ (zMul Δ Δ))))
                                (zMul X (zMul (toZ S2SQ) (zAdd (zSub (zMul A0 A0) (zMul A0 Δ)) (zMul Δ Δ)))))
                          (zMul (toZ S2SQ) (zMul A0 (zMul A0 A0))) := by
        have hX_split : zEq X (zAdd A0 Δ) := zEq_symm (zAdd_sub_cancel_l A0 X)
        have hpoly : zEq (zMul (zAdd A0 Δ) (zAdd (zSub (zMul A0 A0) (zMul A0 Δ)) (zMul Δ Δ)))
                         (zAdd (zMul A0 (zMul A0 A0)) (zMul Δ (zMul Δ Δ))) := by
          -- `(A0 + Δ) * ((A0² - A0*Δ) + Δ²) = (A0³ - A0²Δ + A0Δ²) + (A0²Δ - A0Δ² + Δ³) = A0³ + Δ³`!
          have e1 : zEq (zMul A0 (zAdd (zSub (zMul A0 A0) (zMul A0 Δ)) (zMul Δ Δ)))
                        (zAdd (zSub (zMul A0 (zMul A0 A0)) (zMul A0 (zMul A0 Δ))) (zMul A0 (zMul Δ Δ))) :=
            zEq_trans (zMul_add A0 _ _) (zAdd_congr (zMul_sub A0 _ _) (zEq_refl _))
          have e2 : zEq (zMul Δ (zAdd (zSub (zMul A0 A0) (zMul A0 Δ)) (zMul Δ Δ)))
                        (zAdd (zSub (zMul A0 (zMul A0 Δ)) (zMul A0 (zMul Δ Δ))) (zMul Δ (zMul Δ Δ))) :=
            zEq_trans (zMul_add Δ _ _) (zAdd_congr
              (zEq_trans (zMul_sub Δ _ _) (zSub_congr
                (zEq_trans (zMul_comm Δ (zMul A0 A0)) (zMul_assoc A0 A0 Δ))
                (zEq_trans (zMul_swap_mid Δ A0 Δ) (zEq_refl _))))
              (zEq_refl _))
          have htele (p q r s : Z) : zEq (zAdd (zAdd (zSub p q) r) (zAdd (zSub q r) s)) (zAdd p s) := by
            have h1 : zEq (zAdd (zSub p q) (zSub q r)) (zSub p r) := zEq_symm (zSub_eq_add_sub p q r)
            have h2 : zEq (zAdd (zSub p r) r) p := zAdd_sub_cancel p r
            exact zEq_trans (zAdd_swap4 (zSub p q) r (zSub q r) s)
              (zEq_trans (zAdd_congr h1 (zEq_refl _))
                (zEq_trans (zEq_symm (zAdd_assoc (zSub p r) r s)) (zAdd_congr h2 (zEq_refl s))))
          exact zEq_trans (zAdd_mul A0 Δ _) (zEq_trans (zAdd_congr e1 e2) (htele _ _ _ _))
        refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zMul_swap_mid X (toZ S2SQ) _)
          (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr hX_split (zEq_refl _)) hpoly)))) ?_
        refine zEq_trans (zEq_symm (zMul_add (toZ S2SQ) _ _)) (zMul_congr (zEq_refl _) ?_)
        exact zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc _ _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zSub_self _)) (zAdd_zero_r _)))
      -- Step C: `S2SQ * A0³ = K * (sm2 * d)` and `X * (dm*d*d0cb * res.eval) = K * (n * res.eval)`!
      have hA0_cb : zEq (zMul (toZ S2SQ) (zMul A0 (zMul A0 A0))) (zMul K (zMul sm2 d)) := by
        have hsm2_eq : zEq sm2 (zMul (zOfNat S2_nat) m2) := zEq_symm (zMul_ofNat S2_nat (ctx.M * ctx.M))
        have hs2m4 : zEq (zMul (toZ S2SQ) (zMul m2 m2)) (zMul sm2 sm2) :=
          zEq_trans (zMul_congr hs2sq_eq (zEq_refl _))
            (zEq_trans (zMul_swap4 (zOfNat S2_nat) (zOfNat S2_nat) m2 m2) (zMul_congr (zEq_symm hsm2_eq) (zEq_symm hsm2_eq)))
        have hA03 : zEq (zMul A0 (zMul A0 A0)) (zMul dm (zMul (zMul d d) (zMul (zMul m2 m2) (toZ d0cb)))) := by
          have h2 : zEq (zMul A0 A0) (zMul (zMul d d) (zMul (zMul m2 m2) (toZ d0sq))) :=
            zEq_trans (zMul_swap4 dm (toZ d0) dm (toZ d0))
              (zMul_congr (zMul_swap4 d m2 d m2) (zEq_symm hd0sq_eq)) |> fun h =>
              zEq_trans h (zMul_assoc (zMul d d) (zMul m2 m2) (toZ d0sq))
          refine zEq_trans (zMul_congr (zEq_refl A0) h2) ?_
          refine zEq_trans (zMul_assoc dm (toZ d0) _) (zMul_congr (zEq_refl dm) ?_)
          refine zEq_trans (zMul_swap_mid (toZ d0) (zMul d d) _) (zMul_congr (zEq_refl _) ?_)
          exact zEq_trans (zMul_swap_mid (toZ d0) (zMul m2 m2) (toZ d0sq))
            (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm (toZ d0) (toZ d0sq)) (zEq_symm hd0cb_eq)))
        have hinner : zEq (zMul (zMul d d) (zMul (toZ S2SQ) (zMul (zMul m2 m2) (toZ d0cb))))
                          (zMul (zMul d (zMul (toZ d0cb) sm2)) (zMul sm2 d)) := by
          have h1 : zEq (zMul (toZ S2SQ) (zMul (zMul m2 m2) (toZ d0cb))) (zMul (toZ d0cb) (zMul sm2 sm2)) :=
            zEq_trans (zEq_symm (zMul_assoc (toZ S2SQ) (zMul m2 m2) (toZ d0cb)))
              (zEq_trans (zMul_congr hs2m4 (zEq_refl _)) (zMul_comm _ _))
          refine zEq_trans (zMul_congr (zEq_refl _) h1) ?_
          refine zEq_trans (zMul_assoc d d _) ?_
          have hmid : zEq (zMul d (zMul (toZ d0cb) (zMul sm2 sm2))) (zMul (zMul (toZ d0cb) sm2) (zMul sm2 d)) :=
            zEq_trans (zMul_swap_mid d (toZ d0cb) (zMul sm2 sm2))
              (zEq_trans (zMul_congr (zEq_refl (toZ d0cb)) (zEq_trans (zMul_comm d (zMul sm2 sm2)) (zMul_assoc sm2 sm2 d)))
                (zEq_symm (zMul_assoc (toZ d0cb) sm2 (zMul sm2 d))))
          exact zEq_trans (zMul_congr (zEq_refl d) hmid) (zEq_symm (zMul_assoc d (zMul (toZ d0cb) sm2) (zMul sm2 d)))
        refine zEq_trans (zMul_congr (zEq_refl _) hA03) ?_
        refine zEq_trans (zMul_swap_mid (toZ S2SQ) dm _) ?_
        refine zEq_trans (zMul_congr (zEq_refl dm) (zMul_swap_mid (toZ S2SQ) (zMul d d) _)) ?_
        exact zEq_trans (zMul_congr (zEq_refl dm) hinner) (zEq_symm (zMul_assoc dm _ _))
      have hX_res : zEq (zMul X (zMul (zMul dm (zMul d (toZ d0cb))) (res.eval ctx)))
                        (zMul K (zMul n (res.eval ctx))) := by
        refine zEq_trans (zMul_swap4 sm2 n (zMul dm (zMul d (toZ d0cb))) (res.eval ctx)) (zMul_congr ?_ (zEq_refl _))
        exact zEq_trans (zMul_comm sm2 _) (zEq_trans (zMul_assoc dm (zMul d (toZ d0cb)) sm2) (zMul_congr (zEq_refl dm) (zMul_assoc d (toZ d0cb) sm2)))
      -- Put Step A, B, C together!
      have hadd_sub_r (u v w : Z) : zEq (zAdd u (zSub v w)) (zSub (zAdd u v) w) := by
        dsimp [zEq, zAdd, zSub]; rw [Nat.add_assoc u.1 v.1 w.2, Nat.add_assoc u.2 v.2 w.1]
      refine zEq_trans (zAdd_congr (zEq_refl _)
        (zEq_trans (zEq_symm (zMul_add X _ _))
          (zEq_trans (zMul_congr (zEq_refl X) (zEq_trans (zAdd_congr hE2_exp hE3_exp) hE23_in)) (zMul_sub X _ _)))) ?_
      exact zEq_trans (hadd_sub_r _ _ _) (zEq_trans (zSub_congr (zEq_trans hCub_add hA0_cb) hX_res) (zEq_symm (zMul_sub K _ _)))
    exact zAbsLe_of_mul_pos hK_pos (zAbsLe_congr hL_tot hR_tot hSum3)

/-! ### Exact Separable Quadratic Lower Bound (`Tm2.loSep`) Soundness -/

private theorem diagMin_sound (m : Nat) (hm : 0 < m) (li qi : Int) (t : Z) (ht : zAbsLe t (zOfNat m)) :
    zLe (zMul (zOfNat (m * m)) (toZ (diagMin li qi)))
        (zAdd (zMul (zOfNat m) (zMul (toZ li) t)) (zMul (toZ qi) (zMul t t))) := by
  let M := zOfNat m; let M2 := zOfNat (m * m)
  have hM_pos : zLt (0, 0) M := zLt_ofNat_pos hm
  have hM_nn : zLe (0, 0) M := zLe_of_zLt hM_pos
  have hM2_nn : zLe (0, 0) M2 := zLe_of_zLt (zLt_ofNat_pos (mul_pos2 hm hm))
  have hM2_eq : zEq (zMul M M) M2 := zMul_ofNat m m
  dsimp [diagMin]
  cases hcond : (iLt 0 qi && iLe (iabs li) (2 * qi)) with
  | true =>
    obtain ⟨hqi_lt, _⟩ := bool_and_elim hcond
    have hqi_pos : zLt (0, 0) (toZ qi) := zLt_of_iLt 0 qi hqi_lt
    have h4qi_pos : zLt (0, 0) (toZ (4 * qi)) :=
      zLt_congr (zEq_refl _) (zEq_symm (toZ_mul 4 qi)) (zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) hqi_pos)
    obtain ⟨_, hce_le⟩ := safeDivCeil_spec (li * li) (4 * qi) h4qi_pos
    apply zLe_of_mul_pos h4qi_pos
    -- Show `(4*qi) * (M2 * (-ce)) ≤ (4*qi) * (M*li*t + qi*t²)`:
    -- Because `(4*qi)*(M*li*t + qi*t²) + M2*li² = (2*qi*t + M*li)² ≥ 0` and `li² ≤ 4*qi*ce`!
    have hsq : zLe (0, 0) (zMul (zAdd (zMul (zMul (2, 0) (toZ qi)) t) (zMul M (toZ li)))
                                (zAdd (zMul (zMul (2, 0) (toZ qi)) t) (zMul M (toZ li)))) := zMul_sq_nonneg _
    have hsq_eq : zEq (zMul (zAdd (zMul (zMul (2, 0) (toZ qi)) t) (zMul M (toZ li)))
                            (zAdd (zMul (zMul (2, 0) (toZ qi)) t) (zMul M (toZ li))))
                      (zAdd (zMul (toZ (4 * qi)) (zAdd (zMul M (zMul (toZ li) t)) (zMul (toZ qi) (zMul t t))))
                            (zMul M2 (toZ (li * li)))) := by
      let U := zMul (zMul (2, 0) (toZ qi)) t
      let V := zMul M (toZ li)
      have hUU : zEq (zMul U U) (zMul (toZ (4 * qi)) (zMul (toZ qi) (zMul t t))) := by
        refine zEq_trans (zMul_swap4 (zMul (2, 0) (toZ qi)) t (zMul (2, 0) (toZ qi)) t) ?_
        refine zEq_trans (zMul_congr (zMul_swap4 (2, 0) (toZ qi) (2, 0) (toZ qi)) (zEq_refl (zMul t t))) ?_
        refine zEq_trans (zMul_congr (zEq_trans (zMul_congr (rfl : zEq (zMul (2, 0) (2, 0)) (4, 0)) (zEq_refl _))
          (zEq_trans (zEq_symm (zMul_assoc (4, 0) (toZ qi) (toZ qi))) (zMul_congr (zEq_symm (toZ_mul 4 qi)) (zEq_refl _)))) (zEq_refl _)) ?_
        exact zMul_assoc (toZ (4 * qi)) (toZ qi) (zMul t t)
      have hUV : zEq (zAdd (zMul U V) (zMul V U)) (zMul (toZ (4 * qi)) (zMul M (zMul (toZ li) t))) := by
        have h1 : zEq (zMul U V) (zMul (zMul (2, 0) (toZ qi)) (zMul M (zMul (toZ li) t))) :=
          zEq_trans (zMul_assoc _ t V) (zMul_congr (zEq_refl _) (zEq_trans (zMul_comm t V) (zEq_trans (zMul_assoc M (toZ li) t) (zEq_refl _))))
        refine zEq_trans (zAdd_congr h1 (zEq_trans (zMul_comm V U) h1)) ?_
        refine zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr ?_ (zEq_refl _))
        exact zEq_trans (zEq_symm (zAdd_mul (2, 0) (2, 0) (toZ qi))) (zEq_symm (toZ_mul 4 qi))
      have hVV : zEq (zMul V V) (zMul M2 (toZ (li * li))) :=
        zEq_trans (zMul_swap4 M (toZ li) M (toZ li)) (zMul_congr hM2_eq (zEq_symm (toZ_mul li li)))
      refine zEq_trans (zAdd_mul U V _) (zEq_trans (zAdd_congr (zMul_add U U V) (zMul_add V U V)) ?_)
      refine zEq_trans (zAdd_assoc (zMul U U) (zMul U V) _) (zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zAdd_assoc (zMul U V) (zMul V U) (zMul V V)))) ?_)
      refine zEq_trans (zEq_symm (zAdd_assoc (zMul U U) (zAdd (zMul U V) (zMul V U)) (zMul V V))) (zAdd_congr ?_ hVV)
      exact zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_congr hUV hUU) (zEq_symm (zMul_add (toZ (4 * qi)) _ _)))
    have hstep1 : zLe (zNeg (zMul M2 (toZ (li * li))))
                      (zMul (toZ (4 * qi)) (zAdd (zMul M (zMul (toZ li) t)) (zMul (toZ qi) (zMul t t)))) := by
      have h0 := zLe_congr (zEq_refl _) hsq_eq hsq
      have h1 := zLe_add_r (zNeg (zMul M2 (toZ (li * li)))) h0
      refine zLe_congr (zAdd_zero_l _) ?_ h1
      exact zEq_trans (zAdd_assoc _ _ _) (zEq_trans (zAdd_congr (zEq_refl _) (zSub_self _)) (zAdd_zero_r _))
    have hstep2 : zLe (zMul (toZ (4 * qi)) (zMul M2 (toZ (-(safeDivCeil (li * li) (4 * qi))))))
                      (zNeg (zMul M2 (toZ (li * li)))) := by
      have hle := zLe_neg (zMul_le_mul_nonneg hM2_nn hce_le)
      refine zLe_congr ?_ (zEq_refl _) hle
      exact zEq_symm (zEq_trans (zMul_swap_mid (toZ (4 * qi)) M2 _)
        (zEq_trans (zMul_congr (zEq_refl M2) (zEq_trans (zMul_congr (zEq_refl _) (toZ_neg _)) (zMul_neg_r _ _))) (zMul_neg_r M2 _)))
    exact zLe_trans hstep2 hstep1
  | false =>
    -- Either `qi ≤ 0` or `0 < qi ∧ 2 * qi < |li|`: in BOTH cases `M2 * (qi - |li|) ≤ M*li*t + qi*t²`!
    -- Rewrite RHS - LHS = M * (M*|li| + li*t) - qi * (M² - t²)!
    have hdiff_id : zEq (zSub (zAdd (zMul M (zMul (toZ li) t)) (zMul (toZ qi) (zMul t t)))
                              (zMul M2 (toZ (qi - iabs li))))
                        (zSub (zMul M (zAdd (zMul M (toZ (iabs li))) (zMul (toZ li) t)))
                              (zMul (toZ qi) (zSub M2 (zMul t t)))) := by
      have hL : zEq (zMul M2 (toZ (qi - iabs li))) (zSub (zMul (toZ qi) M2) (zMul M (zMul M (toZ (iabs li))))) :=
        zEq_trans (zMul_congr (zEq_refl M2) (toZ_sub _ _))
          (zEq_trans (zMul_sub M2 _ _) (zSub_congr (zMul_comm M2 _) (zEq_trans (zMul_congr (zEq_symm hM2_eq) (zEq_refl _)) (zMul_assoc M M _))))
      have hR : zEq (zSub (zMul M (zAdd (zMul M (toZ (iabs li))) (zMul (toZ li) t))) (zMul (toZ qi) (zSub M2 (zMul t t))))
                    (zSub (zAdd (zMul M (zMul (toZ li) t)) (zMul (toZ qi) (zMul t t)))
                          (zSub (zMul (toZ qi) M2) (zMul M (zMul M (toZ (iabs li)))))) := by
        refine zEq_trans (zSub_congr (zMul_add M _ _) (zMul_sub (toZ qi) M2 (zMul t t))) ?_
        dsimp [zEq, zAdd, zSub]
        rw [Nat.add_assoc (zMul M (zMul M (toZ (iabs li)))).1 (zMul M (zMul (toZ li) t)).1 ((zMul (toZ qi) M2).2 + (zMul (toZ qi) (zMul t t)).1),
            Nat.add_comm (zMul M (zMul M (toZ (iabs li)))).1 _,
            Nat.add_assoc (zMul M (zMul (toZ li) t)).1 ((zMul (toZ qi) M2).2 + (zMul (toZ qi) (zMul t t)).1) _,
            Nat.add_comm (zMul (toZ qi) M2).2 (zMul (toZ qi) (zMul t t)).1,
            Nat.add_assoc (zMul (toZ qi) (zMul t t)).1 (zMul (toZ qi) M2).2 _,
            ← Nat.add_assoc (zMul M (zMul (toZ li) t)).1 (zMul (toZ qi) (zMul t t)).1 _,
            Nat.add_assoc (zMul M (zMul M (toZ (iabs li)))).2 (zMul M (zMul (toZ li) t)).2 ((zMul (toZ qi) M2).1 + (zMul (toZ qi) (zMul t t)).2),
            Nat.add_comm (zMul M (zMul M (toZ (iabs li)))).2 _,
            Nat.add_assoc (zMul M (zMul (toZ li) t)).2 ((zMul (toZ qi) M2).1 + (zMul (toZ qi) (zMul t t)).2) _,
            Nat.add_comm (zMul (toZ qi) M2).1 (zMul (toZ qi) (zMul t t)).2,
            Nat.add_assoc (zMul (toZ qi) (zMul t t)).2 (zMul (toZ qi) M2).1 _,
            ← Nat.add_assoc (zMul M (zMul (toZ li) t)).2 (zMul (toZ qi) (zMul t t)).2 _]
      exact zEq_trans (zSub_congr (zEq_refl _) hL) (zEq_symm hR)
    apply zLe_iff_sub_nonneg
    refine zLe_congr (zEq_refl _) (zEq_symm hdiff_id) ?_
    have ht2_le : zLe (0, 0) (zSub M2 (zMul t t)) :=
      zSub_nonneg_of_le (zLe_congr (zEq_refl _) hM2_eq (zAbsLe_mul ht ht).2)
    have hlit_nn : zLe (0, 0) (zAdd (zMul M (toZ (iabs li))) (zMul (toZ li) t)) := by
      have h1 := (zAbsLe_mul (zAbsLe_iabs li) ht).1
      have h2 := zLe_add_r (zMul (toZ (iabs li)) M) h1
      refine zLe_congr ?_ (zEq_trans (zAdd_comm _ _) (zAdd_congr (zMul_comm _ _) (zEq_refl _))) h2
      exact zEq_trans (zAdd_comm _ _) (zSub_self _)
    cases hq : iLt 0 qi with
    | false =>
      -- `qi ≤ 0` ⇒ `-qi ≥ 0` ⇒ `-qi * (M² - t²) ≥ 0`!
      have hqi_le0 : zLe (0, 0) (zNeg (toZ qi)) := by
        dsimp [iLt] at hq
        have hlt1 := zLt_of_iLe_false 1 qi hq
        have h1 : zLe (toZ qi) (0, 0) := by
          dsimp [zLt] at hlt1; dsimp [zLe]
          have h01 : toZ 1 = (1, 0) := rfl
          rw [h01] at hlt1; dsimp only at hlt1
          rw [Nat.add_zero] at hlt1; rw [Nat.zero_add]
          exact Nat.le_of_lt_succ (by rw [Nat.add_comm 1 (toZ qi).2] at hlt1; exact hlt1)
        exact zLe_neg h1
      have hneg_prod : zLe (0, 0) (zNeg (zMul (toZ qi) (zSub M2 (zMul t t)))) :=
        zLe_congr (zEq_refl _) (zMul_neg_l (toZ qi) _) (zMul_nonneg hqi_le0 ht2_le)
      exact zLe_add (zMul_nonneg hM_nn hlit_nn) hneg_prod
    | true =>
      rw [hq] at hcond; dsimp [and] at hcond
      have h2qi_lt : zLt (toZ (2 * qi)) (toZ (iabs li)) := zLt_of_iLe_false _ _ hcond
      have h2qi_le : zLe (zMul (2, 0) (toZ qi)) (toZ (iabs li)) :=
        zLe_congr (toZ_mul 2 qi) (zEq_refl _) (zLe_of_zLt h2qi_lt)
      have hqi_nn : zLe (0, 0) (toZ qi) := zLe_of_zLt (zLt_of_iLt 0 qi hq)
      have h2M_swap : zEq (zMul M (zMul (2, 0) (toZ qi))) (zMul (toZ qi) (zMul (2, 0) M)) :=
        zEq_trans (zMul_comm M _)
          (zEq_trans (zMul_assoc (2, 0) (toZ qi) M)
            (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (toZ qi) M))
              (zEq_trans (zEq_symm (zMul_assoc (2, 0) M (toZ qi))) (zMul_comm (zMul (2, 0) M) (toZ qi)))))
      -- Split on sign of `li` (`Int.ofNat` vs `Int.negSucc`):
      cases li with
      | ofNat n =>
        -- `|li| = li`, so `M*|li| + li*t = |li|*(M + t)` and `M² - t² = (M - t)*(M + t)`!
        have hli_eq : zEq (toZ (iabs (Int.ofNat n))) (toZ (Int.ofNat n)) := zEq_refl _
        have hMpt : zLe (0, 0) (zAdd M t) :=
          zLe_congr (zEq_trans (zAdd_comm (zNeg M) M) (zEq_trans (rfl : zEq (zAdd M (zNeg M)) (zSub M M)) (zSub_self M))) (zAdd_comm t M) (zLe_add_r M ht.1)
        have hMmt : zLe (0, 0) (zSub M t) := zSub_nonneg_of_le ht.2
        have hMmt_le : zLe (zSub M t) (zMul (2, 0) M) := by
          have h1 := zLe_add (zLe_refl M) (zLe_congr (zEq_refl _) (zNeg_neg M) (zLe_neg ht.1))
          refine zLe_congr (zEq_refl _) ?_ h1
          exact zEq_trans (zAdd_congr (zEq_symm (zMul_one_l M)) (zEq_symm (zMul_one_l M))) (zEq_symm (zAdd_mul (1, 0) (1, 0) M))
        have hfac1 : zEq (zMul M (zAdd (zMul M (toZ (iabs (Int.ofNat n)))) (zMul (toZ (Int.ofNat n)) t)))
                         (zMul (zMul M (toZ (iabs (Int.ofNat n)))) (zAdd M t)) :=
          zEq_trans (zMul_congr (zEq_refl M) (zEq_trans (zAdd_congr (zMul_comm M _) (zMul_congr (zEq_symm hli_eq) (zEq_refl t))) (zEq_symm (zMul_add (toZ (iabs (Int.ofNat n))) M t))))
            (zEq_symm (zMul_assoc M (toZ (iabs (Int.ofNat n))) (zAdd M t)))
        have hfac2 : zEq (zMul (toZ qi) (zSub M2 (zMul t t)))
                         (zMul (zMul (toZ qi) (zSub M t)) (zAdd M t)) := by
          have hsqd : zEq (zMul (zSub M t) (zAdd M t)) (zSub M2 (zMul t t)) :=
            zEq_trans (zSub_mul M t _) (zEq_trans (zSub_congr (zMul_add M M t) (zMul_add t M t))
              (zEq_trans (zEq_sub_add_cancel_mid (zMul M M) (zMul M t) (zMul t t) (zMul_comm t M)) (zSub_congr hM2_eq (zEq_refl _))))
          exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm hsqd)) (zEq_symm (zMul_assoc (toZ qi) (zSub M t) (zAdd M t)))
        have hcoef : zLe (zMul (toZ qi) (zSub M t)) (zMul M (toZ (iabs (Int.ofNat n)))) := by
          have h1 := zMul_le_mul_nonneg hqi_nn hMmt_le
          have h2 := zMul_le_mul_nonneg hM_nn h2qi_le
          exact zLe_trans h1 (zLe_congr h2M_swap (zEq_refl _) h2)
        refine zLe_congr (zEq_refl _) (zEq_symm (zEq_trans (zSub_congr hfac1 hfac2) (zEq_symm (zSub_mul _ _ (zAdd M t))))) ?_
        exact zMul_nonneg (zSub_nonneg_of_le hcoef) hMpt
      | negSucc n =>
        -- `|li| = -li`, so `M*|li| + li*t = |li|*(M - t)` and `M² - t² = (M + t)*(M - t)`!
        have hli_eq : zEq (toZ (Int.negSucc n)) (zNeg (toZ (iabs (Int.negSucc n)))) := rfl
        have hMmt : zLe (0, 0) (zSub M t) := zSub_nonneg_of_le ht.2
        have hMpt_le : zLe (zAdd M t) (zMul (2, 0) M) := by
          have h1 := zLe_add (zLe_refl M) ht.2
          refine zLe_congr (zEq_refl _) ?_ h1
          exact zEq_trans (zAdd_congr (zEq_symm (zMul_one_l M)) (zEq_symm (zMul_one_l M))) (zEq_symm (zAdd_mul (1, 0) (1, 0) M))
        have hfac1 : zEq (zMul M (zAdd (zMul M (toZ (iabs (Int.negSucc n)))) (zMul (toZ (Int.negSucc n)) t)))
                         (zMul (zMul M (toZ (iabs (Int.negSucc n)))) (zSub M t)) :=
          zEq_trans (zMul_congr (zEq_refl M) (zEq_trans (zAdd_congr (zMul_comm M _)
            (zEq_trans (zMul_congr hli_eq (zEq_refl t)) (zMul_neg_l (toZ (iabs (Int.negSucc n))) t)))
            (zEq_symm (zMul_sub (toZ (iabs (Int.negSucc n))) M t))))
            (zEq_symm (zMul_assoc M (toZ (iabs (Int.negSucc n))) (zSub M t)))
        have hfac2 : zEq (zMul (toZ qi) (zSub M2 (zMul t t)))
                         (zMul (zMul (toZ qi) (zAdd M t)) (zSub M t)) := by
          have hsqd : zEq (zMul (zAdd M t) (zSub M t)) (zSub M2 (zMul t t)) :=
            zEq_trans (zMul_comm (zAdd M t) (zSub M t))
              (zEq_trans (zSub_mul M t _) (zEq_trans (zSub_congr (zMul_add M M t) (zMul_add t M t))
                (zEq_trans (zEq_sub_add_cancel_mid (zMul M M) (zMul M t) (zMul t t) (zMul_comm t M)) (zSub_congr hM2_eq (zEq_refl _)))))
          exact zEq_trans (zMul_congr (zEq_refl _) (zEq_symm hsqd)) (zEq_symm (zMul_assoc (toZ qi) (zAdd M t) (zSub M t)))
        have hcoef : zLe (zMul (toZ qi) (zAdd M t)) (zMul M (toZ (iabs (Int.negSucc n)))) := by
          have h1 := zMul_le_mul_nonneg hqi_nn hMpt_le
          have h2 := zMul_le_mul_nonneg hM_nn h2qi_le
          exact zLe_trans h1 (zLe_congr h2M_swap (zEq_refl _) h2)
        refine zLe_congr (zEq_refl _) (zEq_symm (zEq_trans (zSub_congr hfac1 hfac2) (zEq_symm (zSub_mul _ _ (zSub M t))))) ?_
        exact zMul_nonneg (zSub_nonneg_of_le hcoef) hMmt
  where
    zEq_sub_add_cancel_mid (a b c : Z) {b' : Z} (hb : zEq b' b) : zEq (zSub (zAdd a b) (zAdd b' c)) (zSub a c) := by
      have h1 : zEq (zSub (zAdd a b) (zAdd b c)) (zSub a c) := by
        dsimp [zEq, zAdd, zSub]
        rw [Nat.add_assoc a.1 b.1 (b.2 + c.2), ← Nat.add_assoc b.1 b.2 c.2, Nat.add_comm (b.1 + b.2) c.2,
            ← Nat.add_assoc a.1 c.2 (b.1 + b.2),
            Nat.add_assoc a.2 b.2 (b.1 + c.1), ← Nat.add_assoc b.2 b.1 c.1, Nat.add_comm (b.2 + b.1) c.1,
            ← Nat.add_assoc a.2 c.1 (b.2 + b.1), Nat.add_comm b.2 b.1,
            Nat.add_assoc (a.1 + c.2) (b.1 + b.2) (a.2 + c.1), Nat.add_comm (b.1 + b.2) (a.2 + c.1),
            ← Nat.add_assoc (a.1 + c.2) (a.2 + c.1) (b.1 + b.2)]
      exact zEq_trans (zSub_congr (zEq_refl _) (zAdd_congr hb (zEq_refl c))) h1

private theorem enc2_loSep_sound {ctx : NoiseCtx} {a : Tm2} {n d : Z} (ha : Enc2 ctx a n d) :
    zLe (zMul d (toZ a.loSep)) (zMul (zOfNat S2_nat) n) := by
  let M := zOfNat ctx.M; let M2 := zOfNat (ctx.M * ctx.M)
  have hM2_pos : zLt (0, 0) M2 := zLt_ofNat_pos (mul_pos2 ctx.hM ctx.hM)
  have hM2_eq : zEq (zMul M M) M2 := zMul_ofNat ctx.M ctx.M
  -- 1: `M2 * a.loSep ≤ a.eval ctx - M2 * a.err`!
  have hd0 := diagMin_sound ctx.M ctx.hM a.l0 a.q00 ctx.t0 ctx.ht0
  have hd1 := diagMin_sound ctx.M ctx.hM a.l1 a.q11 ctx.t1 ctx.ht1
  have hd2 := diagMin_sound ctx.M ctx.hM a.l2 a.q22 ctx.t2 ctx.ht2
  have hd3 := diagMin_sound ctx.M ctx.hM a.l3 a.q33 ctx.t3 ctx.ht3
  have hoff (q : Int) (ti tj : Z) (hi : zAbsLe ti M) (hj : zAbsLe tj M) :
      zLe (zNeg (zMul M2 (toZ (iabs q)))) (zMul (toZ q) (zMul ti tj)) :=
    zLe_congr (zNeg_congr (zEq_trans (zMul_congr (zEq_refl _) hM2_eq) (zMul_comm _ _))) (zEq_refl _)
      (zAbsLe_mul (zAbsLe_iabs q) (zAbsLe_mul hi hj)).1
  have ho01 := hoff a.q01 ctx.t0 ctx.t1 ctx.ht0 ctx.ht1
  have ho02 := hoff a.q02 ctx.t0 ctx.t2 ctx.ht0 ctx.ht2
  have ho03 := hoff a.q03 ctx.t0 ctx.t3 ctx.ht0 ctx.ht3
  have ho12 := hoff a.q12 ctx.t1 ctx.t2 ctx.ht1 ctx.ht2
  have ho13 := hoff a.q13 ctx.t1 ctx.t3 ctx.ht1 ctx.ht3
  have ho23 := hoff a.q23 ctx.t2 ctx.t3 ctx.ht2 ctx.ht3
  have hlo_ev : zLe (zMul M2 (toZ a.loSep)) (zSub (a.eval ctx) (zMul M2 (toZ a.err))) := by
    have hsum := zLe_add (zLe_refl (zSub (zMul M2 (toZ a.c)) (zMul M2 (toZ a.err))))
      (zLe_add (zLe_add hd0 (zLe_add hd1 (zLe_add hd2 hd3)))
        (zLe_add ho01 (zLe_add ho02 (zLe_add ho03 (zLe_add ho12 (zLe_add ho13 ho23))))))
    refine zLe_congr ?_ ?_ hsum
    · -- LHS = M2 * a.loSep!
      dsimp [Tm2.loSep]
      have hsubM (x y : Int) : zEq (zMul M2 (toZ (x - y))) (zSub (zMul M2 (toZ x)) (zMul M2 (toZ y))) :=
        zEq_trans (zMul_congr (zEq_refl M2) (toZ_sub x y)) (zMul_sub M2 _ _)
      have haddM (x y : Int) : zEq (zMul M2 (toZ (x + y))) (zAdd (zMul M2 (toZ x)) (zMul M2 (toZ y))) :=
        zEq_trans (zMul_congr (zEq_refl M2) (toZ_add x y)) (zMul_add M2 _ _)
      have hs (u v : Z) : zEq (zSub u v) (zAdd u (zNeg v)) := rfl
      -- Expand `M2 * loSep` right-to-left via hsubM/haddM, then associate!
      refine zEq_symm (zEq_trans (hsubM _ (iabs a.q23)) (zEq_trans (zSub_congr (hsubM _ (iabs a.q13)) (zEq_refl _))
        (zEq_trans (zSub_congr (zSub_congr (hsubM _ (iabs a.q12)) (zEq_refl _)) (zEq_refl _))
        (zEq_trans (zSub_congr (zSub_congr (zSub_congr (hsubM _ (iabs a.q03)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _))
        (zEq_trans (zSub_congr (zSub_congr (zSub_congr (zSub_congr (hsubM _ (iabs a.q02)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _))
        (zEq_trans (zSub_congr (zSub_congr (zSub_congr (zSub_congr (zSub_congr (hsubM _ (iabs a.q01)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _)) (zEq_refl _)) ?_))))))
      have hbody : zEq (zMul M2 (toZ (a.c - a.err + diagMin a.l0 a.q00 + diagMin a.l1 a.q11 + diagMin a.l2 a.q22 + diagMin a.l3 a.q33)))
                       (zAdd (zSub (zMul M2 (toZ a.c)) (zMul M2 (toZ a.err)))
                         (zAdd (zMul M2 (toZ (diagMin a.l0 a.q00)))
                           (zAdd (zMul M2 (toZ (diagMin a.l1 a.q11)))
                             (zAdd (zMul M2 (toZ (diagMin a.l2 a.q22))) (zMul M2 (toZ (diagMin a.l3 a.q33))))))) :=
        zEq_trans (haddM _ _) (zEq_trans (zAdd_congr (zEq_trans (haddM _ _) (zEq_trans (zAdd_congr (zEq_trans (haddM _ _) (zEq_trans (zAdd_congr (zEq_trans (haddM _ _) (zAdd_congr (hsubM a.c a.err) (zEq_refl _))) (zEq_refl _)) (zAdd_assoc _ _ _))) (zEq_refl _))
          (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))) (zEq_refl _))
          (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))))
      -- Associate the 6 subtractions `((((((B - q01) - q02) - q03) - q12) - q13) - q23) = B + (-q01 + (-q02 + (-q03 + (-q12 + (-q13 + -q23)))))`!
      have h6 (B x1 x2 x3 x4 x5 x6 : Z) :
          zEq (zSub (zSub (zSub (zSub (zSub (zSub B x1) x2) x3) x4) x5) x6)
              (zAdd B (zAdd (zNeg x1) (zAdd (zNeg x2) (zAdd (zNeg x3) (zAdd (zNeg x4) (zAdd (zNeg x5) (zNeg x6))))))) :=
        zEq_trans (hs _ x6) (zEq_trans (zAdd_congr (zEq_trans (hs _ x5) (zEq_trans (zAdd_congr (zEq_trans (hs _ x4)
          (zEq_trans (zAdd_congr (zEq_trans (hs _ x3) (zEq_trans (zAdd_congr (zEq_trans (hs _ x2) (zEq_trans (zAdd_congr (hs B x1) (zEq_refl _)) (zAdd_assoc _ _ _))) (zEq_refl _))
            (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))) (zEq_refl _))
            (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))))) (zEq_refl _))
            (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))))))) (zEq_refl _))
            (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_refl _) (zAdd_assoc _ _ _))))))))))
      exact zEq_trans (h6 _ _ _ _ _ _ _) (zEq_trans (zAdd_congr hbody (zEq_refl _)) (zAdd_assoc _ _ _))
    · -- RHS = a.eval ctx - M2 * a.err!
      dsimp [Tm2.eval, Tm2.evalLinPart, Tm2.evalQuadPart, evalLin4, evalQuad10]
      let L0 := zMul M (zMul (toZ a.l0) ctx.t0); let L1 := zMul M (zMul (toZ a.l1) ctx.t1)
      let L2 := zMul M (zMul (toZ a.l2) ctx.t2); let L3 := zMul M (zMul (toZ a.l3) ctx.t3)
      let Q00 := zMul (toZ a.q00) (zMul ctx.t0 ctx.t0); let Q01 := zMul (toZ a.q01) (zMul ctx.t0 ctx.t1)
      let Q02 := zMul (toZ a.q02) (zMul ctx.t0 ctx.t2); let Q03 := zMul (toZ a.q03) (zMul ctx.t0 ctx.t3)
      let Q11 := zMul (toZ a.q11) (zMul ctx.t1 ctx.t1); let Q12 := zMul (toZ a.q12) (zMul ctx.t1 ctx.t2)
      let Q13 := zMul (toZ a.q13) (zMul ctx.t1 ctx.t3); let Q22 := zMul (toZ a.q22) (zMul ctx.t2 ctx.t2)
      let Q23 := zMul (toZ a.q23) (zMul ctx.t2 ctx.t3); let Q33 := zMul (toZ a.q33) (zMul ctx.t3 ctx.t3)
      have hlin_exp : zEq (zMul M (zAdd (zMul (toZ a.l0) ctx.t0) (zAdd (zMul (toZ a.l1) ctx.t1) (zAdd (zMul (toZ a.l2) ctx.t2) (zMul (toZ a.l3) ctx.t3)))))
                          (zAdd L0 (zAdd L1 (zAdd L2 L3))) :=
        zEq_trans (zMul_add M _ _) (zAdd_congr (zEq_refl _) (zEq_trans (zMul_add M _ _) (zAdd_congr (zEq_refl _) (zMul_add M _ _))))
      have hdiag_split : zEq (zAdd (zAdd L0 Q00) (zAdd (zAdd L1 Q11) (zAdd (zAdd L2 Q22) (zAdd L3 Q33))))
                             (zAdd (zAdd L0 (zAdd L1 (zAdd L2 L3))) (zAdd Q00 (zAdd Q11 (zAdd Q22 Q33)))) :=
        zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_refl _) (zAdd_swap4 L2 Q22 L3 Q33)) (zAdd_swap4 L1 Q11 _ _))) (zAdd_swap4 L0 Q00 _ _)
      have hquad_merge : zEq (zAdd (zAdd Q00 (zAdd Q11 (zAdd Q22 Q33))) (zAdd Q01 (zAdd Q02 (zAdd Q03 (zAdd Q12 (zAdd Q13 Q23))))))
                             (zAdd Q00 (zAdd Q01 (zAdd Q02 (zAdd Q03 (zAdd Q11 (zAdd Q12 (zAdd Q13 (zAdd Q22 (zAdd Q23 Q33))))))))) := by
        refine zEq_trans (zAdd_assoc Q00 _ _) (zAdd_congr (zEq_refl Q00) ?_)
        refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc Q01 _ _) (zAdd_congr (zEq_refl Q01) ?_))
        refine zEq_trans (zAdd_assoc Q02 _ _) (zAdd_congr (zEq_refl Q02) ?_)
        refine zEq_trans (zAdd_assoc Q03 _ _) (zAdd_congr (zEq_refl Q03) ?_)
        refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc Q11 _ _) (zAdd_congr (zEq_refl Q11) ?_))
        refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc Q12 _ _) (zAdd_congr (zEq_refl Q12) ?_))
        refine zEq_trans (zAdd_assoc Q13 _ _) (zAdd_congr (zEq_refl Q13) ?_)
        refine zEq_trans (zAdd_comm _ _) (zEq_trans (zAdd_assoc Q22 _ _) (zAdd_congr (zEq_refl Q22) ?_))
        exact zAdd_comm Q33 Q23
      have hsub_l (u v w : Z) : zEq (zAdd (zSub u v) w) (zSub (zAdd u w) v) := by
        dsimp [zEq, zAdd, zSub]
        rw [Nat.add_assoc u.1 v.2 w.1, Nat.add_comm v.2 w.1, ← Nat.add_assoc u.1 w.1 v.2,
            Nat.add_assoc u.2 v.1 w.2, Nat.add_comm v.1 w.2, ← Nat.add_assoc u.2 w.2 v.1]
      refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_trans (zAdd_congr hdiag_split (zEq_refl _)) (zEq_trans (zAdd_assoc _ _ _) (zAdd_congr (zEq_symm hlin_exp) hquad_merge)))) ?_
      exact hsub_l _ _ _
  -- 2: Multiply by `d > 0`, combine with `ha.2.2.1` (`d*(a.eval - M2*a.err) ≤ S2*M2*n`), cancel `M2 > 0`!
  have h1 := zMul_le_mul_nonneg (zLe_of_zLt ha.1) hlo_ev
  have h2 : zLe (zMul d (zSub (a.eval ctx) (zMul M2 (toZ a.err)))) (zMul (zOfNat (S2_nat * (ctx.M * ctx.M))) n) := by
    have hlo := zLe_add_r (zMul d (a.eval ctx)) ha.2.2.1
    refine zLe_congr ?_ (zAdd_sub_cancel _ _) hlo
    exact zEq_trans (zAdd_comm (zNeg (zMul d (zMul M2 (toZ a.err)))) (zMul d (a.eval ctx)))
      (zEq_symm (zMul_sub d (a.eval ctx) (zMul M2 (toZ a.err))))
  have h3 := zLe_trans h1 h2
  apply zLe_of_mul_pos hM2_pos
  refine zLe_congr ?_ ?_ h3
  · exact zEq_symm (zMul_swap_mid M2 d (toZ a.loSep))
  · exact zEq_trans (zMul_congr (zEq_symm (zMul_ofNat S2_nat (ctx.M * ctx.M))) (zEq_refl n))
      (zEq_trans (zMul_assoc (zOfNat S2_nat) M2 n) (zMul_swap_mid (zOfNat S2_nat) M2 n))

/-! ### Section 4b: `verifyLeafTm2` & `verifyLeafTm2_sound` -/

def tm2StageA (p0 p1 s0 s1 : Tm2) (wA : Nat) : Bool × Tm2 × Tm2 :=
  let one := Tm2.pt S2
  if Nat.beq wA 0 then (true, Tm2.pt 0, Tm2.pt 0)
  else
    let (ok0, inv0) := (one.sub s0).invPos
    let (ok1, inv1) := (one.sub s1).invPos
    let (ok01, inv01) := (one.sub (s0.mul s1)).invPos
    let y01 := (p1.add (s1.mul p0)).mul inv01
    (ok0 && ok1 && ok01,
     (y01.sub (p0.mul inv0)).scaleInt (wA : Int),
     ((p1.mul inv1).sub (p0.add (s0.mul y01))).scaleInt (wA : Int))

def tm2StageB (p0 p1 s0 s1 a0 a1 : Tm2) (wB : Nat) : Bool × Tm2 × Tm2 :=
  let one := Tm2.pt S2
  if Nat.beq wB 0 then (true, a0, a1)
  else
    let (ok1, inv1) := (one.sub s1).invPos
    let s0sq := s0.mul s0
    let (okb, invb) := (one.sub (s0sq.mul s1)).invPos
    let b2 := p0.mul (one.add s0)
    let y0 := (p1.add (s1.mul b2)).mul invb
    (ok1 && okb,
     a0.add ((((one.sub s0).mul y0).sub p0).scaleInt (wB : Int)),
     a1.add (((p1.mul inv1).sub (b2.add (s0sq.mul y0))).scaleInt (wB : Int)))

def tm2StageC (p0 p1 s0 s1 a0 a1 : Tm2) (wC : Nat) : Bool × Tm2 × Tm2 :=
  let one := Tm2.pt S2
  if Nat.beq wC 0 then (true, a0, a1)
  else
    let (ok0, inv0) := (one.sub s0).invPos
    let s1sq := s1.mul s1
    let (okc, invc) := (one.sub (s0.mul s1sq)).invPos
    let b2 := p1.add (s1.mul p0)
    let y0 := (p1.add (s1.mul b2)).mul invc
    (ok0 && okc,
     a0.add ((y0.sub (p0.mul inv0)).scaleInt (wC : Int)),
     a1.add ((((p1.mul (one.sub s0)).sub (p0.mul (one.sub s1))).mul invc).scaleInt (wC : Int)))

def tm2StageD (p0 p1 s0 s1 a0 a1 : Tm2) (wD : Nat) : Bool × Tm2 × Tm2 :=
  let one := Tm2.pt S2
  if Nat.beq wD 0 then (true, a0, a1)
  else
    let s0sq := s0.mul s0; let s1sq := s1.mul s1
    let (okd, invd) := (one.sub (s0sq.mul s1sq)).invPos
    let b2 := p0.mul (one.add s0)
    let b3 := p1.add (s1.mul b2)
    let b4 := p1.add (s1.mul b3)
    let y0 := b4.mul invd
    (okd,
     a0.add ((((one.sub s0).mul y0).sub p0).scaleInt (wD : Int)),
     a1.add ((((p1.mul (one.sub s0sq)).sub (b2.mul (one.sub s1))).mul invd).scaleInt (wD : Int)))

/-- Executable 2nd-Order Taylor Model leaf verifier for combinations of zero-bias combos `F_A..F_D`
    at the exact rational threshold `EXACT_TNUM / EXACT_TDEN = 3027889 / 1228800 > 2√3 - 1`. -/
def verifyLeafTm2 (b : Box4) (wA wB wC wD : Nat) (m0c m1c : Bool) : Bool :=
  let wSum := wA + wB + wC + wD
  if Nat.beq wSum 0 then false
  else
    let p0 : Tm2 := ⟨b.c0 * K_TM, b.r0 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p1 : Tm2 := ⟨b.c1 * K_TM, 0, b.r1 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p2 : Tm2 := ⟨b.c2 * K_TM, 0, 0, b.r2 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p3 : Tm2 := ⟨b.c3 * K_TM, 0, 0, 0, b.r3 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let s0 := p2.sub p0
    let s1 := p3.sub p1
    let stA := tm2StageA p0 p1 s0 s1 wA
    let stB := tm2StageB p0 p1 s0 s1 stA.2.1 stA.2.2 wB
    let stC := tm2StageC p0 p1 s0 s1 stB.2.1 stB.2.2 wC
    let stD := tm2StageD p0 p1 s0 s1 stC.2.1 stC.2.2 wD
    if !(stA.1 && stB.1 && stC.1 && stD.1) then false
    else
      let a0 := if Nat.beq wSum 1 then stD.2.1 else stD.2.1.divPos (wSum : Int)
      let a1 := if Nat.beq wSum 1 then stD.2.2 else stD.2.2.divPos (wSum : Int)
      let m0 := if !m0c then p0.add p2 else ((Tm2.pt (2 * S2)).sub p0).sub p2
      let m1 := if !m1c then p1.add p3 else ((Tm2.pt (2 * S2)).sub p1).sub p3
      let t0 := a0.mul m0
      let t1 := a1.mul m1
      let base := Tm2.pt (3 * S2)
      iLe EXACT_TGT2 ((base.sub (t0.scaleInt (-1))).sub (t1.scaleInt (-1))).loSep &&
      iLe EXACT_TGT2 ((base.sub (t0.scaleInt (-1))).sub (t1.scaleInt 1)).loSep &&
      iLe EXACT_TGT2 ((base.sub (t0.scaleInt 1)).sub (t1.scaleInt (-1))).loSep &&
      iLe EXACT_TGT2 ((base.sub (t0.scaleInt 1)).sub (t1.scaleInt 1)).loSep

private def Tm2Acc (ctx : NoiseCtx) (d : JointDist) (wSum : Nat) (a0 a1 : Tm2) : Prop :=
  HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
  ∃ (A0n A1n Ad : Z),
    Enc2 ctx a0 A0n Ad ∧ Enc2 ctx a1 A1n Ad ∧
    ((wSum = 0 ∧ zEq A0n (0, 0) ∧ zEq A1n (0, 0)) ∨
     (0 < wSum ∧
      zLt (zMul (zOfNat EXACT_TDEN)
            (zAdd (zMul (zOfNat (3 * wSum)) (zMul (jdD d) Ad))
                  (zAdd (zMul (jdDz0 d) A0n) (zMul (jdDz1 d) A1n))))
          (zMul (zOfNat (EXACT_TNUM * wSum)) (zMul (jdD d) Ad))))

private theorem enc2_cancel_factor {ctx : NoiseCtx} {a : Tm2} {n d k : Z}
    (hk : zLt (0, 0) k) (h : Enc2 ctx a (zMul k n) (zMul k d)) : Enc2 ctx a n d := by
  have hd_pos : zLt (0, 0) d := zLt_of_mul_pos hk (zLt_congr (zEq_symm (zMul_zero_r k)) (zEq_refl _) h.1)
  refine ⟨hd_pos, h.2.1, ?_⟩
  apply zAbsLe_of_mul_pos hk
  refine zAbsLe_congr ?_ (zMul_assoc k d _) h.2.2
  exact zEq_trans (zSub_congr (zEq_symm (zMul_swap_mid k _ n)) (zMul_assoc k d _)) (zEq_symm (zMul_sub k _ _))

private theorem enc2_p_1D {ctx : NoiseCtx} {d : JointDist} (hv : jdValid d) :
    Enc2 ctx (Tm2.pt S2) (jdD d) (jdD d) :=
  enc2_cancel_factor (zLt_ofNat_pos (by decide : 0 < S2_nat))
    (enc2_congr (zMul_comm (jdD d) (zOfNat S2_nat)) (zMul_comm (jdD d) (zOfNat S2_nat))
      (enc2_scale_rat (zLt_ofNat_pos hv.1) (enc2_pt ctx S2)))

private theorem tm2Acc_init (ctx : NoiseCtx) (d : JointDist) :
    Tm2Acc ctx d 0 (Tm2.pt 0) (Tm2.pt 0) :=
  Or.inr ⟨(0, 0), (0, 0), zOfNat S2_nat, enc2_pt ctx 0, enc2_pt ctx 0, Or.inl ⟨rfl, zEq_refl _, zEq_refl _⟩⟩

private theorem zLt_add_zLt {a b c d : Z} (h1 : zLt a b) (h2 : zLt c d) : zLt (zAdd a c) (zAdd b d) := by
  dsimp [zLt, zAdd] at h1 h2 ⊢
  rw [Nat.add_add_add_comm a.1 c.1 b.2 d.2, Nat.add_add_add_comm b.1 d.1 a.2 c.2]
  exact Nat.add_lt_add h1 h2

private theorem tm2Acc_combine {ctx : NoiseCtx} {d : JointDist} {wSum w : Nat}
    {a0 a1 c0 c1 : Tm2} {cA0 cA1 cDen : Z}
    (hprev : Tm2Acc ctx d wSum a0 a1)
    (hw : 0 < w)
    (hc0 : Enc2 ctx c0 cA0 cDen) (hc1 : Enc2 ctx c1 cA1 cDen)
    (hcombo : HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
      zLt (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (3, 0) (zMul (jdD d) cDen)) (zAdd (zMul (jdDz0 d) cA0) (zMul (jdDz1 d) cA1))))
          (zMul (zOfNat EXACT_TNUM) (zMul (jdD d) cDen))) :
    Tm2Acc ctx d (wSum + w) (a0.add (c0.scaleInt (w : Int))) (a1.add (c1.scaleInt (w : Int))) := by
  cases hprev with
  | inl hwin => exact Or.inl hwin
  | inr hpr =>
    cases hcombo with
    | inl hwin => exact Or.inl hwin
    | inr hlt_c =>
      obtain ⟨A0n, A1n, Ad, ha0, ha1, hkind⟩ := hpr
      have hw_pos : zLt (0, 0) (zOfNat w) := zLt_ofNat_pos hw
      have hsc0 : Enc2 ctx (c0.scaleInt (w : Int)) (zMul (zOfNat w) cA0) cDen := enc2_scaleInt (w : Int) hc0
      have hsc1 : Enc2 ctx (c1.scaleInt (w : Int)) (zMul (zOfNat w) cA1) cDen := enc2_scaleInt (w : Int) hc1
      have hadd0 := enc2_add_rat ha0 hsc0
      have hadd1 := enc2_add_rat ha1 hsc1
      refine Or.inr ⟨zAdd (zMul cDen A0n) (zMul Ad (zMul (zOfNat w) cA0)),
                     zAdd (zMul cDen A1n) (zMul Ad (zMul (zOfNat w) cA1)),
                     zMul Ad cDen, hadd0, hadd1, Or.inr ⟨Nat.lt_of_lt_of_le hw (Nat.le_add_left w wSum), ?_⟩⟩
      -- Scale hlt_c by `Ad * w > 0`:
      have hAdw_pos : zLt (0, 0) (zMul Ad (zOfNat w)) := zMul_pos_pos ha0.1 hw_pos
      have hlt_c_sc : zLt (zMul (zOfNat EXACT_TDEN)
                            (zAdd (zMul (zOfNat (3 * w)) (zMul (jdD d) (zMul Ad cDen)))
                                  (zAdd (zMul (jdDz0 d) (zMul Ad (zMul (zOfNat w) cA0)))
                                        (zMul (jdDz1 d) (zMul Ad (zMul (zOfNat w) cA1))))))
                          (zMul (zOfNat (EXACT_TNUM * w)) (zMul (jdD d) (zMul Ad cDen))) := by
        have hsc_c (c : Nat) :
            zEq (zMul (zMul Ad (zOfNat w)) (zMul (zOfNat c) (zMul (jdD d) cDen)))
                (zMul (zOfNat (c * w)) (zMul (jdD d) (zMul Ad cDen))) :=
          zEq_trans (zMul_swap4 Ad (zOfNat w) (zOfNat c) (zMul (jdD d) cDen))
            (zEq_trans (zMul_congr (zMul_comm Ad (zOfNat c)) (zEq_trans (zMul_swap_mid (zOfNat w) (jdD d) cDen) (zMul_congr (zEq_refl (jdD d)) (zMul_comm (zOfNat w) cDen))))
              (zEq_trans (zMul_swap4 (zOfNat c) Ad (jdD d) (zMul cDen (zOfNat w)))
                (zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zEq_symm (zMul_assoc Ad cDen (zOfNat w))) (zMul_comm (zMul Ad cDen) (zOfNat w))))
                  (zEq_trans (zMul_swap4 (zOfNat c) (jdD d) (zOfNat w) (zMul Ad cDen)) (zMul_congr (zMul_ofNat c w) (zEq_refl _))))))
        have h1 := zMul_lt_mul_pos hAdw_pos hlt_c
        refine zLt_congr ?_ (hsc_c EXACT_TNUM) h1
        refine zEq_trans (zMul_swap_mid (zMul Ad (zOfNat w)) (zOfNat EXACT_TDEN) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_add _ _ _) (zAdd_congr (hsc_c 3) (zEq_trans (zMul_add _ _ _) (zAdd_congr ?_ ?_)))
        · exact zEq_trans (zMul_swap_mid (zMul Ad (zOfNat w)) (jdDz0 d) cA0) (zMul_congr (zEq_refl _) (zMul_assoc Ad (zOfNat w) cA0))
        · exact zEq_trans (zMul_swap_mid (zMul Ad (zOfNat w)) (jdDz1 d) cA1) (zMul_congr (zEq_refl _) (zMul_assoc Ad (zOfNat w) cA1))
      cases hkind with
      | inl hz =>
        obtain ⟨hw0, hA0z, hA1z⟩ := hz
        rw [hw0, Nat.zero_add]
        refine zLt_congr ?_ (zEq_refl _) hlt_c_sc
        refine zMul_congr (zEq_refl _) (zAdd_congr (zEq_refl _) (zAdd_congr ?_ ?_))
        · exact zEq_symm (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl cDen) hA0z) (zMul_zero_r cDen)) (zEq_refl _)) (zAdd_zero_l _)))
        · exact zEq_symm (zMul_congr (zEq_refl _) (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl cDen) hA1z) (zMul_zero_r cDen)) (zEq_refl _)) (zAdd_zero_l _)))
      | inr hpos =>
        -- Scale hpos.2 by `cDen > 0` and add to hlt_c_sc!
        have hlt_p_sc : zLt (zMul (zOfNat EXACT_TDEN)
                              (zAdd (zMul (zOfNat (3 * wSum)) (zMul (jdD d) (zMul Ad cDen)))
                                    (zAdd (zMul (jdDz0 d) (zMul cDen A0n)) (zMul (jdDz1 d) (zMul cDen A1n)))))
                            (zMul (zOfNat (EXACT_TNUM * wSum)) (zMul (jdD d) (zMul Ad cDen))) := by
          have h1 := zMul_lt_mul_pos hc0.1 hpos.2
          refine zLt_congr ?_ ?_ h1
          · refine zEq_trans (zMul_swap_mid cDen (zOfNat EXACT_TDEN) _) (zMul_congr (zEq_refl _) ?_)
            refine zEq_trans (zMul_add cDen _ _) (zAdd_congr ?_ (zEq_trans (zMul_add cDen _ _) (zAdd_congr ?_ ?_)))
            · exact zEq_trans (zMul_swap_mid cDen (zOfNat (3 * wSum)) _)
                (zMul_congr (zEq_refl _) (zEq_trans (zMul_swap_mid cDen (jdD d) Ad) (zMul_congr (zEq_refl _) (zMul_comm cDen Ad))))
            · exact zMul_swap_mid cDen (jdDz0 d) A0n
            · exact zMul_swap_mid cDen (jdDz1 d) A1n
          · exact zEq_trans (zMul_swap_mid cDen (zOfNat (EXACT_TNUM * wSum)) _)
              (zMul_congr (zEq_refl _) (zEq_trans (zMul_swap_mid cDen (jdD d) Ad) (zMul_congr (zEq_refl _) (zMul_comm cDen Ad))))
        have hsum := zLt_add_zLt hlt_p_sc hlt_c_sc
        refine zLt_congr ?_ ?_ hsum
        · refine zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TDEN) _ _)) (zMul_congr (zEq_refl _) ?_)
          refine zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr ?_ ?_)
          · refine zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr ?_ (zEq_refl _))
            dsimp [zEq, zAdd, zOfNat]; rw [Nat.mul_add 3 wSum w]
          · exact zEq_trans (zAdd_swap4 _ _ _ _) (zAdd_congr (zEq_symm (zMul_add (jdDz0 d) _ _)) (zEq_symm (zMul_add (jdDz1 d) _ _)))
        · refine zEq_trans (zEq_symm (zAdd_mul _ _ _)) (zMul_congr ?_ (zEq_refl _))
          dsimp [zEq, zAdd, zOfNat]; rw [Nat.mul_add EXACT_TNUM wSum w]

private theorem tm2Acc_skip_zero {ctx : NoiseCtx} {d : JointDist} {wSum : Nat} {a0 a1 : Tm2}
    (h : Tm2Acc ctx d wSum a0 a1) : Tm2Acc ctx d (wSum + 0) a0 a1 := by
  rw [Nat.add_zero]; exact h

private theorem cycle_ge_or_lt (d : JointDist) (seq : List Bool) (hmem : seq ∈ sig6)
    (num bar : Nat) (hinv : IsInvCycle d seq num bar) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
    zLt (zMul (zOfNat EXACT_TDEN) (zOfNat (jdCycleWalk d (lastBit seq) seq num bar).2.2))
        (zMul (zOfNat EXACT_TNUM) (zOfNat (seq.length * (num + bar) * d.D ^ seq.length))) := by
  let c := (jdCycleWalk d (lastBit seq) seq num bar).2.2
  let den := seq.length * (num + bar) * d.D ^ seq.length
  cases Nat.lt_or_ge (EXACT_TDEN * c) (EXACT_TNUM * den) with
  | inl hlt =>
    right
    exact zLt_congr (zEq_symm (zMul_ofNat EXACT_TDEN c)) (zEq_symm (zMul_ofNat EXACT_TNUM den))
      (by dsimp [zLt, zOfNat]; exact hlt)
  | inr hge =>
    exact Or.inl ⟨seq, hmem, num, bar, hinv, hge⟩

private theorem comboA_rat_lt (d : JointDist) (hv : jdValid d)
    (h0 : zLt (0, 0) (cycDen0 d)) (h1 : zLt (0, 0) (cycDen1 d)) (h2 : zLt (0, 0) (cycDen2 d)) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
    zLt (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (3, 0) (zMul (jdD d) (denA d))) (zAdd (zMul (jdDz0 d) (numA0A d)) (zMul (jdDz1 d) (numA1A d)))))
        (zMul (zOfNat EXACT_TNUM) (zMul (jdD d) (denA d))) := by
  obtain ⟨hi0, hi1, hi2, hd0, hd1, hd2, hcost⟩ := comboA_identity d hv h0 h1 h2
  cases cycle_ge_or_lt d [false] (List.Mem.head _) _ _ hi0 with
  | inl hw => exact Or.inl hw
  | inr hlt0 =>
    cases cycle_ge_or_lt d [true] (List.Mem.tail _ (List.Mem.head _)) _ _ hi1 with
    | inl hw => exact Or.inl hw
    | inr hlt1 =>
      cases cycle_ge_or_lt d [false, true] (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) _ _ hi2 with
      | inl hw => exact Or.inl hw
      | inr hlt2 =>
        right
        have hD := zLt_ofNat_pos hv.1
        let k0 := zMul (jdD d) (zMul (cycDen1 d) (cycDen2 d))
        let k1 := zMul (jdD d) (zMul (cycDen0 d) (cycDen2 d))
        let k2 := zMul (cycDen0 d) (cycDen1 d)
        have hm0 := zMul_lt_mul_pos (zMul_pos_pos hD (zMul_pos_pos h1 h2)) hlt0
        have hm1 := zMul_lt_mul_pos (zMul_pos_pos hD (zMul_pos_pos h0 h2)) hlt1
        have hm2 := zMul_lt_mul_pos (zMul_pos_pos h0 h1) hlt2
        have hsum := zLt_add_zLt hm0 (zLt_add_zLt hm1 hm2)
        have h4D_pos : zLt (0, 0) (zMul (4, 0) (jdD d)) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) hD
        apply zLt_of_mul_pos h4D_pos
        refine zLt_congr ?_ ?_ hsum
        · refine zEq_trans (zAdd_congr (zMul_swap_mid k0 _ _) (zAdd_congr (zMul_swap_mid k1 _ _) (zMul_swap_mid k2 _ _))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat EXACT_TDEN) _ _))) ?_
          refine zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TDEN) _ _)) ?_
          exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))
            (zMul_swap_mid (zOfNat EXACT_TDEN) (zMul (4, 0) (jdD d)) _)
        · let Y := zMul (zMul (jdD d) (jdD d)) (denA d)
          have h12 : zEq (zAdd Y (zMul (2, 0) Y)) (zMul (3, 0) Y) :=
            zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (2, 0) Y))
          have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
            zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
          have hdtot : zEq (zAdd (zMul k0 _) (zAdd (zMul k1 _) (zMul k2 _))) (zMul (zMul (4, 0) (jdD d)) (zMul (jdD d) (denA d))) :=
            zEq_trans (zAdd_congr hd0 (zAdd_congr hd1 hd2))
              (zEq_trans (zAdd_congr (zEq_refl Y) h12)
                (zEq_trans h13 (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (denA d))) (zEq_symm (zMul_assoc (4, 0) (jdD d) _)))))
          refine zEq_trans (zAdd_congr (zMul_swap_mid k0 _ _) (zAdd_congr (zMul_swap_mid k1 _ _) (zMul_swap_mid k2 _ _))) ?_
          refine zEq_trans (zAdd_congr (zEq_refl _) (zEq_symm (zMul_add (zOfNat EXACT_TNUM) _ _))) ?_
          refine zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TNUM) _ _)) ?_
          exact zEq_trans (zMul_congr (zEq_refl _) hdtot) (zMul_swap_mid (zOfNat EXACT_TNUM) (zMul (4, 0) (jdD d)) _)

private theorem comboB_rat_lt (d : JointDist) (hv : jdValid d)
    (h1 : zLt (0, 0) (cycDen1 d)) (h3 : zLt (0, 0) (cycDen3 d)) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
    zLt (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (3, 0) (zMul (jdD d) (denB d))) (zAdd (zMul (jdDz0 d) (numA0B d)) (zMul (jdDz1 d) (numA1B d)))))
        (zMul (zOfNat EXACT_TNUM) (zMul (jdD d) (denB d))) := by
  obtain ⟨hi1, hi3, hd1, hd3, hcost⟩ := comboB_identity d hv h1 h3
  cases cycle_ge_or_lt d [true] (List.Mem.tail _ (List.Mem.head _)) _ _ hi1 with
  | inl hw => exact Or.inl hw
  | inr hlt1 =>
    cases cycle_ge_or_lt d [false, false, true] (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) _ _ hi3 with
    | inl hw => exact Or.inl hw
    | inr hlt3 =>
      right
      have hD := zLt_ofNat_pos hv.1
      let k1 := zMul (zMul (jdD d) (jdD d)) (cycDen3 d)
      let k3 := cycDen1 d
      have hsum := zLt_add_zLt (zMul_lt_mul_pos (zMul_pos_pos (zMul_pos_pos hD hD) h3) hlt1) (zMul_lt_mul_pos h1 hlt3)
      have h4D_pos : zLt (0, 0) (zMul (4, 0) (jdD d)) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) hD
      apply zLt_of_mul_pos h4D_pos
      refine zLt_congr ?_ ?_ hsum
      · refine zEq_trans (zAdd_congr (zMul_swap_mid k1 _ _) (zMul_swap_mid k3 _ _)) ?_
        refine zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TDEN) _ _)) ?_
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))
          (zMul_swap_mid (zOfNat EXACT_TDEN) (zMul (4, 0) (jdD d)) _)
      · let Y := zMul (zMul (jdD d) (jdD d)) (denB d)
        have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
          zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
        have hdtot : zEq (zAdd (zMul k1 _) (zMul k3 _)) (zMul (zMul (4, 0) (jdD d)) (zMul (jdD d) (denB d))) :=
          zEq_trans (zAdd_congr hd1 hd3) (zEq_trans h13 (zEq_trans (zMul_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (denB d))) (zEq_symm (zMul_assoc (4, 0) (jdD d) _))))
        exact zEq_trans (zAdd_congr (zMul_swap_mid k1 _ _) (zMul_swap_mid k3 _ _))
          (zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TNUM) _ _))
            (zEq_trans (zMul_congr (zEq_refl _) hdtot) (zMul_swap_mid (zOfNat EXACT_TNUM) (zMul (4, 0) (jdD d)) _)))

private theorem comboC_rat_lt (d : JointDist) (hv : jdValid d)
    (h0 : zLt (0, 0) (cycDen0 d)) (h4 : zLt (0, 0) (cycDen4 d)) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
    zLt (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (3, 0) (zMul (jdD d) (denC d))) (zAdd (zMul (jdDz0 d) (numA0C d)) (zMul (jdDz1 d) (numA1C d)))))
        (zMul (zOfNat EXACT_TNUM) (zMul (jdD d) (denC d))) := by
  obtain ⟨hi0, hi4, hd0, hd4, hcost⟩ := comboC_identity d hv h0 h4
  cases cycle_ge_or_lt d [false] (List.Mem.head _) _ _ hi0 with
  | inl hw => exact Or.inl hw
  | inr hlt0 =>
    cases cycle_ge_or_lt d [false, true, true] (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) _ _ hi4 with
    | inl hw => exact Or.inl hw
    | inr hlt4 =>
      right
      have hD := zLt_ofNat_pos hv.1
      let k0 := zMul (zMul (jdD d) (jdD d)) (cycDen4 d)
      let k4 := cycDen0 d
      have hsum := zLt_add_zLt (zMul_lt_mul_pos (zMul_pos_pos (zMul_pos_pos hD hD) h4) hlt0) (zMul_lt_mul_pos h0 hlt4)
      have h4D2_pos : zLt (0, 0) (zMul (4, 0) (zMul (jdD d) (jdD d))) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) (zMul_pos_pos hD hD)
      apply zLt_of_mul_pos h4D2_pos
      refine zLt_congr ?_ ?_ hsum
      · refine zEq_trans (zAdd_congr (zMul_swap_mid k0 _ _) (zMul_swap_mid k4 _ _)) ?_
        refine zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TDEN) _ _)) ?_
        exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _))))
          (zMul_swap_mid (zOfNat EXACT_TDEN) (zMul (4, 0) (zMul (jdD d) (jdD d))) _)
      · let Y := zMul (zMul (jdD d) (zMul (jdD d) (jdD d))) (denC d)
        have h13 : zEq (zAdd Y (zMul (3, 0) Y)) (zMul (4, 0) Y) :=
          zEq_trans (zAdd_congr (zEq_symm (zMul_one_l Y)) (zEq_refl _)) (zEq_symm (zAdd_mul (1, 0) (3, 0) Y))
        have hdtot : zEq (zAdd (zMul k0 _) (zMul k4 _)) (zMul (zMul (4, 0) (zMul (jdD d) (jdD d))) (zMul (jdD d) (denC d))) :=
          zEq_trans (zAdd_congr hd0 hd4) (zEq_trans h13 (zEq_trans (zMul_congr (zEq_refl _)
            (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) (zMul_assoc _ (jdD d) (denC d))))
            (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _))))
        exact zEq_trans (zAdd_congr (zMul_swap_mid k0 _ _) (zMul_swap_mid k4 _ _))
          (zEq_trans (zEq_symm (zMul_add (zOfNat EXACT_TNUM) _ _))
            (zEq_trans (zMul_congr (zEq_refl _) hdtot) (zMul_swap_mid (zOfNat EXACT_TNUM) (zMul (4, 0) (zMul (jdD d) (jdD d))) _)))

private theorem comboD_rat_lt (d : JointDist) (hv : jdValid d) (h5 : zLt (0, 0) (cycDen5 d)) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN ∨
    zLt (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (3, 0) (zMul (jdD d) (denD d))) (zAdd (zMul (jdDz0 d) (numA0D d)) (zMul (jdDz1 d) (numA1D d)))))
        (zMul (zOfNat EXACT_TNUM) (zMul (jdD d) (denD d))) := by
  obtain ⟨hi5, hd5, hcost⟩ := comboD_identity d hv h5
  cases cycle_ge_or_lt d [false, false, true, true]
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) _ _ hi5 with
  | inl hw => exact Or.inl hw
  | inr hlt5 =>
    right
    have hD := zLt_ofNat_pos hv.1
    have h4D2_pos : zLt (0, 0) (zMul (4, 0) (zMul (jdD d) (jdD d))) := zMul_pos_pos (zLt_ofNat_pos (by decide : 0 < 4)) (zMul_pos_pos hD hD)
    apply zLt_of_mul_pos h4D2_pos
    refine zLt_congr ?_ ?_ hlt5
    · exact zEq_trans (zMul_congr (zEq_refl _) (zEq_trans hcost (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _))))
        (zMul_swap_mid (zOfNat EXACT_TDEN) (zMul (4, 0) (zMul (jdD d) (jdD d))) _)
    · have hdtot : zEq (zOfNat _) (zMul (zMul (4, 0) (zMul (jdD d) (jdD d))) (zMul (jdD d) (denD d))) :=
        zEq_trans hd5 (zEq_trans (zMul_congr (zEq_refl _)
          (zEq_trans (zMul_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))) (zEq_refl _)) (zMul_assoc _ (jdD d) (denD d))))
          (zEq_symm (zMul_assoc (4, 0) (zMul (jdD d) (jdD d)) _)))
      exact zEq_trans (zMul_congr (zEq_refl _) hdtot) (zMul_swap_mid (zOfNat EXACT_TNUM) (zMul (4, 0) (zMul (jdD d) (jdD d))) _)

-- Exact 2-step algebraic cancellation identities for `a1_A` and `a1_B`!
private theorem numZ01_of_y01 (d : JointDist) :
    zEq (zAdd (zMul (jdP0 d) (cycDen2 d)) (zMul (jdSl0 d) (numY01 d)))
        (zMul (jdD d) (numZ01 d)) := by
  -- P0*(D² - S0*S1) + S0*(D*P1 + S1*P0) = D²*P0 + D*S0*P1 = D*(D*P0 + S0*P1)
  dsimp [cycDen2, numY01, numZ01]
  have h1 := zMul_sub (jdP0 d) (zMul (jdD d) (jdD d)) (zMul (jdSl0 d) (jdSl1 d))
  have h2 := zMul_add (jdSl0 d) (zMul (jdD d) (jdP1 d)) (zMul (jdSl1 d) (jdP0 d))
  have hcanc : zEq (zMul (jdP0 d) (zMul (jdSl0 d) (jdSl1 d))) (zMul (jdSl0 d) (zMul (jdSl1 d) (jdP0 d))) :=
    zEq_trans (zMul_comm (jdP0 d) _) (zMul_assoc (jdSl0 d) (jdSl1 d) (jdP0 d))
  have hsub_add (u v w : Z) : zEq (zAdd (zSub u v) (zAdd w v)) (zAdd u w) :=
    zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm w v))
      (zEq_trans (zEq_symm (zAdd_assoc (zSub u v) v w)) (zAdd_congr (zAdd_sub_cancel u v) (zEq_refl w)))
  refine zEq_trans (zAdd_congr h1 h2) (zEq_trans (zAdd_congr (zSub_congr (zEq_refl _) hcanc) (zEq_refl _)) ?_)
  refine zEq_trans (hsub_add _ _ _) ?_
  exact zEq_trans (zAdd_congr (zEq_trans (zMul_comm (jdP0 d) _) (zMul_assoc (jdD d) (jdD d) (jdP0 d)))
    (zMul_swap_mid (jdSl0 d) (jdD d) (jdP1 d))) (zEq_symm (zMul_add (jdD d) _ _))

private theorem numZB_of_yB (d : JointDist) :
    zEq (zAdd (zMul (b2B d) (cycDen3 d)) (zMul (zMul (jdSl0 d) (jdSl0 d)) (numYB d)))
        (zMul (zMul (jdD d) (jdD d)) (numZB d)) := by
  -- b2B*(D³ - S0²*S1) + S0²*(D²*P1 + S1*b2B) = D²*(D*b2B + S0²*P1)
  dsimp [cycDen3, numYB, numZB]
  let D2 := zMul (jdD d) (jdD d)
  let S0sq := zMul (jdSl0 d) (jdSl0 d)
  have h1 := zMul_sub (b2B d) (zMul (jdD d) D2) (zMul S0sq (jdSl1 d))
  have h2 := zMul_add S0sq (zMul D2 (jdP1 d)) (zMul (jdSl1 d) (b2B d))
  have hcanc : zEq (zMul (b2B d) (zMul S0sq (jdSl1 d))) (zMul S0sq (zMul (jdSl1 d) (b2B d))) :=
    zEq_trans (zMul_comm (b2B d) _) (zMul_assoc S0sq (jdSl1 d) (b2B d))
  have hsub_add (u v w : Z) : zEq (zAdd (zSub u v) (zAdd w v)) (zAdd u w) :=
    zEq_trans (zAdd_congr (zEq_refl _) (zAdd_comm w v))
      (zEq_trans (zEq_symm (zAdd_assoc (zSub u v) v w)) (zAdd_congr (zAdd_sub_cancel u v) (zEq_refl w)))
  refine zEq_trans (zAdd_congr h1 h2) (zEq_trans (zAdd_congr (zSub_congr (zEq_refl _) hcanc) (zEq_refl _)) ?_)
  refine zEq_trans (hsub_add _ _ _) ?_
  exact zEq_trans (zAdd_congr (zEq_trans (zMul_comm (b2B d) _) (zEq_trans (zMul_assoc (jdD d) D2 (b2B d)) (zMul_swap_mid (jdD d) D2 (b2B d))))
    (zMul_swap_mid S0sq D2 (jdP1 d))) (zEq_symm (zMul_add D2 _ _))

/-- Soundness of `verifyLeafTm2`: if the 2nd-order Taylor Model certificate accepts box `b`,
    then every valid `d ∈ b` has a cycle in `Σ₆` with cost `≥ 3027889 / 1228800`. -/
private theorem tm2StageA_sound (ctx : NoiseCtx) (d : JointDist) (hv : jdValid d)
    (p0 p1 s0 s1 : Tm2)
    (hp0 : Enc2 ctx p0 (jdP0 d) (jdD d)) (hp1 : Enc2 ctx p1 (jdP1 d) (jdD d))
    (hs0 : Enc2 ctx s0 (jdSl0 d) (jdD d)) (hs1 : Enc2 ctx s1 (jdSl1 d) (jdD d))
    (wA : Nat) (hokA : (tm2StageA p0 p1 s0 s1 wA).1 = true) :
    Tm2Acc ctx d wA (tm2StageA p0 p1 s0 s1 wA).2.1 (tm2StageA p0 p1 s0 s1 wA).2.2 := by
  let one := Tm2.pt S2
  have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
  have hD2 : zLt (0, 0) (zMul (jdD d) (jdD d)) := zMul_pos_pos hD hD
  have h1D : Enc2 ctx one (jdD d) (jdD d) := enc2_p_1D hv
  have h1D2 : Enc2 ctx one (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)) := enc2_scale_rat hD h1D
  have h1ms0 : Enc2 ctx (one.sub s0) (cycDen0 d) (jdD d) := enc2_sub h1D hs0
  have h1ms1 : Enc2 ctx (one.sub s1) (cycDen1 d) (jdD d) := enc2_sub h1D hs1
  dsimp [tm2StageA] at hokA ⊢
  cases h0 : Nat.beq wA 0 with
  | true => rw [nat_eq_of_beq wA 0 h0]; exact tm2Acc_init ctx d
  | false =>
    rw [h0] at hokA
    obtain ⟨h01, hok01⟩ := bool_and_elim hokA
    obtain ⟨hok0, hok1⟩ := bool_and_elim h01
    obtain ⟨hc0_pos, hinv0⟩ := enc2_invPos h1ms0 hok0
    obtain ⟨hc1_pos, hinv1⟩ := enc2_invPos h1ms1 hok1
    obtain ⟨hc2_pos, hinv01⟩ := enc2_invPos (enc2_sub h1D2 (enc2_mul hs0 hs1)) hok01
    have hy01 : Enc2 ctx ((p1.add (s1.mul p0)).mul ((one.sub (s0.mul s1)).invPos).2) (numY01 d) (cycDen2 d) :=
      enc2_cancel_factor hD2 (enc2_congr (zMul_comm _ _) (zEq_refl _)
        (enc2_mul (enc2_add (enc2_scale_rat hD hp1) (enc2_mul hs1 hp0)) hinv01))
    have hp0i0 : Enc2 ctx (p0.mul ((one.sub s0).invPos).2) (jdP0 d) (cycDen0 d) :=
      enc2_cancel_factor hD (enc2_congr (zMul_comm _ _) (zEq_refl _) (enc2_mul hp0 hinv0))
    have hp1i1 : Enc2 ctx (p1.mul ((one.sub s1).invPos).2) (jdP1 d) (cycDen1 d) :=
      enc2_cancel_factor hD (enc2_congr (zMul_comm _ _) (zEq_refl _) (enc2_mul hp1 hinv1))
    have ha0A : Enc2 ctx (((p1.add (s1.mul p0)).mul ((one.sub (s0.mul s1)).invPos).2).sub (p0.mul ((one.sub s0).invPos).2))
                         (numA0A d) (denA d) :=
      enc2_congr (zEq_refl _)
        (zEq_trans (zMul_congr (zEq_refl (cycDen1 d)) (zMul_comm (cycDen2 d) (cycDen0 d)))
          (zMul_swap_mid (cycDen1 d) (cycDen0 d) (cycDen2 d)))
        (enc2_scale_rat hc1_pos (enc2_congr (zSub_congr (zMul_comm _ _) (zMul_comm _ _)) (zEq_refl _) (enc2_sub_rat hy01 hp0i0)))
    have hz01 : Enc2 ctx (p0.add (s0.mul ((p1.add (s1.mul p0)).mul ((one.sub (s0.mul s1)).invPos).2))) (numZ01 d) (cycDen2 d) :=
      enc2_cancel_factor hD (enc2_congr (numZ01_of_y01 d) (zEq_refl _)
        (enc2_add (enc2_congr (zMul_comm _ _) (zMul_comm _ _) (enc2_scale_rat hc2_pos hp0)) (enc2_mul hs0 hy01)))
    have ha1A : Enc2 ctx ((p1.mul ((one.sub s1).invPos).2).sub (p0.add (s0.mul ((p1.add (s1.mul p0)).mul ((one.sub (s0.mul s1)).invPos).2))))
                         (numA1A d) (denA d) :=
      enc2_scale_rat hc0_pos (enc2_congr (zSub_congr (zMul_comm _ _) (zMul_comm _ _)) (zEq_refl _) (enc2_sub_rat hp1i1 hz01))
    cases comboA_rat_lt d hv hc0_pos hc1_pos hc2_pos with
    | inl hw => exact Or.inl hw
    | inr hltA =>
      have hwA_pos : 0 < wA := nat_pos_of_beq_false h0
      refine Or.inr ⟨zMul (zOfNat wA) (numA0A d), zMul (zOfNat wA) (numA1A d), denA d,
        enc2_scaleInt (wA : Int) ha0A, enc2_scaleInt (wA : Int) ha1A, Or.inr ⟨hwA_pos, ?_⟩⟩
      have hsc := zMul_lt_mul_pos (zLt_ofNat_pos hwA_pos) hltA
      refine zLt_congr ?_ ?_ hsc
      · refine zEq_trans (zMul_swap_mid (zOfNat wA) (zOfNat EXACT_TDEN) _) (zMul_congr (zEq_refl _) ?_)
        refine zEq_trans (zMul_add (zOfNat wA) _ _) (zAdd_congr ?_ (zEq_trans (zMul_add (zOfNat wA) _ _) (zAdd_congr ?_ ?_)))
        · exact zEq_trans (zEq_symm (zMul_assoc (zOfNat wA) (3, 0) _)) (zMul_congr (zEq_trans (zMul_comm (zOfNat wA) (3, 0)) (zMul_ofNat 3 wA)) (zEq_refl _))
        · exact zMul_swap_mid (zOfNat wA) (jdDz0 d) (numA0A d)
        · exact zMul_swap_mid (zOfNat wA) (jdDz1 d) (numA1A d)
      · exact zEq_trans (zEq_symm (zMul_assoc (zOfNat wA) (zOfNat EXACT_TNUM) _))
          (zMul_congr (zEq_trans (zMul_comm (zOfNat wA) (zOfNat EXACT_TNUM)) (zMul_ofNat EXACT_TNUM wA)) (zEq_refl _))

private theorem tm2StageB_sound (ctx : NoiseCtx) (d : JointDist) (hv : jdValid d)
    (p0 p1 s0 s1 a0i a1i : Tm2)
    (hp0 : Enc2 ctx p0 (jdP0 d) (jdD d)) (hp1 : Enc2 ctx p1 (jdP1 d) (jdD d))
    (hs0 : Enc2 ctx s0 (jdSl0 d) (jdD d)) (hs1 : Enc2 ctx s1 (jdSl1 d) (jdD d))
    (wPrev wB : Nat) (haccPrev : Tm2Acc ctx d wPrev a0i a1i)
    (hokB : (tm2StageB p0 p1 s0 s1 a0i a1i wB).1 = true) :
    Tm2Acc ctx d (wPrev + wB) (tm2StageB p0 p1 s0 s1 a0i a1i wB).2.1 (tm2StageB p0 p1 s0 s1 a0i a1i wB).2.2 := by
  let one := Tm2.pt S2
  have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
  have hD2 : zLt (0, 0) (zMul (jdD d) (jdD d)) := zMul_pos_pos hD hD
  have h1D : Enc2 ctx one (jdD d) (jdD d) := enc2_p_1D hv
  have h1D2 : Enc2 ctx one (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)) := enc2_scale_rat hD h1D
  have h1D3 : Enc2 ctx one (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (jdD d) (zMul (jdD d) (jdD d))) := enc2_scale_rat hD h1D2
  have h1ms0 : Enc2 ctx (one.sub s0) (cycDen0 d) (jdD d) := enc2_sub h1D hs0
  have h1ms1 : Enc2 ctx (one.sub s1) (cycDen1 d) (jdD d) := enc2_sub h1D hs1
  dsimp [tm2StageB] at hokB ⊢
  cases h0 : Nat.beq wB 0 with
  | true => rw [nat_eq_of_beq wB 0 h0]; exact tm2Acc_skip_zero haccPrev
  | false =>
    rw [h0] at hokB
    obtain ⟨hok1, hokb⟩ := bool_and_elim hokB
    obtain ⟨hc1_pos, hinv1⟩ := enc2_invPos h1ms1 hok1
    have hs0sq := enc2_mul hs0 hs0
    have hs0sq_s1 : Enc2 ctx ((s0.mul s0).mul s1) (zMul (zMul (jdSl0 d) (jdSl0 d)) (jdSl1 d)) (zMul (jdD d) (zMul (jdD d) (jdD d))) :=
      enc2_congr (zEq_refl _) (zMul_comm _ _) (enc2_mul hs0sq hs1)
    obtain ⟨hc3_pos, hinvb⟩ := enc2_invPos (enc2_sub h1D3 hs0sq_s1) hokb
    have hb2 : Enc2 ctx (p0.mul (one.add s0)) (b2B d) (zMul (jdD d) (jdD d)) := enc2_mul hp0 (enc2_add h1D hs0)
    have hyB : Enc2 ctx ((p1.add (s1.mul (p0.mul (one.add s0)))).mul ((one.sub ((s0.mul s0).mul s1)).invPos).2) (numYB d) (cycDen3 d) :=
      enc2_cancel_factor (zMul_pos_pos hD hD2) (enc2_congr (zMul_comm _ _) (zEq_refl _)
        (enc2_mul (enc2_add (enc2_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (jdD d)) (enc2_scale_rat hD2 hp1)) (enc2_mul hs1 hb2)) hinvb))
    have ha0B : Enc2 ctx ((((one.sub s0).mul ((p1.add (s1.mul (p0.mul (one.add s0)))).mul ((one.sub ((s0.mul s0).mul s1)).invPos).2)).sub p0))
                         (numA0B d) (denB d) :=
      enc2_congr (zEq_refl _) (zMul_swap_mid (cycDen1 d) (jdD d) (cycDen3 d))
        (enc2_scale_rat hc1_pos (enc2_sub (enc2_mul h1ms0 hyB) (enc2_congr (zMul_comm _ _) (zMul_comm _ _) (enc2_scale_rat hc3_pos hp0))))
    have hzB : Enc2 ctx ((p0.mul (one.add s0)).add ((s0.mul s0).mul ((p1.add (s1.mul (p0.mul (one.add s0)))).mul ((one.sub ((s0.mul s0).mul s1)).invPos).2)))
                        (numZB d) (cycDen3 d) :=
      enc2_cancel_factor hD2 (enc2_congr (numZB_of_yB d) (zEq_refl _)
        (enc2_add (enc2_congr (zMul_comm _ _) (zMul_comm _ _) (enc2_scale_rat hc3_pos hb2)) (enc2_mul hs0sq hyB)))
    have hp1i1 : Enc2 ctx (p1.mul ((one.sub s1).invPos).2) (jdP1 d) (cycDen1 d) :=
      enc2_cancel_factor hD (enc2_congr (zMul_comm _ _) (zEq_refl _) (enc2_mul hp1 hinv1))
    have ha1B : Enc2 ctx ((p1.mul ((one.sub s1).invPos).2).sub ((p0.mul (one.add s0)).add ((s0.mul s0).mul ((p1.add (s1.mul (p0.mul (one.add s0)))).mul ((one.sub ((s0.mul s0).mul s1)).invPos).2))))
                         (numA1B d) (denB d) :=
      enc2_scale_rat hD (enc2_congr (zSub_congr (zMul_comm _ _) (zMul_comm _ _)) (zEq_refl _) (enc2_sub_rat hp1i1 hzB))
    exact tm2Acc_combine haccPrev (nat_pos_of_beq_false h0) ha0B ha1B (comboB_rat_lt d hv hc1_pos hc3_pos)

private theorem tm2StageC_sound (ctx : NoiseCtx) (d : JointDist) (hv : jdValid d)
    (p0 p1 s0 s1 a0i a1i : Tm2)
    (hp0 : Enc2 ctx p0 (jdP0 d) (jdD d)) (hp1 : Enc2 ctx p1 (jdP1 d) (jdD d))
    (hs0 : Enc2 ctx s0 (jdSl0 d) (jdD d)) (hs1 : Enc2 ctx s1 (jdSl1 d) (jdD d))
    (wPrev wC : Nat) (haccPrev : Tm2Acc ctx d wPrev a0i a1i)
    (hokC : (tm2StageC p0 p1 s0 s1 a0i a1i wC).1 = true) :
    Tm2Acc ctx d (wPrev + wC) (tm2StageC p0 p1 s0 s1 a0i a1i wC).2.1 (tm2StageC p0 p1 s0 s1 a0i a1i wC).2.2 := by
  let one := Tm2.pt S2
  have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
  have hD2 : zLt (0, 0) (zMul (jdD d) (jdD d)) := zMul_pos_pos hD hD
  have h1D : Enc2 ctx one (jdD d) (jdD d) := enc2_p_1D hv
  have h1D2 : Enc2 ctx one (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)) := enc2_scale_rat hD h1D
  have h1D3 : Enc2 ctx one (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (jdD d) (zMul (jdD d) (jdD d))) := enc2_scale_rat hD h1D2
  have h1ms0 : Enc2 ctx (one.sub s0) (cycDen0 d) (jdD d) := enc2_sub h1D hs0
  have h1ms1 : Enc2 ctx (one.sub s1) (cycDen1 d) (jdD d) := enc2_sub h1D hs1
  dsimp [tm2StageC] at hokC ⊢
  cases h0 : Nat.beq wC 0 with
  | true => rw [nat_eq_of_beq wC 0 h0]; exact tm2Acc_skip_zero haccPrev
  | false =>
    rw [h0] at hokC
    obtain ⟨hok0, hokc⟩ := bool_and_elim hokC
    obtain ⟨hc0_pos, hinv0⟩ := enc2_invPos h1ms0 hok0
    have hs1sq := enc2_mul hs1 hs1
    obtain ⟨hc4_pos, hinvc⟩ := enc2_invPos (enc2_sub h1D3 (enc2_mul hs0 hs1sq)) hokc
    have hb2 : Enc2 ctx (p1.add (s1.mul p0)) (numY01 d) (zMul (jdD d) (jdD d)) :=
      enc2_add (enc2_scale_rat hD hp1) (enc2_mul hs1 hp0)
    have hyC : Enc2 ctx ((p1.add (s1.mul (p1.add (s1.mul p0)))).mul ((one.sub (s0.mul (s1.mul s1))).invPos).2) (numYC d) (cycDen4 d) :=
      enc2_cancel_factor (zMul_pos_pos hD hD2) (enc2_congr (zMul_comm _ _) (zEq_refl _)
        (enc2_mul (enc2_add (enc2_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (jdD d)) (enc2_scale_rat hD2 hp1)) (enc2_mul hs1 hb2)) hinvc))
    have hp0i0 : Enc2 ctx (p0.mul ((one.sub s0).invPos).2) (jdP0 d) (cycDen0 d) :=
      enc2_cancel_factor hD (enc2_congr (zMul_comm _ _) (zEq_refl _) (enc2_mul hp0 hinv0))
    have ha0C : Enc2 ctx (((p1.add (s1.mul (p1.add (s1.mul p0)))).mul ((one.sub (s0.mul (s1.mul s1))).invPos).2).sub (p0.mul ((one.sub s0).invPos).2))
                         (numA0C d) (denC d) :=
      enc2_congr (zSub_congr (zMul_comm _ _) (zMul_comm _ _)) (zMul_comm _ _) (enc2_sub_rat hyC hp0i0)
    have ha1C : Enc2 ctx ((((p1.mul (one.sub s0)).sub (p0.mul (one.sub s1))).mul ((one.sub (s0.mul (s1.mul s1))).invPos).2))
                         (numA1C d) (denC d) := by
      have hraw := enc2_mul (enc2_sub (enc2_mul hp1 h1ms0) (enc2_mul hp0 h1ms1)) hinvc
      have h1 : Enc2 ctx (((p1.mul (one.sub s0)).sub (p0.mul (one.sub s1))).mul ((one.sub (s0.mul (s1.mul s1))).invPos).2)
                         (zMul (jdD d) (numZC d)) (cycDen4 d) :=
        enc2_cancel_factor hD2 (enc2_congr
          (zEq_trans (zMul_comm (numZC d) _)
            (zEq_trans (zMul_assoc (jdD d) (zMul (jdD d) (jdD d)) (numZC d))
              (zMul_swap_mid (jdD d) (zMul (jdD d) (jdD d)) (numZC d))))
          (zEq_refl _) hraw)
      exact enc2_congr (zEq_trans (zMul_swap_mid (cycDen0 d) (jdD d) (numZC d)) (zMul_congr (zEq_refl _) (zMul_comm (cycDen0 d) (numZC d)))) (zEq_refl _)
        (enc2_scale_rat hc0_pos h1)
    exact tm2Acc_combine haccPrev (nat_pos_of_beq_false h0) ha0C ha1C (comboC_rat_lt d hv hc0_pos hc4_pos)

private theorem tm2StageD_sound (ctx : NoiseCtx) (d : JointDist) (hv : jdValid d)
    (p0 p1 s0 s1 a0i a1i : Tm2)
    (hp0 : Enc2 ctx p0 (jdP0 d) (jdD d)) (hp1 : Enc2 ctx p1 (jdP1 d) (jdD d))
    (hs0 : Enc2 ctx s0 (jdSl0 d) (jdD d)) (hs1 : Enc2 ctx s1 (jdSl1 d) (jdD d))
    (wPrev wD : Nat) (haccPrev : Tm2Acc ctx d wPrev a0i a1i)
    (hokD : (tm2StageD p0 p1 s0 s1 a0i a1i wD).1 = true) :
    Tm2Acc ctx d (wPrev + wD) (tm2StageD p0 p1 s0 s1 a0i a1i wD).2.1 (tm2StageD p0 p1 s0 s1 a0i a1i wD).2.2 := by
  let one := Tm2.pt S2
  have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
  have hD2 : zLt (0, 0) (zMul (jdD d) (jdD d)) := zMul_pos_pos hD hD
  have h1D : Enc2 ctx one (jdD d) (jdD d) := enc2_p_1D hv
  have h1D2 : Enc2 ctx one (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d)) := enc2_scale_rat hD h1D
  have h1D4 : Enc2 ctx one (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))) :=
    enc2_scale_rat hD2 h1D2
  have h1ms0 : Enc2 ctx (one.sub s0) (cycDen0 d) (jdD d) := enc2_sub h1D hs0
  have h1ms1 : Enc2 ctx (one.sub s1) (cycDen1 d) (jdD d) := enc2_sub h1D hs1
  dsimp [tm2StageD] at hokD ⊢
  cases h0 : Nat.beq wD 0 with
  | true => rw [nat_eq_of_beq wD 0 h0]; exact tm2Acc_skip_zero haccPrev
  | false =>
    rw [h0] at hokD
    have hs0sq := enc2_mul hs0 hs0
    have hs1sq := enc2_mul hs1 hs1
    obtain ⟨hc5_pos, hinvd⟩ := enc2_invPos (enc2_sub h1D4 (enc2_mul hs0sq hs1sq)) hokD
    have hb2 : Enc2 ctx (p0.mul (one.add s0)) (b2B d) (zMul (jdD d) (jdD d)) := enc2_mul hp0 (enc2_add h1D hs0)
    have hb3 : Enc2 ctx (p1.add (s1.mul (p0.mul (one.add s0)))) (numYB d) (zMul (jdD d) (zMul (jdD d) (jdD d))) :=
      enc2_add (enc2_congr (zEq_refl _) (zMul_assoc (jdD d) (jdD d) (jdD d)) (enc2_scale_rat hD2 hp1)) (enc2_mul hs1 hb2)
    have hb4 : Enc2 ctx (p1.add (s1.mul (p1.add (s1.mul (p0.mul (one.add s0)))))) (numYD d) (zMul (zMul (jdD d) (jdD d)) (zMul (jdD d) (jdD d))) :=
      enc2_congr (zEq_refl _) (zEq_symm (zMul_assoc (jdD d) (jdD d) _))
        (enc2_add (enc2_congr (zEq_refl _) (zMul_comm _ (jdD d)) (enc2_scale_rat (zMul_pos_pos hD hD2) hp1)) (enc2_mul hs1 hb3))
    have hyD : Enc2 ctx ((p1.add (s1.mul (p1.add (s1.mul (p0.mul (one.add s0)))))).mul ((one.sub ((s0.mul s0).mul (s1.mul s1))).invPos).2)
                        (numYD d) (cycDen5 d) :=
      enc2_cancel_factor (zMul_pos_pos hD2 hD2) (enc2_congr (zMul_comm _ _) (zEq_refl _) (enc2_mul hb4 hinvd))
    have ha0D : Enc2 ctx (((one.sub s0).mul ((p1.add (s1.mul (p1.add (s1.mul (p0.mul (one.add s0)))))).mul ((one.sub ((s0.mul s0).mul (s1.mul s1))).invPos).2)).sub p0)
                         (numA0D d) (denD d) :=
      enc2_sub (enc2_mul h1ms0 hyD) (enc2_congr (zMul_comm _ _) (zMul_comm _ _) (enc2_scale_rat hc5_pos hp0))
    have ha1D : Enc2 ctx (((p1.mul (one.sub (s0.mul s0))).sub ((p0.mul (one.add s0)).mul (one.sub s1))).mul ((one.sub ((s0.mul s0).mul (s1.mul s1))).invPos).2)
                         (numA1D d) (denD d) := by
      have hD3_swap : zEq (zMul (jdD d) (zMul (jdD d) (jdD d))) (zMul (zMul (jdD d) (jdD d)) (jdD d)) :=
        zEq_symm (zMul_assoc (jdD d) (jdD d) (jdD d))
      have hnum := enc2_sub (enc2_mul hp1 (enc2_sub h1D2 hs0sq)) (enc2_congr (zEq_refl _) (zEq_symm hD3_swap) (enc2_mul hb2 h1ms1))
      have hraw := enc2_mul hnum hinvd
      have h1 : Enc2 ctx (((p1.mul (one.sub (s0.mul s0))).sub ((p0.mul (one.add s0)).mul (one.sub s1))).mul ((one.sub ((s0.mul s0).mul (s1.mul s1))).invPos).2)
                         (zMul (jdD d) (numZD d)) (cycDen5 d) :=
        enc2_cancel_factor (zMul_pos_pos hD hD2)
          (enc2_congr
            (zEq_trans (zMul_comm (numZD d) _)
              (zEq_trans (zMul_congr (zMul_assoc (jdD d) (jdD d) (zMul (jdD d) (jdD d))) (zEq_refl _))
                (zEq_trans (zMul_congr (zMul_comm (jdD d) (zMul (jdD d) (zMul (jdD d) (jdD d)))) (zEq_refl _))
                  (zMul_assoc (zMul (jdD d) (zMul (jdD d) (jdD d))) (jdD d) (numZD d)))))
            (zEq_refl _) hraw)
      exact enc2_congr (zEq_symm (zMul_assoc (jdD d) (jdD d) (numZD d))) (zEq_refl _) (enc2_scale_rat hD h1)
    exact tm2Acc_combine haccPrev (nat_pos_of_beq_false h0) ha0D ha1D (comboD_rat_lt d hv hc5_pos)

theorem verifyLeafTm2_sound (b : Box4) (d : JointDist) (hv : jdValid d) (hbv : b.valid) (hin : b.inBox d)
    (wA wB wC wD : Nat) (m0c m1c : Bool)
    (hok : verifyLeafTm2 b wA wB wC wD m0c m1c = true) :
    HasCycleGe d EXACT_TNUM EXACT_TDEN := by
  dsimp [verifyLeafTm2] at hok
  let wSum := wA + wB + wC + wD
  cases hw0 : Nat.beq wSum 0 with
  | true => rw [hw0] at hok; exact Bool.noConfusion hok
  | false =>
    rw [hw0] at hok
    have hwSum_pos : 0 < wSum := nat_pos_of_beq_false hw0
    let ctx := b.toCtx d hv hbv hin
    obtain ⟨hp0, hp1, hp2, hp3⟩ := enc2_p_var b d hv hbv hin
    let p0 : Tm2 := ⟨b.c0 * K_TM, b.r0 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p1 : Tm2 := ⟨b.c1 * K_TM, 0, b.r1 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p2 : Tm2 := ⟨b.c2 * K_TM, 0, 0, b.r2 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let p3 : Tm2 := ⟨b.c3 * K_TM, 0, 0, 0, b.r3 * K_TM, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let s0 := p2.sub p0; let s1 := p3.sub p1; let one := Tm2.pt S2
    have hD : zLt (0, 0) (jdD d) := zLt_ofNat_pos hv.1
    have h1D : Enc2 ctx one (jdD d) (jdD d) := enc2_p_1D hv
    have hs0 : Enc2 ctx s0 (jdSl0 d) (jdD d) := enc2_sub hp2 hp0
    have hs1 : Enc2 ctx s1 (jdSl1 d) (jdD d) := enc2_sub hp3 hp1
    let stA := tm2StageA p0 p1 s0 s1 wA
    let stB := tm2StageB p0 p1 s0 s1 stA.2.1 stA.2.2 wB
    let stC := tm2StageC p0 p1 s0 s1 stB.2.1 stB.2.2 wC
    let stD := tm2StageD p0 p1 s0 s1 stC.2.1 stC.2.2 wD
    cases hall : (stA.1 && stB.1 && stC.1 && stD.1) with
    | false =>
      change (if !(stA.1 && stB.1 && stC.1 && stD.1) then false else _) = true at hok
      rw [hall] at hok; exact Bool.noConfusion hok
    | true =>
      change (if !(stA.1 && stB.1 && stC.1 && stD.1) then false else _) = true at hok
      rw [hall] at hok
      obtain ⟨hABC, hokD⟩ := bool_and_elim hall
      obtain ⟨hAB, hokC⟩ := bool_and_elim hABC
      obtain ⟨hokA, hokB⟩ := bool_and_elim hAB
      have haccA : Tm2Acc ctx d wA stA.2.1 stA.2.2 :=
        tm2StageA_sound ctx d hv p0 p1 s0 s1 hp0 hp1 hs0 hs1 wA hokA
      have haccB : Tm2Acc ctx d (wA + wB) stB.2.1 stB.2.2 :=
        tm2StageB_sound ctx d hv p0 p1 s0 s1 stA.2.1 stA.2.2 hp0 hp1 hs0 hs1 wA wB haccA hokB
      have haccC : Tm2Acc ctx d (wA + wB + wC) stC.2.1 stC.2.2 :=
        tm2StageC_sound ctx d hv p0 p1 s0 s1 stB.2.1 stB.2.2 hp0 hp1 hs0 hs1 (wA + wB) wC haccB hokC
      have haccD : Tm2Acc ctx d wSum stD.2.1 stD.2.2 :=
        tm2StageD_sound ctx d hv p0 p1 s0 s1 stC.2.1 stC.2.2 hp0 hp1 hs0 hs1 (wA + wB + wC) wD haccC hokD
      -- Final 4-sign `loSep` contradiction!
      cases haccD with
      | inl hwin => exact hwin
      | inr hacc =>
        obtain ⟨A0n, A1n, Ad, ha0_raw, ha1_raw, hkind⟩ := hacc
        cases hkind with
        | inl hz => exact False.elim (Nat.ne_of_gt hwSum_pos hz.1)
        | inr hlt =>
          let a0 := if Nat.beq wSum 1 then stD.2.1 else stD.2.1.divPos (wSum : Int)
          let a1 := if Nat.beq wSum 1 then stD.2.2 else stD.2.2.divPos (wSum : Int)
          have ha0 : Enc2 ctx a0 A0n (zMul (zOfNat wSum) Ad) := by
            dsimp [a0]; cases h1 : Nat.beq wSum 1 with
            | true =>
              have hw1 : wSum = 1 := nat_eq_of_beq wSum 1 h1
              rw [hw1]; exact enc2_congr (zEq_refl _) (zEq_symm (zMul_one_l Ad)) ha0_raw
            | false => exact enc2_divPos (wSum : Int) (zLt_ofNat_pos hwSum_pos) ha0_raw
          have ha1 : Enc2 ctx a1 A1n (zMul (zOfNat wSum) Ad) := by
            dsimp [a1]; cases h1 : Nat.beq wSum 1 with
            | true =>
              have hw1 : wSum = 1 := nat_eq_of_beq wSum 1 h1
              rw [hw1]; exact enc2_congr (zEq_refl _) (zEq_symm (zMul_one_l Ad)) ha1_raw
            | false => exact enc2_divPos (wSum : Int) (zLt_ofNat_pos hwSum_pos) ha1_raw
          -- Build M0, M1 enclosures and `|dz_i| ≤ M_i`:
          let m0 := if !m0c then p0.add p2 else ((Tm2.pt (2 * S2)).sub p0).sub p2
          let m1 := if !m1c then p1.add p3 else ((Tm2.pt (2 * S2)).sub p1).sub p3
          have h2D : Enc2 ctx (Tm2.pt (2 * S2)) (zMul (2, 0) (jdD d)) (jdD d) :=
            enc2_cancel_factor (zLt_ofNat_pos (by decide : 0 < S2_nat))
              (enc2_congr
                (zEq_trans (zMul_comm (jdD d) _)
                  (zEq_trans (zMul_congr (toZ_mul 2 S2) (zEq_refl (jdD d)))
                    (zEq_trans (zMul_assoc (2, 0) (zOfNat S2_nat) (jdD d)) (zMul_swap_mid (2, 0) (zOfNat S2_nat) (jdD d)))))
                (zMul_comm (jdD d) (zOfNat S2_nat))
                (enc2_scale_rat hD (enc2_pt ctx (2 * S2))))
          have hm0_spec : ∃ M0 : Z, Enc2 ctx m0 M0 (jdD d) ∧ zAbsLe (jdDz0 d) M0 := by
            dsimp [m0]; cases m0c with
            | false =>
              exact ⟨zAdd (jdP0 d) (jdP2 d), enc2_add hp0 hp2,
                zAbsLe_congr (zEq_refl _) (rfl : zEq (zOfNat (d.p1Num false false + d.p1Num true false)) (zAdd (jdP0 d) (jdP2 d))) (jd_dz_abs_le_p1 d false)⟩
            | true  =>
              exact ⟨zSub (zSub (zMul (2, 0) (jdD d)) (jdP0 d)) (jdP2 d), enc2_sub (enc2_sub h2D hp0) hp2,
                zAbsLe_congr (zEq_refl _) (zEq_sub_add_assoc (zMul (2, 0) (jdD d)) (jdP0 d) (jdP2 d)) (jd_dz_abs_le_p0 d hv false)⟩
          have hm1_spec : ∃ M1 : Z, Enc2 ctx m1 M1 (jdD d) ∧ zAbsLe (jdDz1 d) M1 := by
            dsimp [m1]; cases m1c with
            | false =>
              exact ⟨zAdd (jdP1 d) (jdP3 d), enc2_add hp1 hp3,
                zAbsLe_congr (zEq_refl _) (rfl : zEq (zOfNat (d.p1Num false true + d.p1Num true true)) (zAdd (jdP1 d) (jdP3 d))) (jd_dz_abs_le_p1 d true)⟩
            | true  =>
              exact ⟨zSub (zSub (zMul (2, 0) (jdD d)) (jdP1 d)) (jdP3 d), enc2_sub (enc2_sub h2D hp1) hp3,
                zAbsLe_congr (zEq_refl _) (zEq_sub_add_assoc (zMul (2, 0) (jdD d)) (jdP1 d) (jdP3 d)) (jd_dz_abs_le_p0 d hv true)⟩
          obtain ⟨M0, hm0, hdz0_le⟩ := hm0_spec
          obtain ⟨M1, hm1, hdz1_le⟩ := hm1_spec
          let WAD := zMul (zMul (zOfNat wSum) Ad) (jdD d)
          have hWAD_pos : zLt (0, 0) WAD := zMul_pos_pos (zMul_pos_pos (zLt_ofNat_pos hwSum_pos) ha0_raw.1) hD
          have ht0 : Enc2 ctx (a0.mul m0) (zMul A0n M0) WAD := enc2_mul ha0 hm0
          have ht1 : Enc2 ctx (a1.mul m1) (zMul A1n M1) WAD := enc2_mul ha1 hm1
          have hbase : Enc2 ctx (Tm2.pt (3 * S2)) (zMul (3, 0) WAD) WAD :=
            enc2_cancel_factor (zLt_ofNat_pos (by decide : 0 < S2_nat))
              (enc2_congr
                (zEq_trans (zMul_comm WAD _)
                  (zEq_trans (zMul_congr (toZ_mul 3 S2) (zEq_refl WAD))
                    (zEq_trans (zMul_assoc (3, 0) (zOfNat S2_nat) WAD) (zMul_swap_mid (3, 0) (zOfNat S2_nat) WAD))))
                (zMul_comm WAD (zOfNat S2_nat)) (enc2_scale_rat hWAD_pos (enc2_pt ctx (3 * S2))))
          obtain ⟨h123, hpp⟩ := bool_and_elim hok
          obtain ⟨h12, hpm⟩ := bool_and_elim h123
          obtain ⟨hmm, hmp⟩ := bool_and_elim h12
          -- Helper: from sign choice `(sg0, sg1)` with `loSep ≥ EXACT_TGT2` and `-sg0*A0n*M0 ≤ dz0*A0n` and `-sg1*A1n*M1 ≤ dz1*A1n`, derive `False`!
          have finish (sg0 sg1 : Int)
              (hlo : iLe EXACT_TGT2 (((Tm2.pt (3 * S2)).sub ((a0.mul m0).scaleInt sg0)).sub ((a1.mul m1).scaleInt sg1)).loSep = true)
              (hb0 : zLe (zNeg (zMul (toZ sg0) (zMul A0n M0))) (zMul (jdDz0 d) A0n))
              (hb1 : zLe (zNeg (zMul (toZ sg1) (zMul A1n M1))) (zMul (jdDz1 d) A1n)) : False := by
            have hf := enc2_sub (enc2_sub hbase (enc2_scaleInt sg0 ht0)) (enc2_scaleInt sg1 ht1)
            have hsep := enc2_loSep_sound hf
            have htgt := zMul_le_mul_nonneg (zLe_of_zLt hWAD_pos) (zLe_of_iLe _ _ hlo)
            have hge1 := zLe_trans htgt hsep
            -- Upper bound RHS using hb0 & hb1:
            have h3WAD : zEq (zMul (3, 0) WAD) (zMul (zOfNat (3 * wSum)) (zMul (jdD d) Ad)) :=
              zEq_trans (zEq_symm (zMul_assoc (3, 0) (zMul (zOfNat wSum) Ad) (jdD d)))
                (zEq_trans (zMul_congr (zEq_trans (zEq_symm (zMul_assoc (3, 0) (zOfNat wSum) Ad)) (zMul_congr (zMul_ofNat 3 wSum) (zEq_refl Ad))) (zEq_refl (jdD d)))
                  (zEq_trans (zMul_assoc (zOfNat (3 * wSum)) Ad (jdD d)) (zMul_congr (zEq_refl _) (zMul_comm Ad (jdD d)))))
            have hsub2 (u v w : Z) : zEq (zSub (zSub u v) w) (zAdd u (zAdd (zNeg v) (zNeg w))) :=
              zEq_trans (rfl : zEq (zSub (zSub u v) w) (zAdd (zAdd u (zNeg v)) (zNeg w))) (zAdd_assoc u (zNeg v) (zNeg w))
            have hrhs_le : zLe (zSub (zSub (zMul (3, 0) WAD) (zMul (toZ sg0) (zMul A0n M0))) (zMul (toZ sg1) (zMul A1n M1)))
                               (zAdd (zMul (zOfNat (3 * wSum)) (zMul (jdD d) Ad)) (zAdd (zMul (jdDz0 d) A0n) (zMul (jdDz1 d) A1n))) :=
              zLe_congr (zEq_symm (hsub2 _ _ _)) (zEq_refl _) (zLe_add (zLe_of_zEq h3WAD) (zLe_add hb0 hb1))
            have hge2 := zLe_trans hge1 (zMul_le_mul_nonneg (zLe_of_zLt (zLt_ofNat_pos (by decide : 0 < S2_nat))) hrhs_le)
            -- Cancel K_TM_nat = 16 > 0 from `EXACT_TGT2 * WAD ≤ S2_nat * (...)`!
            have h16_pos : zLt (0, 0) (zOfNat K_TM_nat) := zLt_ofNat_pos (by decide : 0 < K_TM_nat)
            have hL16 : zEq (zMul (zOfNat K_TM_nat) (zMul (zOfNat (EXACT_TNUM * wSum)) (zMul (jdD d) Ad))) (zMul WAD (toZ EXACT_TGT2)) := by
              have htg : zEq (toZ EXACT_TGT2) (zMul (zOfNat K_TM_nat) (zOfNat EXACT_TNUM)) := rfl
              refine zEq_trans ?_ (zMul_congr (zEq_refl WAD) (zEq_symm htg))
              refine zEq_trans (zMul_congr (zEq_refl _) (zMul_congr (zEq_symm (zMul_ofNat EXACT_TNUM wSum)) (zEq_refl _))) ?_
              refine zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zMul_assoc (zOfNat EXACT_TNUM) (zOfNat wSum) _)
                (zMul_congr (zEq_refl _) (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (jdD d) Ad)) (zEq_symm (zMul_assoc (zOfNat wSum) Ad (jdD d))))))) ?_
              exact zEq_trans (zEq_symm (zMul_assoc (zOfNat K_TM_nat) (zOfNat EXACT_TNUM) WAD)) (zMul_comm _ WAD)
            have hR16 : zEq (zMul (zOfNat S2_nat) (zAdd (zMul (zOfNat (3 * wSum)) (zMul (jdD d) Ad)) (zAdd (zMul (jdDz0 d) A0n) (zMul (jdDz1 d) A1n))))
                            (zMul (zOfNat K_TM_nat) (zMul (zOfNat EXACT_TDEN) (zAdd (zMul (zOfNat (3 * wSum)) (zMul (jdD d) Ad)) (zAdd (zMul (jdDz0 d) A0n) (zMul (jdDz1 d) A1n))))) :=
              zEq_trans (zMul_congr (rfl : zEq (zOfNat S2_nat) (zMul (zOfNat K_TM_nat) (zOfNat EXACT_TDEN))) (zEq_refl _))
                (zMul_assoc (zOfNat K_TM_nat) (zOfNat EXACT_TDEN) _)
            have hge3 := zLe_of_mul_pos h16_pos (zLe_congr (zEq_symm hL16) hR16 hge2)
            exact Nat.not_lt_of_ge hge3 hlt.2
          -- Sign-based bound lemma:
          have hsign_pos (A dz M : Z) (hA : zLe (0, 0) A) (hdz : zAbsLe dz M) :
              zLe (zNeg (zMul (toZ 1) (zMul A M))) (zMul dz A) :=
            zLe_congr (zEq_trans (zMul_neg_r A M) (zEq_symm (zNeg_congr (zMul_one_l (zMul A M))))) (zMul_comm A dz)
              (zMul_le_mul_nonneg hA hdz.1)
          have hsign_neg (A dz M : Z) (hA : zLe A (0, 0)) (hdz : zAbsLe dz M) :
              zLe (zNeg (zMul (toZ (-1)) (zMul A M))) (zMul dz A) := by
            have hAn : zLe (0, 0) (zNeg A) := zLe_neg hA
            have h1 := zMul_le_mul_nonneg hAn (zLe_neg hdz.2)
            refine zLe_congr ?_ ?_ h1
            · have hm1 : zEq (toZ (-1)) (zNeg (1, 0)) := rfl
              exact zEq_trans (zMul_neg_l A (zNeg M))
                (zEq_trans (zNeg_congr (zMul_neg_r A M))
                  (zEq_symm (zNeg_congr (zEq_trans (zMul_congr hm1 (zEq_refl _)) (zEq_trans (zMul_neg_l (1, 0) _) (zNeg_congr (zMul_one_l _)))))))
            · exact zEq_trans (zMul_neg_l A (zNeg dz)) (zEq_trans (zNeg_congr (zMul_neg_r A dz)) (zEq_trans (zNeg_neg _) (zMul_comm A dz)))
          cases Nat.le_total A0n.2 A0n.1 with
          | inl h0p =>
            have hA0_nn : zLe (0, 0) A0n := by dsimp [zLe]; rw [Nat.zero_add]; exact h0p
            cases Nat.le_total A1n.2 A1n.1 with
            | inl h1p =>
              have hA1_nn : zLe (0, 0) A1n := by dsimp [zLe]; rw [Nat.zero_add]; exact h1p
              exact False.elim (finish 1 1 hpp (hsign_pos A0n (jdDz0 d) M0 hA0_nn hdz0_le) (hsign_pos A1n (jdDz1 d) M1 hA1_nn hdz1_le))
            | inr h1n =>
              have hA1_le : zLe A1n (0, 0) := by dsimp [zLe]; rw [Nat.zero_add]; exact h1n
              exact False.elim (finish 1 (-1) hpm (hsign_pos A0n (jdDz0 d) M0 hA0_nn hdz0_le) (hsign_neg A1n (jdDz1 d) M1 hA1_le hdz1_le))
          | inr h0n =>
            have hA0_le : zLe A0n (0, 0) := by dsimp [zLe]; rw [Nat.zero_add]; exact h0n
            cases Nat.le_total A1n.2 A1n.1 with
            | inl h1p =>
              have hA1_nn : zLe (0, 0) A1n := by dsimp [zLe]; rw [Nat.zero_add]; exact h1p
              exact False.elim (finish (-1) 1 hmp (hsign_neg A0n (jdDz0 d) M0 hA0_le hdz0_le) (hsign_pos A1n (jdDz1 d) M1 hA1_nn hdz1_le))
            | inr h1n =>
              have hA1_le : zLe A1n (0, 0) := by dsimp [zLe]; rw [Nat.zero_add]; exact h1n
              exact False.elim (finish (-1) (-1) hmm (hsign_neg A0n (jdDz0 d) M0 hA0_le hdz0_le) (hsign_neg A1n (jdDz1 d) M1 hA1_le hdz1_le))

/-! ## Section 5: Hybrid Exact Certificate Tree (`ExactCertTree`) & Global Theorem (Part C) -/

/-- Executable check that box `b` is completely contained inside `B_loc`. -/
def inLocalBoxCheck (b : Box4) : Bool :=
  iLe LOC_LO0 (b.c0 - b.r0) && iLe (b.c0 + b.r0) LOC_HI0 &&
  iLe LOC_LO1 (b.c1 - b.r1) && iLe (b.c1 + b.r1) LOC_HI1 &&
  iLe LOC_LO2 (b.c2 - b.r2) && iLe (b.c2 + b.r2) LOC_HI2 &&
  iLe LOC_LO3 (b.c3 - b.r3) && iLe (b.c3 + b.r3) LOC_HI3

private theorem inLocalBoxCheck_sound (b : Box4) (d : JointDist) (hin : b.inBox d)
    (hok : inLocalBoxCheck b = true) : inLocalBox d := by
  dsimp [inLocalBoxCheck] at hok
  obtain ⟨h0123456, hhi3⟩ := bool_and_elim hok
  obtain ⟨h012345, hlo3⟩ := bool_and_elim h0123456
  obtain ⟨h01234, hhi2⟩ := bool_and_elim h012345
  obtain ⟨h0123, hlo2⟩ := bool_and_elim h01234
  obtain ⟨h012, hhi1⟩ := bool_and_elim h0123
  obtain ⟨h01, hlo1⟩ := bool_and_elim h012
  obtain ⟨_, hhi0⟩ := bool_and_elim h01
  have hlo (c r bound : Int) (p k : Nat) (hbound : zEq (toZ bound) (zOfNat (k * 9600)))
      (h : zAbsLe (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))) (zMul (toZ r) (zOfNat d.D)))
      (hb : iLe bound (c - r) = true) : k * d.D ≤ 128 * p := by
    have h1 := zLe_add_r (zMul (toZ c) (zOfNat d.D)) h.1
    have hcr : zLe (zMul (toZ (c - r)) (zOfNat d.D)) (zOfNat (S_nat * p)) :=
      zLe_congr (zEq_symm (zEq_trans (zMul_congr (toZ_sub c r) (zEq_refl _))
        (zEq_trans (zSub_mul (toZ c) (toZ r) _) (zEq_trans (rfl : zEq (zSub _ _) (zAdd _ (zNeg _))) (zAdd_comm _ _))))) (zAdd_sub_cancel _ _) h1
    have hk := zLe_congr (zEq_trans (zMul_congr hbound (zEq_refl _)) (zMul_ofNat (k * 9600) d.D)) (zEq_refl _)
                 (zLe_trans (zMul_le_mul_nonneg_r_nat d.D (zLe_of_iLe _ _ hb)) hcr)
    have hnat : 9600 * (k * d.D) ≤ 9600 * (128 * p) := by
      dsimp [zLe, zOfNat] at hk
      have hL : 9600 * (k * d.D) = k * 9600 * d.D := by rw [Nat.mul_comm 9600 (k * d.D), assoc2 k d.D 9600, Nat.mul_comm d.D 9600, ← assoc2 k 9600 d.D]
      have hR : 9600 * (128 * p) = S_nat * p := by have hS : 9600 * 128 = S_nat := rfl; rw [← assoc2 9600 128 p, hS]
      rw [hL, hR]; exact hk
    exact le_of_mul_le_mul_l (by decide : 0 < 9600) hnat
  have hhi (c r bound : Int) (p k : Nat) (hbound : zEq (toZ bound) (zOfNat (k * 9600)))
      (h : zAbsLe (zSub (zOfNat (S_nat * p)) (zMul (toZ c) (zOfNat d.D))) (zMul (toZ r) (zOfNat d.D)))
      (hb : iLe (c + r) bound = true) : 128 * p ≤ k * d.D := by
    have h1 := zLe_add_r (zMul (toZ c) (zOfNat d.D)) h.2
    have hcr : zLe (zOfNat (S_nat * p)) (zMul (toZ (c + r)) (zOfNat d.D)) :=
      zLe_congr (zAdd_sub_cancel _ _)
        (zEq_trans (zAdd_comm _ _) (zEq_trans (zEq_symm (zAdd_mul (toZ c) (toZ r) _)) (zMul_congr (zEq_symm (toZ_add c r)) (zEq_refl _)))) h1
    have hk := zLe_congr (zEq_refl _) (zEq_trans (zMul_congr hbound (zEq_refl _)) (zMul_ofNat (k * 9600) d.D))
                 (zLe_trans hcr (zMul_le_mul_nonneg_r_nat d.D (zLe_of_iLe _ _ hb)))
    have hnat : 9600 * (128 * p) ≤ 9600 * (k * d.D) := by
      dsimp [zLe, zOfNat] at hk
      have hL : 9600 * (128 * p) = S_nat * p := by have hS : 9600 * 128 = S_nat := rfl; rw [← assoc2 9600 128 p, hS]
      have hR : 9600 * (k * d.D) = k * 9600 * d.D := by rw [Nat.mul_comm 9600 (k * d.D), assoc2 k d.D 9600, Nat.mul_comm d.D 9600, ← assoc2 k 9600 d.D]
      rw [hL, hR]; exact hk
    exact le_of_mul_le_mul_l (by decide : 0 < 9600) hnat
  exact ⟨hhi b.c0 b.r0 LOC_HI0 (d.p1Num false false) 1 rfl hin.1 hhi0,
         hlo b.c1 b.r1 LOC_LO1 (d.p1Num false true)  80 rfl hin.2.1 hlo1,
         hhi b.c1 b.r1 LOC_HI1 (d.p1Num false true)  82 rfl hin.2.1 hhi1,
         hlo b.c2 b.r2 LOC_LO2 (d.p1Num true  false) 53 rfl hin.2.2.1 hlo2,
         hhi b.c2 b.r2 LOC_HI2 (d.p1Num true  false) 55 rfl hin.2.2.1 hhi2,
         hlo b.c3 b.r3 LOC_LO3 (d.p1Num true  true)  80 rfl hin.2.2.2 hlo3,
         hhi b.c3 b.r3 LOC_HI3 (d.p1Num true  true)  82 rfl hin.2.2.2 hhi3⟩
  where
    zMul_le_mul_nonneg_r_nat (n : Nat) {a b : Z} (h : zLe a b) : zLe (zMul a (zOfNat n)) (zMul b (zOfNat n)) :=
      zLe_congr (zMul_comm (zOfNat n) a) (zMul_comm (zOfNat n) b)
        (zMul_le_mul_nonneg (by dsimp [zLe, zOfNat]; exact Nat.zero_le _) h)

/-- Hybrid Exact B&B Certificate Tree combining:
    - `sym`: fundamental-domain symmetry prune,
    - `loc`: local `ℤ[√3]` exact algebraic closure inside `B_loc`,
    - `lf` / `lf01`: 1st-order Affine Arithmetic + 64-vertex Lagrangian dual at `3027889 / 1228800 > 2√3 - 1`,
    - `tm2`: 2nd-order Taylor Model (`loSep`) on zero-bias combinations `F_A..F_D` at `3027889 / 1228800`,
    - `sp`: exact dyadic box bisection along axis `dim ∈ {0, 1, 2, 3}`. -/
inductive ExactCertTree where
  | sym  : ExactCertTree
  | loc  : ExactCertTree
  | lf   : Nat → Nat → Nat → Nat → Nat → Nat → Int → Int → Int → Int → ExactCertTree
  | lf01 : Int → Int → Int → Int → Int → Int → Int → Int → ExactCertTree
  | tm2  : Nat → Nat → Nat → Nat → Bool → Bool → ExactCertTree
  | sp   : Nat → ExactCertTree → ExactCertTree → ExactCertTree

/-- Executable exact B&B certificate tree verifier (reduces by kernel `rfl`). -/
def verifyExactTree (b : Box4) : ExactCertTree → Bool
  | .sym =>
    iLt ((b.c1 + b.r1) + (b.c3 + b.r3)) ((b.c0 - b.r0) + (b.c2 - b.r2)) ||
    iLt (2 * S) ((b.c0 - b.r0) + (b.c2 - b.r2) + (b.c1 - b.r1) + (b.c3 - b.r3))
  | .loc => inLocalBoxCheck b
  | .lf l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 => verifyLeaf b l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 EXACT_TGT
  | .lf01 m00 m01 m02 m03 m10 m11 m12 m13 => verifyLeaf01 b m00 m01 m02 m03 m10 m11 m12 m13 EXACT_TGT
  | .tm2 wA wB wC wD m0c m1c => verifyLeafTm2 b wA wB wC wD m0c m1c
  | .sp dim l r =>
    match dim with
    | 0 =>
      let hr := Int.tdiv b.r0 2
      if iLe (2 * hr) b.r0 && iLe b.r0 (2 * hr) then
        verifyExactTree { b with c0 := b.c0 - hr, r0 := hr } l &&
        verifyExactTree { b with c0 := b.c0 + hr, r0 := hr } r
      else false
    | d1 + 1 =>
      match d1 with
      | 0 =>
        let hr := Int.tdiv b.r1 2
        if iLe (2 * hr) b.r1 && iLe b.r1 (2 * hr) then
          verifyExactTree { b with c1 := b.c1 - hr, r1 := hr } l &&
          verifyExactTree { b with c1 := b.c1 + hr, r1 := hr } r
        else false
      | d2 + 1 =>
        match d2 with
        | 0 =>
          let hr := Int.tdiv b.r2 2
          if iLe (2 * hr) b.r2 && iLe b.r2 (2 * hr) then
            verifyExactTree { b with c2 := b.c2 - hr, r2 := hr } l &&
            verifyExactTree { b with c2 := b.c2 + hr, r2 := hr } r
          else false
        | _ + 1 =>
          let hr := Int.tdiv b.r3 2
          if iLe (2 * hr) b.r3 && iLe b.r3 (2 * hr) then
            verifyExactTree { b with c3 := b.c3 - hr, r3 := hr } l &&
            verifyExactTree { b with c3 := b.c3 + hr, r3 := hr } r
          else false

/-- Soundness of `verifyExactTree` on any valid sub-box `b` in the fundamental domain. -/
theorem verifyExactTree_sound (t : ExactCertTree) (b : Box4) (d : JointDist) (hv : jdValid d)
    (hbv : b.valid) (hin : b.inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D)
    (hok : verifyExactTree b t = true) :
    HasCycleGe2Sqrt3Sub1 d := by
  have htgt : zLe (zOfNat (EXACT_TNUM * S_nat)) (zMul (zOfNat EXACT_TDEN) (toZ EXACT_TGT)) := by
    dsimp [EXACT_TNUM, EXACT_TDEN, EXACT_TGT, S_nat, zLe, zMul, toZ, zOfNat]
    exact Nat.le_refl _
  induction t generalizing b with
  | sym => exact False.elim (sym_prune_sound b d hv hin hs01 hsum hok)
  | loc => exact local_box_exact_sound d hv (inLocalBoxCheck_sound b d hin hok)
  | lf l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 =>
    exact hasCycleGe2Sqrt3Sub1_of_exact_rat d
      (verifyLeaf_sound b d hv hbv hin EXACT_TNUM EXACT_TDEN EXACT_TGT htgt l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 hok)
  | lf01 m00 m01 m02 m03 m10 m11 m12 m13 =>
    exact hasCycleGe2Sqrt3Sub1_of_exact_rat d
      (verifyLeaf01_sound b d hv hbv hin EXACT_TNUM EXACT_TDEN EXACT_TGT htgt m00 m01 m02 m03 m10 m11 m12 m13 hok)
  | tm2 wA wB wC wD m0c m1c =>
    exact hasCycleGe2Sqrt3Sub1_of_exact_rat d
      (verifyLeafTm2_sound b d hv hbv hin wA wB wC wD m0c m1c hok)
  | sp dim l r ihl ihr =>
    dsimp [verifyExactTree] at hok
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

/-- Master Global Exact Lower Bound Bridge (0 Axioms):
    Any `t : ExactCertTree` passing `verifyExactTree rootBox t = true` yields the
    global irrational lower bound `∀ d, jdValid d → HasCycleGe2Sqrt3Sub1 d`
    (every valid Tier 3 randomized 2-state Moore controller has a cycle in `Σ₆`
    with exact invariant stationary cost `≥ 2√3 - 1`, proved in pure `Nat` arithmetic). -/
theorem verifyExactTree_global_sound (t : ExactCertTree)
    (hok : verifyExactTree rootBox t = true) :
    ∀ d : JointDist, jdValid d → HasCycleGe2Sqrt3Sub1 d :=
  reduce_exact_to_fundamental_domain fun d hv hs01 hsum =>
    verifyExactTree_sound t rootBox d hv rootBox_valid (rootBox_inBox d hv) hs01 hsum hok

end Track1ExactLowerBound
