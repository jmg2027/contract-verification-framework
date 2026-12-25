import Std
set_option autoImplicit false

/-!
Quantitative Cost & BWC ($\alpha$-Robustness) Crossover between
Schema B (3-state WAL) and Schema C (4-state WAL) WITH Asymmetric `F_FULLFSYNC` Costs!

Separates:
- `cFsync`: `F_FULLFSYNC` physical SSD flush cost (`G1-boot`, ~ms on macOS APFS)
- `cCache`: kernel page-cache WAL write cost (`G1-proc`, ~10µs on macOS APFS, `cCache ≪ cFsync`)

Matches `MacOSRecovery.asymmetric_fsync_safe` (`⟨false, true, true⟩`):
- Schema B (`Issued` + `Receipt`, both `F_FULLFSYNC`): normal cost = `2 * cFsync`
- Schema C (`Intent` page-cache + `Started` `F_FULLFSYNC` + `Receipt` `F_FULLFSYNC`):
  normal cost = `2 * cFsync + cCache`!
Thus the `2 * cFsync` cancels out completely, leaving ONLY `cCache` on the LHS!

Pure constructive `Nat` arithmetic — ZERO axiom dependencies on Lean 4.16.0 and 4.33.1.
-/

namespace CostCrossover

/-- Scaled nominal expected cost of Schema B (`den * E[Cost_B]`). -/
def nomB (cFsync cQuar num den : Nat) : Nat :=
  den * (2 * cFsync) + num * cQuar

/-- Scaled nominal expected cost of Schema C (`den * E[Cost_C]`) with asymmetric fsync
(`Intent` = `cCache`, `Started` = `cFsync`, `Receipt` = `cFsync`). -/
def nomC (cFsync cCache cRetry num den : Nat) : Nat :=
  den * (2 * cFsync + cCache) + num * cRetry

private theorem add_lt_add_left_iff (k a b : Nat) : k + a < k + b ↔ a < b :=
  ⟨Nat.lt_of_add_lt_add_left, fun h => Nat.add_lt_add_left h k⟩

private theorem add_lt_add_right_iff (k a b : Nat) : a + k < b + k ↔ a < b :=
  ⟨Nat.lt_of_add_lt_add_right, fun h => Nat.add_lt_add_right h k⟩

private theorem sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => exact Nat.add_zero a
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b h)
    | succ a =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem add_mul_zero_ax (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Exact nominal crossover with separated `cFsync` and `cCache`:
`2 * cFsync` cancels out completely; Schema C strictly beats Schema B iff
`den * cCache < num * (cQuar - cRetry)`. -/
theorem nominal_crossover_iff (cFsync cCache cRetry cQuar num den : Nat) (hqr : cRetry ≤ cQuar) :
    nomC cFsync cCache cRetry num den < nomB cFsync cQuar num den ↔
      den * cCache < num * (cQuar - cRetry) := by
  unfold nomC nomB
  have h1 : den * (2 * cFsync + cCache) = den * (2 * cFsync) + den * cCache :=
    Nat.mul_add den (2 * cFsync) cCache
  have hq : cQuar = cRetry + (cQuar - cRetry) := by
    rw [Nat.add_comm, sub_add_cancel hqr]
  have h2 : num * cQuar = num * cRetry + num * (cQuar - cRetry) := by
    have hmul : num * cQuar = num * (cRetry + (cQuar - cRetry)) := congrArg (num * ·) hq
    rw [hmul, Nat.mul_add]
  rw [h1, h2, Nat.add_assoc]
  refine (add_lt_add_left_iff _ _ _).trans ?_
  rw [Nat.add_comm (num * cRetry)]
  exact add_lt_add_right_iff _ _ _

/-- Scaled BWC $\alpha$-robust cost (`(x + y) * den * ((1 - α) * μ + α * W)`). -/
def robB (cFsync cQuar num den x y : Nat) : Nat :=
  x * nomB cFsync cQuar num den + y * (den * (2 * cFsync + cQuar))

def robC (cFsync cCache cRetry num den x y : Nat) : Nat :=
  x * nomC cFsync cCache cRetry num den + y * (den * (2 * cFsync + cCache + cRetry))

/-- Zero-nominal-crash BWC crossover (`num = 0`, `den = 1`) with separated `cFsync`/`cCache`:
Even when nominal pre-spawn crash rate is 0%, Schema C strictly beats Schema B
under $\alpha = y / (x + y)$ contamination iff `(x + y) * cCache < y * (cQuar - cRetry)`.
Notice `cFsync` cancels completely! -/
theorem zero_nominal_bwc_crossover_iff (cFsync cCache cRetry cQuar x y : Nat)
    (hqr : cRetry ≤ cQuar) :
    robC cFsync cCache cRetry 0 1 x y < robB cFsync cQuar 0 1 x y ↔
      (x + y) * cCache < y * (cQuar - cRetry) := by
  unfold robC robB nomC nomB
  have hmul0 : ∀ a, 0 * a = 0 := Nat.zero_mul
  have hmul1 : ∀ a, 1 * a = a := Nat.one_mul
  have hadd0 : ∀ a, a + 0 = a := Nat.add_zero
  rw [hmul1, hmul1, hmul1, hmul1, hmul0, hmul0, hadd0, hadd0]
  have hC : x * (2 * cFsync + cCache) + y * (2 * cFsync + cCache + cRetry) =
      (x + y) * (2 * cFsync) + ((x + y) * cCache + y * cRetry) := by
    rw [Nat.mul_add x (2 * cFsync) cCache,
        Nat.mul_add y (2 * cFsync + cCache) cRetry,
        Nat.mul_add y (2 * cFsync) cCache,
        add_mul_zero_ax x y (2 * cFsync),
        add_mul_zero_ax x y cCache]
    have rearr : ∀ a b c d e : Nat,
        (a + b) + ((c + d) + e) = (a + c) + ((b + d) + e) := fun a b c d e => by
      rw [← Nat.add_assoc (a + b), Nat.add_assoc a b (c + d),
          ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d,
          ← Nat.add_assoc a c (b + d), Nat.add_assoc (a + c)]
    exact rearr (x * (2 * cFsync)) (x * cCache) (y * (2 * cFsync)) (y * cCache) (y * cRetry)
  have hq : cQuar = cRetry + (cQuar - cRetry) := by
    rw [Nat.add_comm, sub_add_cancel hqr]
  have hB : x * (2 * cFsync) + y * (2 * cFsync + cQuar) =
      (x + y) * (2 * cFsync) + (y * (cQuar - cRetry) + y * cRetry) := by
    rw [Nat.mul_add y (2 * cFsync) cQuar, ← Nat.add_assoc, ← add_mul_zero_ax x y (2 * cFsync)]
    have hmul : y * cQuar = y * (cRetry + (cQuar - cRetry)) := congrArg (y * ·) hq
    rw [hmul, Nat.mul_add, Nat.add_comm (y * cRetry)]
  rw [hC, hB]
  exact (add_lt_add_left_iff _ _ _).trans (add_lt_add_right_iff _ _ _)

/-- Concrete macOS APFS witness:
`cFsync = 100` (~ms `F_FULLFSYNC`), `cCache = 1` (~10µs page-cache write),
`cRetry = 200` (2× fsync), `cQuar = 10200` (100× fsync = 10,000× cache write).
At 0% nominal crashes, Schema B wins nominally (`200 < 201`),
yet already at `α = 2 / 10001` (~0.02% adversarial failure), Schema C strictly dominates Schema B! -/
theorem macos_bwc_reversal :
    nomB 100 10200 0 1 < nomC 100 1 200 0 1 ∧
    robC 100 1 200 0 1 9999 2 < robB 100 10200 0 1 9999 2 :=
  ⟨by decide, by decide⟩

end CostCrossover
