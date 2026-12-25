import RetryModel

/-!
고정된 정책의 힌트별 비용을 v, 명목 평균의 100배를 base100으로 둔다.
비어 있지 않은 목록에서 각 힌트의 출현 비율이 교체할 20%의 분포다.
분모가 같은 정수 빈도로 나타내면 임의의 유리 확률분포를 표현할 수 있다.
-/

set_option autoImplicit false
namespace Retry

def peak (v : Hint → Nat) : Nat :=
  max (max (max (v .a) (v .b)) (max (v .c) (v .d)))
      (max (max (v .e) (v .f)) (max (v .g) (v .h)))

private theorem viaLeft {x a b : Nat} (p : x ≤ a) : x ≤ max a b := by
  rw [Nat.max_def]
  split
  · exact Nat.le_trans p ‹a ≤ b›
  · exact p

private theorem viaRight {x a b : Nat} (p : x ≤ b) : x ≤ max a b := by
  rw [Nat.max_def]
  split
  · exact p
  · exact Nat.le_trans p (Nat.le_of_not_ge ‹¬a ≤ b›)

theorem peak_upper (v : Hint → Nat) (i : Hint) : v i ≤ peak v := by
  unfold peak
  cases i
  · exact viaLeft (viaLeft (viaLeft (Nat.le_refl _)))
  · exact viaLeft (viaLeft (viaRight (Nat.le_refl _)))
  · exact viaLeft (viaRight (viaLeft (Nat.le_refl _)))
  · exact viaLeft (viaRight (viaRight (Nat.le_refl _)))
  · exact viaRight (viaLeft (viaLeft (Nat.le_refl _)))
  · exact viaRight (viaLeft (viaRight (Nat.le_refl _)))
  · exact viaRight (viaRight (viaLeft (Nat.le_refl _)))
  · exact viaRight (viaRight (viaRight (Nat.le_refl _)))

private theorem attainedPair {v : Hint → Nat} {a b : Nat}
    (p : ∃ i, v i = a) (q : ∃ i, v i = b) : ∃ i, v i = max a b := by
  rw [Nat.max_def]
  by_cases le : a ≤ b
  · rw [if_pos le]
    exact q
  rw [if_neg le]
  exact p

theorem peak_attained (v : Hint → Nat) : ∃ i, v i = peak v := by
  unfold peak
  repeat' first | apply attainedPair | exact ⟨_, rfl⟩

/-- 혼합 평균의 500배에 표본 수를 곱한 값. 나눗셈을 하지 않아 반올림이 없다. -/
def mixedTotal500 (v : Hint → Nat) (base100 : Nat) : List Hint → Nat
  | [] => 0
  | i :: xs => mixedTotal500 v base100 xs + (4 * base100 + 100 * v i)

theorem mixed_upper (v : Hint → Nat) (base100 : Nat) (xs : List Hint) :
    mixedTotal500 v base100 xs ≤ xs.length * (4 * base100 + 100 * peak v) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [mixedTotal500, List.length_cons, Nat.succ_mul xs.length]
    exact Nat.add_le_add ih (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (peak_upper v i)))

/-- 임의의 양의 표본 수에서 교체분 전부를 최고 비용 힌트에 몰면 상한에 도달한다. -/
theorem mixed_attained (v : Hint → Nat) (base100 n : Nat) :
    ∃ xs : List Hint, xs.length = n + 1 ∧
      mixedTotal500 v base100 xs = xs.length * (4 * base100 + 100 * peak v) := by
  obtain ⟨i, hi⟩ := peak_attained v
  induction n with
  | zero =>
    refine ⟨[i], rfl, ?_⟩
    change 0 + (4 * base100 + 100 * v i) = 1 * (4 * base100 + 100 * peak v)
    rw [Nat.zero_add, Nat.one_mul, hi]
  | succ n ih =>
    obtain ⟨xs, len, costEq⟩ := ih
    refine ⟨i :: xs, congrArg Nat.succ len, ?_⟩
    rw [mixedTotal500, costEq, hi, List.length_cons, Nat.succ_mul xs.length]

/-- 모든 교체분에 적용되는 예산 조건의 필요충분성. 예산 단위는 평균의 500배다. -/
theorem worst_mean500 (v : Hint → Nat) (base100 budget : Nat) :
    (∀ xs : List Hint, xs ≠ [] → mixedTotal500 v base100 xs ≤ xs.length * budget) ↔
      4 * base100 + 100 * peak v ≤ budget := by
  constructor
  · intro all
    obtain ⟨xs, len, eq⟩ := mixed_attained v base100 0
    have ne : xs ≠ [] := by
      intro empty
      rw [empty] at len
      cases len
    have h := all xs ne
    rw [eq, len, Nat.one_mul, Nat.one_mul] at h
    exact h
  · intro bound xs _
    exact Nat.le_trans (mixed_upper v base100 xs) (Nat.mul_le_mul_left _ bound)

end Retry
