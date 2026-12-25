import T1Horizon
set_option autoImplicit false

namespace RandomMoore
open Values Size
variable {I R : Type} [Values R] [Size R]
namespace Predictor
variable {p : Predictor I R}

omit [Size R] in
private theorem orderCopies (x y : R) (k : Nat) (posk : 0 < k) (small : k ≤ 4)
    (bound : copies x k ≤ copies y k) : x ≤ y := by
  have one (x : R) : copies x 1 = x := by
    change num 0 + x = x
    rw [comm,zero]
  match k with
  | 0 => exact (Nat.lt_irrefl _ posk).elim
  | 1 => rw [one,one] at bound; exact bound
  | 2 =>
    change copies x 1 + x ≤ copies y 1 + y at bound
    rw [one,one] at bound; exact twice bound
  | 3 =>
    change copies x 1 + x + x ≤ copies y 1 + y + y at bound
    rw [one,one] at bound; exact triple bound
  | 4 =>
    change copies x 1 + x + x + x ≤ copies y 1 + y + y + y at bound
    rw [one,one,assoc (x+x),assoc (y+y)] at bound
    exact twice (twice bound)
  | n+5 =>
    have a : 5 ≤ n+5 := Nat.le_add_left _ _
    exact (Nat.not_lt_of_ge (Nat.le_trans a small) (by decide : 4 < 5)).elim

private theorem reflectScale (hs : p.FullSupport) (t : I) (ht : 0 < delta (p.row t))
    {x y : R} (h : p.scale x ≤ p.scale y) : x ≤ y := by
  rcases Size.total x y with a|a
  · exact a
  have point (j : I) : copies y (delta (p.row j)) ≤ copies x (delta (p.row j)) := by
    generalize delta (p.row j) = m
    induction m with
    | zero => exact refl _
    | succ _ ih => exact addLe ih a
  have lim (r : Row) : delta r ≤ 4 := by
    obtain ⟨c,d⟩ := r
    cases c <;> cases d <;> decide
  exact orderCopies x y _ ht (lim _) (hs.1 _ _ point h t)

private theorem positive_case (hs : p.FullSupport) (t : I) (ht : 0 < delta (p.row t)) :
    ∃ K : Nat, ∀ n i, num (n*28) ≤ p.future n i + (num K : R) := by
  have scaleZero : p.scale (num 0) = num 0 := by
    have h : p.scale (num 0) = p.law.E (fun _ => num 0) := by
      apply p.law.eq; intro u
      rw [natCopies,Nat.mul_zero]
    rw [h,p.law.fix]
  have positive : ¬ p.scale (num 1) ≤ num 0 := by
    intro h
    rw [← scaleZero] at h
    exact pos (reflectScale hs t ht h)
  obtain ⟨K,hK⟩ := arch positive (num 72)
  have eq (k : Nat) : copies (p.scale (num 1)) k = p.scale (num k) := by
    induction k with
    | zero => exact scaleZero.symm
    | succ k ih =>
      rw [copies,ih,← p.scale_add,← nadd]
  rw [eq] at hK
  refine ⟨K,fun n i => reflectScale hs t ht ?_⟩
  rw [p.scale_add]
  have lower : p.scale (num (n*28)) ≤
      p.scale (num (n*28)) + (p.bias i + p.bias i) := by
    have lo := addLe (refl (p.scale (num (n*28)))) (nonneg (p.bias i + p.bias i))
    rw [zero] at lo
    exact lo
  exact Values.trans lower (Values.trans (p.amortized n i) (addLe (refl _) hK))

private theorem fixed_case (all : ∀ t, ¬0 < delta (p.row t)) (n : Nat) (i : Bool) :
    num (n*28) ≤ p.future n i := by
  have bound (j) : num 28 ≤ p.pay j := by
    have sub (u v : Row) (a : ¬0 < delta u) : 28 ≤ low u v j := by
      obtain ⟨c,d⟩ := u
      cases c <;> cases d <;> first | exact (a (by decide)).elim |
        (cases j <;> exact (by decide : 28 ≤ 36))
    have h : p.law.E (fun _ => p.law.E (fun _ => num 28)) ≤ p.bias j :=
      p.law.mono fun t => p.law.mono fun _ => nle (sub _ _ (all t))
    rw [p.law.fix,p.law.fix] at h
    exact Values.trans h (p.bias_low j)
  induction n generalizing i with
  | zero => rw [Nat.zero_mul]; exact refl _
  | succ n ih =>
    have lower := p.move_mono (f := fun _ => num (n*28)) (g := p.future n) ih i
    rw [p.move_const] at lower
    rw [Nat.succ_mul,nadd,comm,future]
    apply addLe (bound i)
    apply twice
    rw [double]
    exact lower

/-- 실제 제어기의 모든 초기 비트와 길이에 대해 12 E[누적 비용] ≥ 28 n − K.
K는 입력 길이와 무관하다. 0 전이율의 예외도 포함한다. -/
theorem nominal_floor (hs : p.FullSupport) :
    ∃ K : Nat, ∀ n i z, num (n*28) ≤ p.full n i z + num K := by
  have futureBound : ∃ K : Nat, ∀ n i, num (n*28) ≤ p.future n i + num K := by
    rcases hs.2 (fun t => delta (p.row t)) with hit|all
    · obtain ⟨t,h⟩ := hit
      exact positive_case hs t h
    · refine ⟨0,fun n i => ?_⟩
      rw [zero]
      exact fixed_case all n i
  obtain ⟨k,b⟩ := futureBound
  refine ⟨k+28,fun n i z => ?_⟩
  cases n with
  | zero => rw [Nat.zero_mul]; exact nonneg _
  | succ n =>
    rw [Nat.succ_mul,nadd,p.full_shift,nadd,← assoc]
    apply addLe _ (refl _)
    apply Values.trans (b n i)
    apply addLe _ (refl _)
    have h := addLe (nonneg (p.first i z)) (refl (p.future n i))
    rw [comm (num 0),zero] at h
    exact h

end Predictor
end RandomMoore
