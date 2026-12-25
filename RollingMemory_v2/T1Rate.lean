import T1Controller
import RateMath
set_option autoImplicit false

namespace RandomMoore
open Values
variable {I S R : Type} [Values R] [Size R]

omit [Size R] in
private theorem multiple (a b : R) (h : a ≤ b) (r : Nat) :
    copies a r ≤ copies b r := by
  induction r with
  | zero => exact refl _
  | succ r ih => exact addLe ih h

omit [Size R] in
private theorem copiesSum (a b : R) (r : Nat) :
    copies (a+b) r = copies a r + copies b r := by
  induction r with
  | zero => exact (zero _).symm
  | succ r ih => rw [copies,copies,copies,ih,swap4]

/-- 분모 12r인 임의 유리 상한 a/(12r)에 대한 필요조건 28r ≤ a.
관측한 최초 코드부터 같은 d를 고정하는 것만으로 충분하다. -/
theorem stochastic_rate [DecidableEq S]
    (faithful : ∀ {u v : Nat}, (num u : R) ≤ num v → u ≤ v)
    (L : Law I R) (seed : I) (l : List I) (all : ∀ i, i ∈ l) (pos : Positive L)
    {m : RawController I S} (ok : ReachCorrect m) (fit : Delay.Fits (S := S) 2)
    (r a : Nat) (cap : ∃ U : Nat, ∀ d n,
      copies (bill L m.upd m.out d n m.init false) r ≤ num (n*a + U)) :
    28*r ≤ a := by
  obtain ⟨d,K,h⟩ := stochastic_floor L seed l all pos ok fit
  obtain ⟨U,top⟩ := cap
  let n := U + K*r + 1
  have lo := multiple _ _ (h n false) r
  rw [natCopies,copiesSum,natCopies] at lo
  have le := Values.trans lo (addLe (top d n) (refl _))
  rw [← nadd] at le
  have v := faithful le
  rw [Nat.add_assoc, Nat.mul_comm r K,Nat.mul_comm r (n*28)] at v
  by_cases done : 28*r ≤ a
  · exact done
  have assoc (x y z : Nat) : x*y*z = x*(y*z) := by
    induction z with
    | zero => rfl
    | succ z ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]
  rw [assoc n 28 r] at v
  have impossible := Nat.le_trans (Nat.mul_le_mul_left n (Nat.lt_of_not_ge done)) v
  rw [Nat.mul_succ] at impossible
  have cancel (a b c : Nat) (u : a+b ≤ a+c) : b ≤ c := by
    induction a with
    | zero => rw [Nat.zero_add,Nat.zero_add] at u; exact u
    | succ a ih =>
      rw [Nat.succ_add,Nat.succ_add] at u
      exact ih (Nat.le_of_succ_le_succ u)
  exact (Nat.not_lt_of_ge (cancel _ _ _ impossible) (Nat.lt_succ_self _)).elim

end RandomMoore
