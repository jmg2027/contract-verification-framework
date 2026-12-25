import T1Dyadic

/-!
# 같은 확률 제어기 의미론에서 하한과 달성

표본을 받아도 무시하는 결정론적 홀짝 정책을 확률 제어기에 그대로 넣는다.
기실행 여부를 고정한 각 d에 대한 bill은 실제 누적 기댓값의 12배다.
-/
set_option autoImplicit false
namespace RandomMoore
open Values Size
variable {I R : Type} [Values R] [Size R]

abbrev FastCode := Bool × Bool

private def advance (s : FastCode) (d x : Bool) : FastCode := (d,Delay.fast.next s.2 x)
private def decode (s : FastCode) := Delay.fast.read s.2

def fastRaw (I : Type) : RawController I FastCode where
  init := (false,false)
  upd := fun _ => advance
  status := fun _ => Prod.fst
  out := fun _ => decode

private def H (s : FastCode) (z : Bool) :=
  if s.2 then (if z then 0 else 48) else 16

private def immediate (s : FastCode) (d z : Bool) :=
  6*(Delay.cost z (decode (advance s d false)) + Delay.cost z (decode (advance s d true)))

private theorem node (s : FastCode) (d z : Bool) :
    immediate s d z + immediate s d z +
      (H (advance s d false) false + H (advance s d true) true) ≤
    (28+H s z)+(28+H s z) ∧ H s z ≤ 48 := by
  obtain ⟨b,q⟩ := s
  cases b <;> cases d <;> cases q <;> cases z <;> decide

private theorem partialBill (L : Law I R) (d : Bool) (n : Nat) (s : FastCode) (z : Bool) :
    bill L (fastRaw I).upd (fastRaw I).out d n s z ≤ num (n*28+H s z) := by
  induction n generalizing s z with
  | zero => exact nonneg _
  | succ n ih =>
    rw [bill]
    change L.E (fun _ => num (immediate s d z)) +
      half (L.E (fun _ =>
        bill L (fastRaw I).upd (fastRaw I).out d n (advance s d false) false +
        bill L (fastRaw I).upd (fastRaw I).out d n (advance s d true) true)) ≤ _
    rw [L.fix,L.fix]
    apply twice
    rw [swap4,double]
    apply Values.trans (addLe (Values.refl _)
      (addLe (ih (advance s d false) false) (ih (advance s d true) true)))
    repeat rw [← nadd]
    apply nle
    rw [Nat.succ_mul, Nat.add_assoc (n*28) 28,
        Nat.add_add_add_comm (n*28) (H _ _),Nat.add_add_add_comm (n*28) (28+_),
        Nat.add_left_comm]
    exact Nat.add_le_add_left (node s d z).1 _

theorem fast_bill (L : Law I R) (d : Bool) (n : Nat) (s : FastCode) (z : Bool) :
    bill L (fastRaw I).upd (fastRaw I).out d n s z ≤ num (n*28+48) :=
  Values.trans (partialBill L d n s z) (nle (Nat.add_le_add_left (node s d z).2 _))

omit [Size R] in
private theorem mult {x y : R} (h : x ≤ y) (n : Nat) : copies x n ≤ copies y n := by
  induction n with
  | zero => exact Values.refl _
  | succ n ih => exact addLe ih h

private theorem regroup (n r : Nat) :
    r*(n*28 + 48) = n*(28*r) + r*48 := by
  have dist (x y t : Nat) : x*y*t = x*(y*t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]
  rw [Nat.mul_add,Nat.mul_comm r (n*28),dist]

/-- 분모가 12r인 예산 a/(12r)의 달성 가능성. r>0에서 최소치는 28/12다.
    하한과 상한에서 동일한 실제 bill을 쓴다. -/
theorem optimal_bill
    (faithful : ∀ {u v : Nat}, (num u : R) ≤ num v → u ≤ v)
    (L : Law I R) (seed : I) (l : List I) (all : ∀ i, i ∈ l) (pos : Positive L)
    (r a : Nat) :
    (∃ (S : Type) (_ : DecidableEq S) (m : RawController I S),
      ReachCorrect m ∧ Delay.Fits (S := S) 2 ∧
      ∃ U : Nat, ∀ d n, copies (bill L m.upd m.out d n m.init false) r ≤ num (n*a+U))
      ↔ 28*r ≤ a := by
  constructor
  · rintro ⟨S,inst,m,ok,fit,cap⟩
    exact stochastic_rate faithful L seed l all pos ok fit r a cap
  · intro le
    refine ⟨FastCode,inferInstance,fastRaw I,fun _ _ _ _ _ => rfl,?_,r*48,?_⟩
    · refine ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,?_⟩
      rintro ⟨b,q⟩
      cases b <;> cases q
      all_goals repeat first | exact .head _ | apply List.Mem.tail
    · intro d n
      apply Values.trans (mult (fast_bill L d n _ false) r)
      rw [natCopies,regroup]
      exact nle (Nat.add_le_add_right (Nat.mul_le_mul_left n le) _)

end RandomMoore
