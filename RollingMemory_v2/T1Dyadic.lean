import T1DScalar
import T1Rate

/-!
# 실제 확률분포와 제어기에 적용한 하한

공정한 사적 비트 하나로 갱신기와 출력기를 동시에 선택한다. 각 표본의
질량이 양수임을 증명하고 두 비트 제어기 하한을 이 모형에 적용한다.
-/
set_option autoImplicit false
namespace RandomMoore.Dyadic
open Values Size

private def mean (f : Bool → Dyadic) := half (f false + f true)

private theorem halfLin (a b : Dyadic) :
    half a + half b = half (a+b) := by
  apply cancel
  rw [swap4, double,double,double]

def fair : Law Bool Dyadic where
  E := mean
  fix := by
    intro x
    exact cancel (double _)
  lin := by
    intro f g
    unfold mean
    rw [swap4, halfLin]
  mono := by
    intro f g le
    unfold mean
    apply twice
    rw [double,double]
    exact addLe (le false) (le true)
  eq := by
    intro f g eq
    unfold mean
    rw [eq false,eq true]
  swap := by
    intro f
    unfold mean
    rw [halfLin,halfLin,swap4]

theorem fair_positive : Positive fair := by
  intro f g below above i
  change mean g ≤ mean f at above
  have h := addLe above above
  unfold mean at h
  rw [double,double] at h
  cases i with
  | false =>
    exact cancel_right (Values.trans (addLe (Values.refl _) (below true)) h)
  | true =>
    rw [comm (g false),comm (f false)] at h
    exact cancel_right (Values.trans (addLe (Values.refl _) (below false)) h)

theorem half_mass :
    let test := fair.E (fun x => if x then num 1 else num 0)
    test + test = num 1 ∧ ¬test ≤ num 0 := by
  have h : mean (fun x => if x then num 1 else num 0) +
      mean (fun x => if x then num 1 else num 0) = num 1 := by
    change half (num 0 + num 1 : Dyadic) + half (num 0 + num 1) = num 1
    rw [double,comm,zero]
  refine ⟨h,?_⟩
  intro le
  have p := addLe le le
  change mean (fun x => if x then num 1 else num 0) +
    mean (fun x => if x then num 1 else num 0) ≤ num 0 + num 0 at p
  rw [h,zero] at p
  exact pos p

abbrev Reg := Bool × Bool

def demo : RawController Bool Reg where
  init := (false,false)
  upd := fun t s d x => (d, if t then (!s.2 && x) else x)
  status := fun _ s => s.1
  out := fun t s => if s.2 then .zero else if t then .one else .general

private theorem allInputs (x : Bool) : x ∈ [false,true] := by
  cases x
  · exact .head _
  · exact .tail _ (.head _)

private theorem budget : Delay.Fits (S := Reg) 2 := by
  refine ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,?_⟩
  rintro ⟨a,b⟩
  cases a <;> cases b
  all_goals repeat first | exact .head _ | apply List.Mem.tail

/-- 두 표본 모두에서 기실행 여부는 보존된다. 실제 갱신과 출력은 표본에 따라 다르다. -/
theorem demo_random : ReachCorrect demo ∧
    demo.upd false (false,true) false true ≠ demo.upd true (false,true) false true ∧
    demo.out false (false,false) ≠ demo.out true (false,false) := by
  refine ⟨fun _ _ _ _ _ => rfl,?_,?_⟩
  · intro h; exact Bool.noConfusion (congrArg Prod.snd h)
  · intro h; cases h

def cumulative (d : Bool) (n : Nat) (z : Bool) :=
  bill fair demo.upd demo.out d n demo.init z

theorem demo_floor : ∃ (d : Bool) (K : Nat), ∀ n z,
    num (n*28) ≤ cumulative d n z + num K :=
  stochastic_floor fair false _ allInputs fair_positive demo_random.1 budget

theorem demo_rate (r a : Nat) (cap : ∃ U : Nat, ∀ d n,
    copies (cumulative d n false) r ≤ num (n*a + U)) : 28*r ≤ a :=
  stochastic_rate reflect fair false _ allInputs fair_positive demo_random.1 budget r a cap


/-- 상한 가정의 실제 증인. 한 요청의 비용이 5 이하이므로 r=1, a=60, U=0이 가능하다. -/
theorem demo_cap : ∃ U : Nat, ∀ d n,
    copies (cumulative d n false) 1 ≤ num (n*60 + U) := by
  have point (z : Bool) (r : Delay.Route) : Delay.cost z r ≤ 5 := by
    cases z <;> cases r <;> decide
  have le (d : Bool) (n : Nat) (s : Reg) (z : Bool) :
      bill fair demo.upd demo.out d n s z ≤ num (n*60) := by
    induction n generalizing s z with
    | zero => rw [bill,Nat.zero_mul]; exact Values.refl _
    | succ n ih =>
      rw [bill,Nat.succ_mul,nadd,comm (num (n*60))]
      apply addLe
      · conv => rhs; rw [← fair.fix (num 60)]
        apply fair.mono
        intro i
        exact nle (Nat.mul_le_mul_left 6 (Nat.add_le_add (point _ _) (point _ _)))
      · apply twice
        rw [double,← fair.fix (num (n*60) + num (n*60))]
        apply fair.mono
        intro i
        exact addLe (ih _ false) (ih _ true)
  refine ⟨0,?_⟩
  intro d n
  rw [copies,copies,comm (num 0),zero]
  exact le d n _ _

end RandomMoore.Dyadic
