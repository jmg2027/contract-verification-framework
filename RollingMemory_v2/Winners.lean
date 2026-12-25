import Requests
import Certificates

/-!
# 기억 갱신 규칙과 달성 가능한 두 비용

임의의 기실행 여부 열과 임의의 도달 이력에 공통인 상한이다.
fast와 hedge는 똑같이 갱신하고 디코더만 한 곳에서 다르다.
-/
set_option autoImplicit false
namespace Delay

variable {S : Type}

def Attain (b g w : Nat) :=
  ∃ (S : Type) (m : Machine S), Fits (S := S) b ∧ Correct m ∧ Budget m 1 g w

private theorem from_upper {m : Machine S} {g w B : Nat} {h j : S × Bool → Nat}
    (step : Upper (kernel m) g w h j) (bd : ∀ s, h s ≤ B ∧ j s ≤ B) : Budget m 1 g w := by
  refine ⟨B,fun hist ds => ?_⟩
  rw [Nat.mul_one,Nat.mul_one]
  exact upper_bound step bd (start m hist) ds

theorem single_budget : Budget single 1 9 9 := by
  apply from_upper (h := fun _ => 0) (j := fun _ => 0) (B := 0)
  · rintro ⟨s,t⟩ d
    cases s <;> cases d <;> cases t <;> decide
  · exact fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩

def proj (h : Joint → Nat) (s : (Bool × Bool) × Bool) := h (s.1.2,s.2)

private theorem fast_upper : Upper (kernel (tiny fast)) 7 15 (proj (quad 4 4 12 0))
    (fun _ => 0) := by
  rintro ⟨⟨a,i⟩,prev⟩ d
  cases a <;> cases d <;> cases i <;> cases prev <;> decide

private theorem hedge_upper : Upper (kernel (tiny hedge)) 8 12 (proj (quad 0 6 4 4))
    (proj (quad 0 3 0 0)) := by
  rintro ⟨⟨a,i⟩,prev⟩ d
  cases a <;> cases d <;> cases i <;> cases prev <;> decide

theorem fast_budget : Budget (tiny fast) 1 7 15 := by
  apply from_upper (B := 12) fast_upper
  rintro ⟨⟨a,i⟩,prev⟩
  cases a <;> cases i <;> cases prev <;> decide

theorem hedge_budget : Budget (tiny hedge) 1 8 12 := by
  apply from_upper (B := 6) hedge_upper
  rintro ⟨⟨a,i⟩,prev⟩
  cases a <;> cases i <;> cases prev <;> decide

private theorem double_sum (a b t : Nat) :
    (a+a)*t + (b*t+b*t) = (b+a)*(t*2) := by
  rw [Nat.mul_comm (a+a),Nat.mul_comm b t,Nat.mul_comm (b+a),Nat.mul_comm t 2,
    Nat.two_mul,Nat.mul_add (t+t),Nat.mul_comm (t+t) b,Nat.mul_add b,Nat.mul_comm b,
    Nat.mul_comm (t+t) a,Nat.mul_add a,Nat.mul_comm a,Nat.mul_add t,Nat.add_comm]

-- 첫 요청에서조차 기본 직전 신호는 false로 초기화되어 정확히 맞는다.
theorem shift_budget : Budget shift 1 3 3 := by
  have eq (h : List (Bool × Bool)) (ds : List Bool) :
      mass (kernel shift) (start shift h) ds = (ds.length*3) * 2^ds.length ∧
      peak (kernel shift) (start shift h) ds = ds.length*3 := by
    induction ds generalizing h with
    | nil => exact ⟨rfl,rfl⟩
    | cons d ds ih =>
      have fee (x) : (kernel shift).fee (start shift h) d x = 3 :=
        congrArg (fun v => 3*v) (shift_exact h d x)
      have child (x) :
          mass (kernel shift) ((kernel shift).next (start shift h) d x) ds =
            ds.length*3 * 2^ds.length ∧
          peak (kernel shift) ((kernel shift).next (start shift h) d x) ds =
            ds.length*3 := ih ((d,x)::h)
      constructor
      · rw [mass,fee,fee,(child false).1,(child true).1,List.length_cons,
          Nat.succ_mul ds.length 3,Nat.pow_succ]
        exact double_sum 3 (ds.length*3) (2^ds.length)
      · rw [peak,fee,fee,(child false).2,(child true).2,List.length_cons,Nat.succ_mul,
           Nat.max_def,if_pos (Nat.le_refl _),Nat.add_comm]
  refine ⟨0,fun h ds => ?_⟩
  rw [Nat.mul_one,Nat.mul_one,(eq h ds).1,(eq h ds).2]
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

/-- 한 비트에서 범용 경로. 두 비트에서 세 후보 모두. 세 비트 이상에서 지연 없는 최저 비용. -/
theorem winners (n : Nat) :
    Attain 1 9 9 ∧ Attain 2 7 15 ∧ Attain 2 8 12 ∧ Attain 2 9 9 ∧ Attain (n+3) 3 3 := by
  have flat2 : Fits (S := Bool) 2 := by
    obtain ⟨xs,len,all⟩ := one_fits
    exact ⟨xs,Nat.le_trans len (by decide),all⟩
  exact ⟨⟨_,single,one_fits,fun _ _ _ => rfl,single_budget⟩,
    ⟨_,tiny fast,two_fits,fun _ _ _ => rfl,fast_budget⟩,
    ⟨_,tiny hedge,two_fits,fun _ _ _ => rfl,hedge_budget⟩,
    ⟨_,single,flat2,fun _ _ _ => rfl,single_budget⟩,
    ⟨_,shift,three_fit n,fun _ _ _ => rfl,shift_budget⟩⟩

end Delay
