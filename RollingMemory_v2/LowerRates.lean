import Winners

/-!
# 임의 구현의 하한

고정된 기실행 여부 d를 계속 보내는 환경도 허용된다. 같은 접두사와 같은 d열에서
명목 하한과 최악 하한을 동시에 얻는다. 따라서 가중합을 별도로 최적화해도
두 하한을 적용할 수 있다. 비용은 모두 실제 값의 3배다.
-/
set_option autoImplicit false
namespace Delay

variable {S : Type} {m : Machine S}

def fixed (d : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => d :: fixed d n

theorem fixed_length (d : Bool) (n : Nat) : (fixed d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- 두 비용의 공통 증거. 동일한 시작 상태, 동일한 기실행 여부를 모든 길이에 사용한다. -/
def Floor (m : Machine S) (g w : Nat) : Prop :=
  ∃ (L : Nat) (h : List (Bool × Bool)) (d : Bool), ∀ n,
    (n*g)*2^n ≤ mass (kernel m) (start m h) (fixed d n) + L*2^n ∧
    n*w ≤ peak (kernel m) (start m h) (fixed d n) + L

private theorem lift_cost {d : Bool} {p : Tiny} {f : Bool → S}
    (step : ∀ i x, m.step (f i) d x = f (p.next i x)) (read : ∀ i, m.read (f i) = p.read i)
    (i prev : Bool) (n : Nat) :
    mass (kernel m) (f i,prev) (fixed d n) = mass (tinyK p) (i,prev) (fixed d n) ∧
    peak (kernel m) (f i,prev) (fixed d n) = peak (tinyK p) (i,prev) (fixed d n) := by
  induction n generalizing i prev with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have fee (x) : (kernel m).fee (f i,prev) d x = (tinyK p).fee (i,prev) d x := by
      change 3*cost prev (m.read (m.step (f i) d x)) = 3*cost prev (p.read (p.next i x))
      rw [step,read]
    have child (x) :
        mass (kernel m) ((kernel m).next (f i,prev) d x) (fixed d n) =
          mass (tinyK p) ((tinyK p).next (i,prev) d x) (fixed d n) ∧
        peak (kernel m) ((kernel m).next (f i,prev) d x) (fixed d n) =
          peak (tinyK p) ((tinyK p).next (i,prev) d x) (fixed d n) := by
      have eq : (kernel m).next (f i,prev) d x = (f (p.next i x),x) :=
        congrArg (fun z => (z,x)) (step i x)
      rw [eq]
      exact ih (p.next i x) x
    constructor
    · rw [fixed,mass,mass,fee,fee,(child false).1,(child true).1]
    · rw [fixed,peak,peak,fee,fee,(child false).2,(child true).2]

theorem simulated_floor {d : Bool} {p : Tiny} (v : Valid m) (sim : Sim m d p) :
    Floor m (cert p).g (cert p).w := by
  obtain ⟨f,_,step,read,all⟩ := sim
  obtain ⟨i,init⟩ := all _ (v m.init d false)
  obtain ⟨_,_,lower,bounds⟩ := certified p
  refine ⟨18,[(d,false)],d,fun n => ?_⟩
  have h := lower_bound lower bounds (i,false) (fixed d n)
  have a := lift_cost step read i false n
  have e : start m [(d,false)] = (f i,false) := congrArg (fun z => (z,false)) init.symm
  rw [fixed_length] at h
  rw [e,a.1,a.2]
  exact h

theorem absolute_floor (m : Machine S) : Floor m 3 3 := by
  have step : Lower (kernel m) 3 3 (fun _ => 0) (fun _ => 0) := by
    intro s d
    have c (x) : 3 ≤ (kernel m).fee s d x :=
      Nat.mul_le_mul_left 3 (cost_range s.2 (m.read (m.step s.1 d x))).1
    have pair := Nat.add_le_add (c false) (c true)
    exact ⟨pair,false,c false⟩
  refine ⟨0,[],false,fun n => ?_⟩
  have h := lower_bound (B:=0) step (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (start m []) (fixed false n)
  rw [fixed_length] at h
  exact h

/-- 드물게 선택하는 쪽으로 기실행 코드 수를 줄여도 이 하한을 피할 수 없다. -/
theorem binary_floor (v : Valid m) (fit : Fits (S := S) 2) :
    ∃ g w, Frontier g w ∧ Floor m g w := by
  obtain ⟨_,p,sim⟩ := slice_two v fit
  exact ⟨_,_,(certified p).1,simulated_floor v sim⟩

theorem single_floor (v : Valid m) (fit : Fits (S := S) 1) : Floor m 9 9 := by
  obtain ⟨_,p,sim,c⟩ := slice_one v fit
  obtain ⟨a,b⟩ := (certified p).2.1 c
  have floor := simulated_floor v sim
  rw [a,b] at floor
  exact floor

end Delay
