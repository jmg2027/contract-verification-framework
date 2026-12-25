import LowerRates
import BlendMath
import RateMath

/-!
# 모든 비트 예산과 유리 가중치에 대한 최적성

초기 코드에서 실제로 도달 가능한 임의 이력 뒤의 구간에 적용한다.
혼합은 구간 전체가 명목 입력열이거나 임의의 입력열인 경우다.
같은 단계마다 독립적으로 다시 섞는 실험과는 구분한다.
-/
set_option autoImplicit false
namespace Delay
variable {S : Type} {m : Machine S} {r a b g w : Nat}

theorem actual_floor (ok : Correct m) (h : Floor (normalize m) g w) : Floor m g w := by
  obtain ⟨k,past,d,f⟩ := h
  refine ⟨k,past,d,fun n => ?_⟩
  have hf := f n
  obtain ⟨u,v⟩ := normalized_cost ok past (fixed d n)
  rw [u,v] at hf
  exact hf

/-- 같은 상수가 길어지는 구간마다 선형 차이를 숨길 수는 없다. -/
theorem necessary (lo : Floor m g w) (hi : Budget m r a b) :
    g*r ≤ a ∧ w*r ≤ b := by
  obtain ⟨L,h,d,f⟩ := lo
  obtain ⟨U,u⟩ := hi
  let n := L*r + U + 1
  obtain ⟨avg,worst⟩ := f n
  have top := u h (fixed d n)
  rw [fixed_length] at top
  constructor
  · exact rate_bound (Nat.lt_succ_self _) (Nat.pow_pos (by decide : 0 < 2)) avg top.1
  · have le : n*w*1 ≤ peak (kernel m) (start m h) (fixed d n) + L*1 := by
      rw [Nat.mul_one,Nat.mul_one]
      exact worst
    have above : peak (kernel m) (start m h) (fixed d n)*r ≤ (n*b + U)*1 := by
      rw [Nat.mul_one]
      exact top.2
    exact rate_bound (Nat.lt_succ_self _) (by decide : 0 < 1) le above

/-- 성능과 강건성의 두 상한을 따로 정해도 세 후보 중 하나가 동시에 만족해야 한다. -/
theorem two_pareto (ok : Correct m) (fit : Fits (S := S) 2) (hi : Budget m r a b) :
    ∃ g w, Frontier g w ∧ Attain 2 g w ∧ g*r ≤ a ∧ w*r ≤ b := by
  obtain ⟨g,w,pair,h⟩ := binary_floor (normalize_valid ok) fit
  obtain ⟨_,f,e,z,_⟩ := winners 0
  refine ⟨g,w,pair,?_,necessary (actual_floor ok h) hi⟩
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact f
  · exact e
  · exact z

theorem one_optimal (ok : Correct m) (fit : Fits (S := S) 1) (hi : Budget m r a b) :
    9*r ≤ a ∧ 9*r ≤ b :=
  necessary (actual_floor ok (single_floor (normalize_valid ok) fit)) hi

theorem saturated (hi : Budget m r a b) : 3*r ≤ a ∧ 3*r ≤ b :=
  necessary (absolute_floor m) hi

/-- a/(3r(x+y))가 혼합 비용의 요청당 상한이다. r > 0, x+y > 0에서 해석한다. -/
def Mixed (m : Machine S) (x y r a : Nat) : Prop :=
  ∃ C : Nat, ∀ h ds, (mass (kernel m) (start m h) ds * x +
    (peak (kernel m) (start m h) ds * 2^ds.length) * y) * r ≤
    (ds.length*a+C)*2^ds.length

theorem mixture_lower (x y : Nat) (lo : Floor m g w) (cap : Mixed m x y r a) :
    (g*x + w*y)*r ≤ a := by
  obtain ⟨L,h,d,f⟩ := lo
  obtain ⟨U,u⟩ := cap
  let n := L*(x+y)*r + U + 1
  have top := u h (fixed d n)
  rw [fixed_length] at top
  have bottom := blend_lo (f n).1 (f n).2 x y
  exact rate_bound (Nat.lt_succ_self _) (Nat.pow_pos (by decide : 0 < 2)) bottom top

theorem mixture_upper (x y : Nat) (cap : Budget m 1 g w) :
    Mixed m x y 1 (g*x + w*y) := by
  obtain ⟨U,u⟩ := cap
  refine ⟨U*(x+y),fun h ds => ?_⟩
  have hi := u h ds
  rw [Nat.mul_one,Nat.mul_one] at hi
  rw [Nat.mul_one]
  exact blend_hi hi.1 hi.2 x y

/-- 가중합만 제한한 더 약한 계약에서도 교체율 1/4이 전환점이다. -/
theorem optimal_mixture (x y : Nat) (ok : Correct m) (fit : Fits (S := S) 2)
    (cap : Mixed m x y r a) :
    (3*y ≤ x → (7*x+15*y)*r ≤ a) ∧ (x ≤ 3*y → (9*x+9*y)*r ≤ a) := by
  obtain ⟨g,w,pair,h⟩ := binary_floor (normalize_valid ok) fit
  have bottom := mixture_lower x y (actual_floor ok h) cap
  obtain ⟨left,right⟩ := tradeoff pair x y
  exact ⟨fun lt => Nat.le_trans (Nat.mul_le_mul_right r (left lt)) bottom,
    fun gt => Nat.le_trans (Nat.mul_le_mul_right r (right gt)) bottom⟩

theorem edges_mixture (x y : Nat) (ok : Correct m) (cap : Mixed m x y r a) :
    (Fits (S := S) 1 → (9*x+9*y)*r ≤ a) ∧ (3*x+3*y)*r ≤ a :=
  ⟨fun fit => mixture_lower x y (actual_floor ok (single_floor (normalize_valid ok) fit)) cap,
    mixture_lower x y (absolute_floor m) cap⟩

end Delay
