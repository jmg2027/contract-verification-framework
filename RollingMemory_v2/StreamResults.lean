import JointFrontier
import MemoryRule

/-!
# 순차 처리의 진행성과 정책 결정
-/
set_option autoImplicit false
namespace Delay
variable {S : Type} {m : Machine S}

abbrev Stream := Nat → Bool × Bool

def history (u : Stream) : Nat → List (Bool × Bool)
  | 0 => []
  | n+1 => u n :: history u n

/-- 서비스 시간만 센다. 다음 요청은 앞선 요청이 끝난 뒤 바로 시작한다. -/
def elapsed (m : Machine S) (u : Stream) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed m u n +
      cost (last (history u n)) (m.read (run m (history u (n+1))))

/-- 무한 입력에서도 모든 요청 번호 n에 대해 완료 시점과 완료 효과를 보장한다. -/
theorem ongoing (ok : Correct m) (u : Stream) (n : Nat) :
    total (u n).1 (m.status (run m (history u (n+1)))) = 1 ∧
    elapsed m u n < elapsed m u (n+1) ∧ elapsed m u (n+1) ≤ (n+1)*5 := by
  have local_bound (k : Nat) :
      total (u k).1 (m.status (run m (history u (k+1)))) = 1 ∧
      1 ≤ cost (last (history u k)) (m.read (run m (history u (k+1)))) ∧
      cost (last (history u k)) (m.read (run m (history u (k+1)))) ≤ 5 := by
    rw [history]
    have a := safety_progress ok (history u k) (u k).1 (u k).2
    cases e : u k with
    | mk d x => rw [e] at a; exact a
  have upper (k : Nat) : elapsed m u k ≤ k*5 := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [elapsed,Nat.succ_mul k]
      exact Nat.add_le_add ih (local_bound k).2.2
  refine ⟨(local_bound n).1,?_,upper (n+1)⟩
  rw [elapsed]
  exact Nat.add_le_add_left (local_bound n).2.1 _

/-- 원시 신호를 덮어쓰는 모든 고정 경로 디코더의 명목 및 최악 하한. -/
theorem raw_limit (u v : Route) {r a b : Nat} (hi : Budget (raw u v) r a b) :
    9*r ≤ a ∧ 9*r ≤ b := necessary (raw_floor u v) hi

/-- 2비트에서 최악 장기 평균을 4 이하로 제한하면 명목 비용은 적어도 8/3이다. -/
theorem capped_optimum {r a b : Nat} (pos : 0 < r)
    (ok : Correct m) (fit : Fits (S := S) 2) (hi : Budget m r a b) (cap : b ≤ 12*r) :
    8*r ≤ a := by
  obtain ⟨g,w,pair,_,left,right⟩ := two_pareto ok fit hi
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have le := Nat.le_trans right cap
    rw [Nat.mul_comm 15,Nat.mul_comm 12] at le
    exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left le pos) (by decide : 12 < 15)).elim
  · exact left
  · exact Nat.le_trans (Nat.mul_le_mul_right r (by decide : 8 ≤ 9)) left

/-- 20%의 구간 교체에 대한 최적 상한의 분자는 각각 45, 43, 15다. 공통 분모는 15다. -/
theorem twenty (n : Nat) :
    Mixed single 4 1 1 45 ∧ Mixed (tiny fast) 4 1 1 43 ∧ Mixed shift 4 1 1 15 ∧
    Fits (S := Bool × Bool × Bool) (n+3) ∧
    ∀ (T : Type) (p : Machine T) (r a : Nat), Correct p → Mixed p 4 1 r a →
      (Fits (S := T) 1 → 45*r ≤ a) ∧ (Fits (S := T) 2 → 43*r ≤ a) ∧ 15*r ≤ a := by
  refine ⟨mixture_upper 4 1 single_budget, mixture_upper 4 1 fast_budget,
    mixture_upper 4 1 shift_budget, three_fit n, ?_⟩
  intro T p r a ok h
  obtain ⟨one,many⟩ := edges_mixture 4 1 ok h
  exact ⟨one,fun fit => (optimal_mixture 4 1 ok fit h).1 (by decide),many⟩

end Delay
