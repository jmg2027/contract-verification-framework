import LowerRates

/-!
# 원시 비트 한 개와 갱신되는 비트 한 개의 차이
-/
set_option autoImplicit false
namespace Delay

/-- 최근의 연속된 1의 개수에 대해 홀수이면 참이다. -/
def oddRun : List (Bool × Bool) → Bool
  | [] => false
  | (_,false) :: _ => false
  | (_,true) :: h => !(oddRun h)

theorem keep_parity (h : List (Bool × Bool)) :
    (run (tiny fast) h).2 = oddRun h ∧ (run (tiny hedge) h).2 = oddRun h := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons a h ih =>
    obtain ⟨d,x⟩ := a
    change ((!(run (tiny fast) h).2 && x) = oddRun ((d,x)::h)) ∧
      ((!(run (tiny hedge) h).2 && x) = oddRun ((d,x)::h))
    rw [ih.1,ih.2]
    cases x <;> rw [oddRun] <;> cases oddRun h <;> exact ⟨rfl,rfl⟩

/-- 직전 신호와 같은 경로를 고르도록 설계했지만 단순히 최신 입력만 덮어쓰는 경우. -/
def raw (u v : Route) : Machine (Bool × Bool) :=
  tiny ⟨fun _ x => x,fun i => if i then v else u⟩

private def bias (u v : Route) (s : (Bool × Bool) × Bool) :=
  (3*cost s.2 u + 3*cost s.2 v)/2

private theorem raw_step (u v : Route) :
    Lower (kernel (raw u v)) 9 9 (bias u v) (bias u v) := by
  rintro ⟨⟨a,i⟩,prev⟩ d
  change (2 * (9 + (3*cost prev u + 3*cost prev v)/2) ≤
          (3*cost prev u + 3*cost prev v) +
          ((3*cost false u + 3*cost false v)/2 + (3*cost true u + 3*cost true v)/2)) ∧
    (∃ x : Bool, 9 + (3*cost prev u + 3*cost prev v)/2 ≤
       3*cost prev (if x then v else u) + (3*cost x u + 3*cost x v)/2)
  cases u <;> cases v <;> cases prev <;> decide

/-- 최신 입력만 남기는 규칙은 두 출력 경로를 어떻게 정해도 명목 평균 3을 깰 수 없다. -/
theorem raw_floor (u v : Route) : Floor (raw u v) 9 9 := by
  have bounded (s) : bias u v s ≤ 15 ∧ bias u v s ≤ 15 := by
    change (3*cost s.2 u + 3*cost s.2 v)/2 ≤ 15 ∧ (3*cost s.2 u + 3*cost s.2 v)/2 ≤ 15
    cases s.2 <;> cases u <;> cases v <;> decide
  refine ⟨15,[],false,fun n => ?_⟩
  have l := lower_bound (raw_step u v) bounded (start (raw u v) []) (fixed false n)
  rw [fixed_length] at l
  exact l

/-- 0만 이어지면 fast의 비용은 처음부터 끝까지 매번 5다. -/
theorem zeros_worst (n : Nat) :
    pathCost (kernel (tiny fast)) (start (tiny fast) []) (fixed false n) (fixed false n) =
      15*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 15 + pathCost (kernel (tiny fast)) (start (tiny fast) [])
      (fixed false n) (fixed false n) = 15*(n+1)
    rw [ih,Nat.mul_succ,Nat.add_comm]

/-- 1이 두 번씩 이어지면 hedge는 5와 3을 번갈아 부담한다. 첫 요청 이전의 신호도 1로 둔다. -/
theorem ones_worst (n : Nat) :
    pathCost (kernel (tiny hedge)) (start (tiny hedge) [(false,true),(false,true)])
      (fixed false (2*n)) (fixed true (2*n)) = 24*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ 2]
    change 15 + (9 + pathCost (kernel (tiny hedge))
      (start (tiny hedge) [(false,true),(false,true)]) (fixed false (2*n))
      (fixed true (2*n))) = 24*(n+1)
    rw [ih,← Nat.add_assoc,Nat.mul_succ 24,Nat.add_comm]

end Delay
