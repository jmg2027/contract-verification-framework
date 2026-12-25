import Std

/-!
# 안전한 진행을 위한 첫 번째 계약

단독 검사: lean SafeProgress.lean
S는 제어기가 관찰하는 상태이고 A는 제어기가 선택하는 행동이다.
환경은 선택된 행동에 허용된 후속 상태 중 하나를 정한다.
한 번의 요청에 대한 첫 목표 도달까지 다룬다. 도달 이후에는 별도 계약이 필요하다.
-/

set_option autoImplicit false

namespace SafeProgress

structure Game (S A : Type) where
  safe : S → Prop
  goal : S → Bool  -- 완료 여부는 제어기가 판정할 수 있어야 한다.
  step : S → A → S → Prop

namespace Game
variable {S A : Type} (g : Game S A)

/-- 후속 상태가 실제로 존재하며 환경이 무엇을 고르든 X에 속한다. -/
def Forces (s : S) (a : A) (X : S → Prop) : Prop :=
  (∃ t, g.step s a t) ∧ (∀ t, g.step s a t → X t)

/-- 남은 n번의 전이 안에 안전하게 목표 도달을 강제할 수 있는 상태. -/
def Win : Nat → S → Prop
  | 0, s => g.safe s ∧ g.goal s
  | n + 1, s => g.safe s ∧ (g.goal s ∨ ∃ a, g.Forces s a (Win n))

theorem dead_action {s : S} {a : A} {X : S → Prop}
    (blocked : ∀ t, ¬ g.step s a t) : ¬ g.Forces s a X := by
  rintro ⟨⟨t, ht⟩, _⟩
  exact blocked t ht

/-- 진행 가능한 상태에서는 적어도 하나의 허용 행동이 있다. -/
theorem move_exists {s : S} {n : Nat} (w : g.Win (n+1) s) (pending : ¬ g.goal s) :
    ∃ a, g.Forces s a (g.Win n) := by
  exact w.2.resolve_left pending

/-- 자연수 랭크가 목표 전 모든 환경 결과에서 감소하면 그 랭크가 단계 상한이다. -/
theorem rank_bound (r : S → Nat)
    (decrease : ∀ s, g.safe s → ¬ g.goal s →
      ∃ a, g.Forces s a (fun t => g.safe t ∧ r t < r s))
    (n : Nat) (s : S) (hs : g.safe s) (bound : r s ≤ n) : g.Win n s := by
  induction n generalizing s with
  | zero =>
    refine ⟨hs, ?_⟩
    by_cases h : g.goal s
    · exact h
    obtain ⟨a, ⟨t, step⟩, all⟩ := decrease s hs h
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (all t step).2 bound)).elim
  | succ n ih =>
    refine ⟨hs, ?_⟩
    by_cases done : g.goal s
    · exact Or.inl done
    obtain ⟨a, existsNext, all⟩ := decrease s hs done
    refine Or.inr ⟨a, existsNext, fun t step => ?_⟩
    obtain ⟨ht, lt⟩ := all t step
    exact ih t ht (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound))

/-- 행동을 바꿔도 공통의 잔여 예산을 지킨다. 목표에 이른 뒤의 꼬리는 무관하다. -/
def Follows : Nat → (Nat → S) → Prop
  | 0, _ => True
  | n+1, x => ¬ g.goal (x 0) →
      (∃ a, g.Forces (x 0) a (g.Win n) ∧ g.step (x 0) a (x 1)) ∧
      Follows n (fun i => x (i+1))

/-- 실행 자체가 존재해야 아래의 모든 실행에 대한 결론이 공허하지 않다. -/
theorem run_exists (n : Nat) (s : S) (w : g.Win n s) :
    ∃ x : Nat → S, x 0 = s ∧ g.Follows n x := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => s, rfl, trivial⟩
  | succ n ih =>
    by_cases done : g.goal s
    · exact ⟨fun _ => s, rfl, fun pending => (pending done).elim⟩
    obtain ⟨a, h⟩ := g.move_exists w done
    obtain ⟨t, st⟩ := h.1
    obtain ⟨y, rfl, tail⟩ := ih t (h.2 t st)
    exact ⟨fun i => Nat.casesOn i s y, rfl, fun _ => ⟨⟨a, h, st⟩, tail⟩⟩

/-- 모든 허용 실행은 n단계 안에 목표를 방문하고 그 시점까지 안전하다. -/
theorem safe_progress (n : Nat) (x : Nat → S)
    (w : g.Win n (x 0)) (run : g.Follows n x) :
    ∃ k ≤ n, g.goal (x k) ∧ ∀ i ≤ k, g.safe (x i) := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, Nat.le_refl _, w.2, fun i hi => Nat.eq_zero_of_le_zero hi ▸ w.1⟩
  | succ n ih =>
    by_cases done : g.goal (x 0)
    · exact ⟨0, Nat.zero_le _, done, fun i hi => Nat.eq_zero_of_le_zero hi ▸ w.1⟩
    obtain ⟨⟨a, h, st⟩, tail⟩ := run done
    obtain ⟨k, hk, goal, safe⟩ := ih (fun i => x (i+1)) (h.2 _ st) tail
    refine ⟨k+1, Nat.succ_le_succ hk, goal, ?_⟩
    intro i hi
    cases i with
    | zero => exact w.1
    | succ j => exact safe j (Nat.le_of_succ_le_succ hi)

/-- 지연의 상한이 없는 경우. 미완료 시점마다 언젠가 더 낮은 자연수 랭크에
도달한다면 결국 목표에 이른다. 중간에 같은 랭크를 유지하거나 우회해도 된다.
이 정리는 시간 상한을 주지 않는다. 각 실제 실행에서 drop을 보이는 일은 별도다. -/
theorem eventual_progress (x : Nat → S) (r : S → Nat)
    (drop : ∀ i, ¬ g.goal (x i) → ∃ j, i < j ∧ r (x j) < r (x i)) :
    ∃ k, g.goal (x k) := by
  suffices h : ∀ n i, r (x i) ≤ n → ∃ k, g.goal (x k) from h _ 0 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i b
    by_cases done : g.goal (x i)
    · exact ⟨i, done⟩
    obtain ⟨j, _, lt⟩ := drop i done
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt b)).elim
  | succ n ih =>
    intro i b
    by_cases done : g.goal (x i)
    · exact ⟨i, done⟩
    obtain ⟨j, _, lt⟩ := drop i done
    exact ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt b))

end Game

/-!
## 한 프로세스에 종료를 요청한 뒤의 관측

남은 무응답 한도 k는 환경이 보장한 상한에서 이미 소진한 횟수를 뺀 값이다.
평균 응답 시간이나 관측 최댓값만으로는 이 상한을 정당화할 수 없다.
confirmed는 올바른 대상의 실제 종료를 확인한 사건으로 가정한다.
-/
namespace Stop

inductive State where
  | waiting (k : Nat)
  | confirmed
  | falseOk

inductive Act where
  | idle | poll | reportOk

open State Act

/-- 가능한 환경 결과를 모두 나열한다. idle은 무응답 한도를 소비하지 않는다. -/
inductive Step : State → Act → State → Prop where
  | pause (s) : Step s idle s
  | ack (k) : Step (waiting k) poll confirmed
  | miss (k) : Step (waiting (k+1)) poll (waiting k)
  | premature (k) : Step (waiting k) reportOk falseOk

def game : Game State Act where
  safe s := s ≠ falseOk
  -- 거짓 성공도 겉으로는 완료다. safe가 그 경로를 배제해야 한다.
  goal s := match s with
    | waiting _ => false
    | confirmed | falseOk => true
  step := Step

/-- 대기만 하면 안전하지만 한 번도 완료되지 않는 실제 무한 실행이 존재한다. -/
theorem idle_forever (k : Nat) :
    ∃ x : Nat → State, x 0 = waiting k ∧
      ∀ i, game.step (x i) idle (x (i+1)) ∧ game.safe (x i) ∧ ¬ game.goal (x i) :=
  ⟨fun _ => waiting k, rfl, fun _ => ⟨Step.pause _, (by intro h; cases h), by intro h; cases h⟩⟩

def rank : State → Nat
  | waiting k => k + 1
  | confirmed | falseOk => 0

/-- 매번 조회하면 가능한 양쪽 결과 모두 안전하고 남은 랭크를 줄인다. -/
theorem poll_decreases : ∀ s, game.safe s → ¬ game.goal s →
    ∃ a, game.Forces s a (fun t => game.safe t ∧ rank t < rank s) := by
  intro s _ pending
  cases s with
  | confirmed | falseOk => exact (pending rfl).elim
  | waiting k =>
    refine ⟨poll, ⟨confirmed, Step.ack k⟩, ?_⟩
    intro t step
    change Step (waiting k) poll t at step
    cases step with
    | ack => exact ⟨(by intro h; cases h), Nat.zero_lt_succ _⟩
    | miss => exact ⟨(by intro h; cases h), Nat.lt_succ_self _⟩

/-- 확인 없이 완료를 보고해도 안전 조건 때문에 어떤 예산으로도 통과하지 못한다. -/
theorem reject_false_ok (n k : Nat) :
    ¬ game.Forces (waiting k) reportOk (game.Win n) := by
  intro h
  have bad := h.2 falseOk (Step.premature k)
  cases n with
  | zero | succ => exact bad.1 rfl

/-- 상한뿐 아니라 하한도 증명한다. k번 무응답이 가능하면 k번의 조회로는 부족하다. -/
theorem exact_budget (n k : Nat) : game.Win n (waiting k) ↔ k + 1 ≤ n := by
  constructor
  · induction n generalizing k with
    | zero => intro w; cases w.2
    | succ n ih =>
      intro w
      obtain ⟨a, enabled, all⟩ := game.move_exists w (by intro h; cases h)
      cases a with
      | idle => exact Nat.le_succ_of_le (ih k (all _ (Step.pause _)))
      | reportOk => exact (reject_false_ok n k ⟨enabled, all⟩).elim
      | poll =>
        cases k with
        | zero => exact Nat.succ_le_succ (Nat.zero_le _)
        | succ k => exact Nat.succ_le_succ (ih k (all _ (Step.miss k)))
  · exact game.rank_bound rank poll_decreases n (waiting k) (by intro h; cases h)

/-- 한 번 대기해도 좋은 정확한 조건. n은 대기 한 단계를 쓴 뒤의 잔여 예산이다. -/
theorem idle_allowed (n k : Nat) :
    game.Forces (waiting k) idle (game.Win n) ↔ k + 1 ≤ n := by
  constructor
  · intro h
    exact (exact_budget n k).mp (h.2 _ (Step.pause _))
  · intro h
    refine ⟨⟨_, Step.pause _⟩, ?_⟩
    intro t st
    change Step (waiting k) idle t at st
    cases st
    exact (exact_budget n k).mpr h

/-- 각 유한한 무응답 한도에는 그것을 감당하는 실행 예산이 있다. -/
theorem budget_for_each_delay : ∀ k, ∃ n, game.Win n (waiting k) :=
  fun k => ⟨k+1, (exact_budget (k+1) k).mpr (Nat.le_refl _)⟩

/-- 어떤 고정된 단계 수도 임의로 긴 유한 지연을 전부 감당하지는 못한다. -/
theorem no_uniform_budget : ¬ ∃ n, ∀ k, game.Win n (waiting k) := by
  rintro ⟨n, h⟩
  exact Nat.not_succ_le_self n ((exact_budget n n).mp (h n))

/-- 2회 미확인이 가능한 계약에서는 세 번째 조회까지 예산이 필요하다. -/
example : game.Win 3 (waiting 2) := (exact_budget 3 2).mpr (by decide)
example : ¬ game.Win 2 (waiting 2) := fun h => Nat.not_succ_le_self _ ((exact_budget 2 2).mp h)

/-! ### 경계값과 약화된 계약을 대조하는 회귀 예제 -/
namespace Checks

-- 안전성 검사를 제거한 변형 모델에서는 미확인 성공이 한 단계 안에 허용된다.
def weakened : Game State Act := { game with safe := fun _ => True }

example (k : Nat) : weakened.Forces (waiting k) reportOk (weakened.Win 0) := by
  refine ⟨⟨_, Step.premature k⟩, ?_⟩
  intro t st
  change Step (waiting k) reportOk t at st
  cases st
  exact ⟨trivial, rfl⟩

example (k : Nat) : ¬ game.Forces (waiting k) reportOk (game.Win 0) :=
  reject_false_ok 0 k

-- 무응답이 두 번 가능하면 총 4단계에서 한 번 대기해도 된다. 총 3단계라면 안 된다.
example : game.Forces (waiting 2) idle (game.Win 3) := (idle_allowed 3 2).mpr (by decide)
example : ¬ game.Forces (waiting 2) idle (game.Win 2) :=
  fun h => Nat.not_succ_le_self _ ((idle_allowed 2 2).mp h)

-- 후속 상태가 없으면 전칭식은 거짓조차 보장하는 것처럼 보인다. Forces는 이를 거부한다.
example : ∀ t, game.step confirmed poll t → False := by
  intro t step
  change Step confirmed poll t at step
  cases step
example : ¬ game.Forces confirmed poll (fun _ => False) := by
  apply game.dead_action
  intro t step
  change Step confirmed poll t at step
  cases step

end Checks
end Stop

/-! ## 반례. 각각 두 단계 안에 끝나는 두 정책을 자유롭게 섞으면 무한 순환이 가능하다. -/

namespace ChoiceExample

inductive State where
  | X | Y | done
open State

-- 첫 정책은 X에서만, 둘째 정책은 Y에서만 한 단계 우회한다.
def first : State → State
  | X => Y
  | Y | done => done
def second : State → State
  | Y => X
  | X | done => done

def WinsInTwo (p : State → State) : Prop :=
  ∀ s : Nat → State, (∀ n, s (n + 1) = p (s n)) →
    ∃ n : Nat, n ≤ 2 ∧ s n = done

private theorem wins (p : State → State) (h : ∀ x, p (p x) = done) :
    WinsInTwo p := by
  intro s step
  refine ⟨2, Nat.le_refl 2, ?_⟩
  calc
    s 2 = p (s 1) := step 1
    _ = p (p (s 0)) := congrArg p (step 0)
    _ = done := h (s 0)

theorem first_wins : WinsInTwo first := wins first (by intro x; cases x <;> rfl)
theorem second_wins : WinsInTwo second := wins second (by intro x; cases x <;> rfl)

-- 매 단계 정책을 새로 고르면 X와 Y 사이를 영원히 오갈 수 있다.
def alternate : Nat → State
  | 0 => X
  | n + 1 => match alternate n with
    | X => Y
    | Y => X
    | done => done

theorem union_can_avoid_goal :
    ∃ s : Nat → State, s 0 = X ∧
      (∀ n, s (n + 1) = first (s n) ∨ s (n + 1) = second (s n)) ∧
      (∀ n, s n ≠ done) := by
  refine ⟨alternate, rfl, ?_, ?_⟩
  · intro n
    rw [alternate]
    cases alternate n with
    | X | done => exact Or.inl rfl
    | Y => exact Or.inr rfl
  · intro n
    induction n with
    | zero => intro h; cases h
    | succ n ih =>
      rw [alternate]
      cases h : alternate n with
      | X | Y => intro eq; cases eq
      | done => exact (ih h).elim

end ChoiceExample

end SafeProgress
