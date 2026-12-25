import Std

/-!
# 한 결정 시점에서의 정보와 제어

세계 w는 같은 결정을 내려야 하는 시점까지의 이력과 가능한 이후 사건을 함께 나타낸다.
제어기가 보는 입력은 그중 일부뿐이다. 장기 실행에 적용하려면 각 행동 뒤 남은
의무를 good에 포함해야 한다. 아래 정리는 임의의 무한 게임 합성기가 아니다.
-/

set_option autoImplicit false
namespace Information
variable {W I J A : Type}

structure Problem (W I A : Type) where
  possible : W → Prop
  signal : W → I
  allowed : A → Prop
  good : W → A → Prop

namespace Problem
variable (p : Problem W I A)

def Common (i : I) (a : A) : Prop :=
  ∀ w, p.possible w → p.signal w = i → p.allowed a ∧ p.good w a

def Works (policy : I → A) : Prop :=
  ∀ w, p.possible w → p.allowed (policy (p.signal w)) ∧ p.good w (policy (p.signal w))

def Feasible : Prop :=
  (∃ w, p.possible w) ∧ ∃ policy, p.Works policy

theorem policy_iff (policy : I → A) :
    p.Works policy ↔ ∀ i, p.Common i (policy i) := by
  constructor
  · intro ok i w hw eq
    rw [← eq]
    exact ok w hw
  · intro byCell w hw
    exact byCell _ w hw rfl

/-- 한 관측값을 공유하는 세계에 공통으로 통하는 행동이 없으면 어떤 정책도 실패한다. -/
theorem conflict {x y : W} (hx : p.possible x) (hy : p.possible y)
    (same : p.signal x = p.signal y)
    (apart : ∀ a, p.allowed a → p.good x a → p.good y a → False) : ¬ p.Feasible := by
  rintro ⟨_, policy, ok⟩
  have ax := ok x hx
  have ay := ok y hy
  rw [same] at ax
  exact apart _ ax.1 ax.2 ay.2

/-- 기존 정책이 필요로 한 신호를 복원할 수 있고 기존의 성공 행동을 유지하면,
환경을 제한하거나 제어를 확장한 새 설계로 기존 정책을 옮길 수 있다. -/
theorem transfer (q : Problem W J A) (nonempty : ∃ w, q.possible w)
    (subset : ∀ w, q.possible w → p.possible w)
    (project : J → I) (readback : ∀ w, q.possible w → project (q.signal w) = p.signal w)
    (preserve : ∀ w a, q.possible w → p.allowed a → p.good w a → q.allowed a ∧ q.good w a)
    (old : p.Feasible) : q.Feasible := by
  obtain ⟨_, pol, works⟩ := old
  refine ⟨nonempty, fun j => pol (project j), ?_⟩
  intro w hw
  dsimp only
  rw [readback w hw]
  exact preserve _ _ hw (works w (subset w hw)).1 (works w (subset w hw)).2

/-- 유한한 행동 목록에서 공통 행동을 고르는 함수. 공통 행동이 없는 경우의 기본값은 feasible_iff의 성공 판정에 쓰이지 않는다. -/
def pick (test : A → Bool) (fallback : A) : List A → A
  | [] => fallback
  | a :: tail => if test a then a else pick test fallback tail

private theorem pick_ok (test : A → Bool) (fallback : A) (all : List A)
    (found : ∃ a, a ∈ all ∧ test a = true) : test (pick test fallback all) = true := by
  induction all with
  | nil => obtain ⟨_, no, _⟩ := found; cases no
  | cons a tail ih =>
    by_cases yes : test a = true
    · rw [pick, if_pos yes]
      exact yes
    rw [pick, if_neg yes]
    apply ih
    obtain ⟨b, hb, ok⟩ := found
    cases hb with
    | head => exact (yes ok).elim
    | tail _ mem => exact ⟨b, mem, ok⟩

/-- 판정 가능한 공통 행동과 빠짐없는 유한 행동 목록이 주어졌을 때의 필요충분조건. -/
theorem feasible_iff (test : I → A → Bool)
    (correct : ∀ i a, test i a = true ↔ p.Common i a)
    (fallback : A) (all : List A) (full : ∀ a, a ∈ all) :
    p.Feasible ↔ (∃ w, p.possible w) ∧ ∀ i, ∃ a, p.Common i a := by
  constructor
  · rintro ⟨w, policy, hp⟩
    exact ⟨w, fun i => ⟨policy i, (p.policy_iff _).mp hp i⟩⟩
  · rintro ⟨w, ok⟩
    refine ⟨w, fun i => pick (test i) fallback all, (p.policy_iff _).mpr ?_⟩
    intro i
    obtain ⟨a, ha⟩ := ok i
    exact (correct i _).mp (pick_ok _ _ _ ⟨a, full a, (correct i a).mpr ha⟩)

end Problem
end Information
