import RobustEnvelope
set_option autoImplicit false

/-!
서로 다른 요청을 반복한다. none은 기실행, some i는 미실행과 새 힌트다.
매 이력 뒤 미실행 조건부 힌트 분포와 20% 교체 규칙이 같다고 가정한다.
비용은 미실행에만 매긴다. 이 가정은 실제 신호열의 독립성을 증명하지 않는다.
-/
namespace FreshHints
open Retry

abbrev Input := Option Hint
abbrev Policy := List Input → Input → Nat

-- 하한은 이전 이력을 전부 보고 매번 디코더 표까지 다시 고를 수 있어도 적용된다.
def ValidOnline (b : Nat) (p : Policy) : Prop :=
  ∀ h, ∃ xs, p h none = 0 ∧ Deploy b xs (fun i => p h (some i))

def price (p : Policy) (h : List Input) (i : Hint) := cost i (p h (some i))

theorem exact_each {b : Nat} {p : Policy} (valid : ValidOnline b p) (h : List Input) (x : Input) :
    (match x with | none => 1 | some _ => 0) + extra (p h x) = 1 := by
  obtain ⟨_, done, run⟩ := valid h
  cases x with
  | none => rw [done]; rfl
  | some i => exact (exact_effect run).2 i

theorem prefix_cost {b : Nat} {p : Policy} (valid : ValidOnline b p) (h : List Input) :
    Achieves b (price p h) := by
  obtain ⟨xs, _, run⟩ := valid h
  exact ⟨xs, _, run, fun _ => rfl⟩

theorem prefix_bounds {k : Nat} {p : Policy} (valid : ValidOnline (k+1) p) (h : List Input) :
    mean100 (best (meanOpt k)) ≤ mean100 (price p h) ∧
    risk500 (best (riskOpt k)) ≤ risk500 (price p h) :=
  (optimal k).2.2 _ (prefix_cost valid h)

theorem prefix_envelope {k : Nat} {p : Policy} (valid : ValidOnline (k+1) p) (h : List Input) :
    Covered k (price p h) := envelope k (prefix_cost valid h)

-- 표에 있는 명령만 상태로 쓴다. 최신 입력이 이력의 맨 앞이다.
abbrev State (xs : List Nat) := {a : Nat // a ∈ xs}

def run {xs : List Nat} (start : State xs) (step : State xs → Input → State xs) :
    List Input → State xs
  | [] => start
  | x :: h => step (run start step h) x

def online {xs : List Nat} (start : State xs) (step : State xs → Input → State xs) :
    Policy := fun h x => (step (run start step h) x).val

def Repeats (b : Nat) (v : Hint → Nat) : Prop :=
  ∃ (xs : List Nat) (start : State xs) (step : State xs → Input → State xs),
    xs.length ≤ 2^b ∧ ValidOnline b (online start step) ∧
    ∀ h i, price (online start step) h i = v i

/-- 한 번 달성 가능한 비용 벡터를 하나의 고정된 유한 제어기로 매번 달성할 수 있다. -/
theorem repeat_iff (b : Nat) (v : Hint → Nat) : Repeats b v ↔ Achieves b v := by
  constructor
  · rintro ⟨_, _, _, _, valid, eq⟩
    obtain ⟨xs, _, deploy⟩ := valid []
    exact ⟨xs, _, deploy, eq []⟩
  · rintro ⟨xs, pick, deploy, eq⟩
    let start : State xs := ⟨0, deploy.2.1⟩
    let step : State xs → Input → State xs := fun _ x => match x with
      | none => start
      | some i => ⟨pick i, (deploy.2.2 i).1⟩
    exact ⟨xs, start, step, deploy.1, fun _ => ⟨xs, rfl, deploy⟩, fun _ => eq⟩

theorem optimal_repeat (k : Nat) :
    Repeats (k+1) (best (meanOpt k)) ∧ Repeats (k+1) (best (riskOpt k)) :=
  ⟨(repeat_iff _ _).mpr (optimal k).1, (repeat_iff _ _).mpr (optimal k).2.1⟩

end FreshHints
