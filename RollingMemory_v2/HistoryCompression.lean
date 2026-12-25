import Std
set_option autoImplicit false

/-!
# 반복 관측에서 과거 이력을 합칠 수 있는 조건

최신 관측이 리스트의 맨 앞이다. 빈 이력에서도 출력이 있는 Moore 기계다.
`ok h a`에 이력 h에서 행동 a의 허용 조건과 안전 조건을 함께 넣는다.
숨은 세계가 여러 개라면 모든 해당 세계에 대해 요구한다. 출력 의무가 없으면 True로 둔다.
유한 이력별 의무를 다루며 무한 실행의 진행성은 별도 조건이다.
-/
namespace HistoryCompression

variable {O M A : Type}

/-- 코드별 현재 행동과 다음 관측에 따른 갱신 규칙. -/
abbrev Row (O M A : Type) := A × (O → M)

def run (start : M) (table : M → Row O M A) : List O → M
  | [] => start
  | o :: h => (table (run start table h)).2 o

def Works (start : M) (table : M → Row O M A) (ok : List O → A → Prop) : Prop :=
  ∀ h, ok h (table (run start table h)).1

/-- 같은 코드로 묶인 모든 이력이 행동과 갱신 규칙 한 행을 공유해야 한다. -/
def Fits (code : List O → M) (ok : List O → A → Prop) (m : M) (r : Row O M A) : Prop :=
  ∀ h, code h = m → ok h r.1 ∧ ∀ o, code (o :: h) = r.2 o

def Compatible (code : List O → M) (ok : List O → A → Prop) : Prop :=
  ∀ m, ∃ r, Fits code ok m r

-- 유한 목록에서 행을 하나씩 선택한다. 비어 있는 목록의 기본 행은 시작 코드에서 얻는다.
private theorem chooseRows [DecidableEq M] (start : M) (states : List M)
    (p : M → A → Prop) (each : ∀ m, ∃ a, p m a) :
    ∃ f : M → A, ∀ m, m ∈ states → p m (f m) := by
  induction states with
  | nil =>
    obtain ⟨a, _⟩ := each start
    exact ⟨fun _ => a, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨a, ha⟩ := each x
    refine ⟨fun m => if m = x then a else f m, ?_⟩
    intro m mem
    dsimp only
    by_cases e : m = x
    · rw [if_pos e, e]; exact ha
    · rw [if_neg e]
      cases mem with
      | head => exact (e rfl).elim
      | tail _ ht => exact hf m ht

/-- 국소 조건을 만족하는 표를 실행하면 임의의 길이에서 원래 인코딩과 일치한다. -/
theorem realizes {start : M} {table : M → Row O M A} {code : List O → M}
    {ok : List O → A → Prop} (init : code [] = start)
    (rows : ∀ m, Fits code ok m (table m)) (h : List O) :
    run start table h = code h := by
  induction h with
  | nil => exact init.symm
  | cons o h ih =>
    rw [run, ih]
    exact ((rows _ h rfl).2 o).symm

theorem compatible_of_works {start : M} {table : M → Row O M A} {ok : List O → A → Prop}
    (works : Works start table ok) : Compatible (run start table) ok := by
  refine fun m => ⟨table m, ?_⟩
  intro h e
  rw [← e]
  exact ⟨works h, fun _ => rfl⟩

/-- 시작 코드와 모든 관측 이력의 안전·허용 의무를 만족하는 유한 제어기의 필요충분조건. -/
theorem controller_iff [DecidableEq M] (states : List M) (full : ∀ m, m ∈ states)
    (start : M) (ok : List O → A → Prop) :
    (∃ table : M → Row O M A, Works start table ok) ↔
    ∃ code : List O → M, code [] = start ∧ Compatible code ok := by
  constructor
  · rintro ⟨table, works⟩
    exact ⟨run start table, rfl, compatible_of_works works⟩
  · rintro ⟨code, init, compatible⟩
    obtain ⟨table, ht⟩ := chooseRows start states (Fits code ok) compatible
    have rows := fun m => ht m (full m)
    refine ⟨table, fun h => ?_⟩
    rw [realizes init rows]
    exact (rows _ h rfl).1

/-- 같은 코드에 도달하면 이후 동일한 관측열을 붙여도 다시 구별할 수 없다.
시간 순서의 접미사 future가 리스트 표현에서는 앞에 붙는다. -/
theorem same_future {code : List O → M} {ok : List O → A → Prop}
    (compatible : Compatible code ok) {h k : List O} (same : code h = code k)
    (future : List O) : code (future ++ h) = code (future ++ k) := by
  induction future with
  | nil => exact same
  | cons o tail ih =>
    obtain ⟨_, row⟩ := compatible (code (tail ++ h))
    exact ((row _ rfl).2 o).trans ((row _ ih.symm).2 o).symm

/-- 사용된 코드마다 대표 이력을 주면 공통 행동과 한 단계 갱신의 일관성만 검사해도 된다.
사용하지 않는 코드의 대표 이력에는 제약이 없다. -/
theorem compatible_iff {code : List O → M} {ok : List O → A → Prop}
    (rep : M → List O) (rep_ok : ∀ h, code (rep (code h)) = code h) :
    Compatible code ok ↔
      (∀ m, ∃ a, ∀ h, code h = m → ok h a) ∧
      (∀ h k, code h = code k → ∀ o, code (o :: h) = code (o :: k)) := by
  constructor
  · intro valid
    refine ⟨fun m => ?_, fun _ _ e o => same_future valid e [o]⟩
    obtain ⟨r, row⟩ := valid m
    exact ⟨r.1, fun h e => (row h e).1⟩
  · rintro ⟨common, step⟩ m
    obtain ⟨a, ha⟩ := common m
    refine ⟨(a, fun o => code (o :: rep m)), fun h e => ⟨ha h e, ?_⟩⟩
    rw [← e]
    exact step _ _ (rep_ok h).symm

theorem common_future_action {code : List O → M} {ok : List O → A → Prop}
    (compatible : Compatible code ok) {h k : List O} (same : code h = code k)
    (future : List O) : ∃ a, ok (future ++ h) a ∧ ok (future ++ k) a := by
  obtain ⟨r, row⟩ := compatible (code (future ++ h))
  exact ⟨r.1, (row _ rfl).1, (row _ (same_future compatible same future).symm).1⟩

namespace Delay

-- 현재 관측 직전의 비트를 출력한다. 아직 두 번 관측하지 않았다면 false다.
def latest : List Bool → Bool
  | [] => false
  | x :: _ => x

def previous : List Bool → Bool
  | [] => false
  | _ :: h => latest h

def ok (h : List Bool) (a : Bool) : Prop := a = previous h

/-- 두 이력의 최신 비트 쌍이 서로 다르면 지금 또는 한 단계 뒤에 서로 다른 출력이 필요하다. -/
theorem separate {code : List Bool → M} (valid : Compatible code ok)
    {x y u v : Bool} (e : code [x, y] = code [u, v]) : x = u ∧ y = v := by
  obtain ⟨_, left, right⟩ := common_future_action valid e [false]
  obtain ⟨_, nowL, nowR⟩ := common_future_action valid e []
  exact ⟨left.symm.trans right, nowL.symm.trans nowR⟩

/-- 현재 출력만 저장하면 같은 코드가 된 두 이력이 다음 단계에서 충돌한다. -/
theorem current_action_fails : ¬ Compatible previous ok := by
  intro valid
  have e : previous [false, false] = previous [true, false] := rfl
  exact Bool.noConfusion (separate valid e).1

/-- 임의의 올바른 제어기에서 네 입력 쌍은 서로 다른 코드에 도달한다. -/
theorem four_states_needed {start : M} {table : M → Row Bool M Bool}
    (works : Works start table ok) (x y : Bool × Bool)
    (same : run start table [x.1, x.2] = run start table [y.1, y.2]) : x = y := by
  obtain ⟨h, k⟩ := separate (compatible_of_works works) same
  exact Prod.ext h k

def shift (s : Bool × Bool) : Row Bool (Bool × Bool) Bool := (s.1, fun x => (s.2, x))

theorem four_states_work : Works (false, false) shift ok := by
  have inv (h : List Bool) : run (false, false) shift h = (previous h, latest h) := by
    induction h with
    | nil => rfl
    | cons x h ih => rw [run, ih]; rfl
  intro h
  rw [inv]
  rfl

end Delay
end HistoryCompression
