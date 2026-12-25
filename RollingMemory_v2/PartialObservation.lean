import SafeProgress

/-!
# 부분 관측에서의 안전한 진행

1. 실제 전이와 관측으로부터 가능한 세계의 집합을 갱신하고 SafeProgress.Game에 연결한다.
2. 이미 결과가 고정된 한 요청에서 재실행과 완료 보고를 구별할 최소 정보 조건을 증명한다.
3. 원 요청이 나중에 실행될 수 있을 때의 반례와 공유된 원자적 실행 연산을 대조한다.

추상 계약만 다룬다. OS 종료, 실제 실행기, 원장의 영속성, 외부 관측의 진실성은 별도 검증 대상이다.
-/

set_option autoImplicit false
namespace PartialObservation
open SafeProgress

/-- 실제 상태 W는 숨겨져 있다. 제어기는 자기 행동 A와 관측 O를 알고 있다. -/
structure Plant (W A O : Type) where
  step : W → A → O → W → Prop
  invariant : W → Prop
  achieved : W → Prop
  reported : Option O → Bool

/-- possible은 관측 이력으로 배제하지 못한 세계를 나타낸다. none은 초기 관측이다. -/
structure View (W O : Type) where
  last : Option O
  possible : W → Prop

namespace Plant
variable {W A O : Type} (p : Plant W A O)

def update (b : View W O) (a : A) (o : O) : View W O :=
  ⟨some o, fun t => ∃ s, b.possible s ∧ p.step s a o t⟩

/-- 실제로 허용된 전이를 관측하면 실제 세계가 갱신 결과에서 사라지지 않는다. -/
theorem retains_actual {b : View W O} {s t : W} {a : A} {o : O}
    (current : b.possible s) (step : p.step s a o t) :
    (p.update b a o).possible t := ⟨s, current, step⟩

/-- 가능한 세계가 비어 있어도, 그중 한 곳에서만 실행 가능한 행동이어도 거부한다. -/
def Enabled (b : View W O) (a : A) : Prop :=
  (∃ s, b.possible s) ∧ ∀ s, b.possible s → ∃ o t, p.step s a o t

def game : Game (View W O) A where
  safe b := (∃ s, b.possible s) ∧ ∀ s, b.possible s →
    p.invariant s ∧ (p.reported b.last → p.achieved s)
  goal b := p.reported b.last
  step b a c := p.Enabled b a ∧
    ∃ o t, (p.update b a o).possible t ∧ c = p.update b a o

/-- 추상 게임의 허용 행동은 가능한 세계 전부에 공통이고,
그 행동의 가능한 모든 관측 결과에서 후속 의무를 만족해야 한다. -/
theorem forces_iff (b : View W O) (a : A) (X : View W O → Prop) :
    p.game.Forces b a X ↔
      p.Enabled b a ∧ ∀ s, b.possible s → ∀ o t, p.step s a o t → X (p.update b a o) := by
  constructor
  · rintro ⟨⟨_, enabled, _⟩, all⟩
    refine ⟨enabled, ?_⟩
    intro s hs o t st
    exact all _ ⟨enabled, o, t, p.retains_actual hs st, rfl⟩
  · rintro ⟨enabled, all⟩
    obtain ⟨s, hs⟩ := enabled.1
    obtain ⟨o, t, st⟩ := enabled.2 s hs
    refine ⟨⟨p.update b a o, enabled, o, t, p.retains_actual hs st, rfl⟩, ?_⟩
    rintro _ ⟨_, out, dst, ⟨src, hsrc, step⟩, rfl⟩
    exact all src hsrc out dst step

/-- 허용 행동으로 실제 전이를 한 번 수행하면 남은 예산에서도 승리 가능하다. -/
theorem advance {b : View W O} {s t : W} {a : A} {o : O} {n : Nat}
    (current : b.possible s) (step : p.step s a o t)
    (allowed : p.game.Forces b a (p.game.Win n)) :
    (p.update b a o).possible t ∧ p.game.Win n (p.update b a o) :=
  ⟨p.retains_actual current step, ((p.forces_iff b a _).mp allowed).2 s current o t step⟩

/-- 관측 이력을 따라 실행된 실제 상태가 각 시점의 후보 집합에 남아 있는지 확인한다. -/
theorem tracks (v : Nat → View W O) (w : Nat → W)
    (init : (v 0).possible (w 0))
    (observed : ∀ i, ∃ a o, p.step (w i) a o (w (i+1)) ∧ v (i+1) = p.update (v i) a o)
    (i : Nat) : (v i).possible (w i) := by
  induction i with
  | zero => exact init
  | succ i ih =>
    obtain ⟨a, o, st, eq⟩ := observed i
    rw [eq]
    exact p.retains_actual ih st

/-- 최초 목표 도달까지의 기존 정리를 실제 세계의 불변식과 성공 사실로 옮긴다.
covers는 선택한 n까지 실제 상태를 포함한다는 별도 의무다. tracks로 도출할 수 있다. -/
theorem actual_progress (n : Nat) (v : Nat → View W O) (w : Nat → W)
    (win : p.game.Win n (v 0)) (follows : p.game.Follows n v)
    (covers : ∀ i ≤ n, (v i).possible (w i)) :
    ∃ k ≤ n, p.reported (v k).last ∧ p.achieved (w k) ∧ ∀ i ≤ k, p.invariant (w i) := by
  obtain ⟨k, hk, goal, safe⟩ := p.game.safe_progress n v win follows
  refine ⟨k, hk, goal, ((safe k (Nat.le_refl _)).2 _ (covers k hk)).2 goal, ?_⟩
  intro i hi
  exact ((safe i hi).2 _ (covers i (Nat.le_trans hi hk))).1

/-! ### 같은 관측에 숨겨진 두 상태 중 하나에서만 행동이 가능한 경우 -/
namespace Checks

def partialAction : Plant Bool Unit Unit where
  step s _ _ t := s = true ∧ t = s
  invariant _ := True
  achieved _ := False
  reported _ := false

def unknown : View Bool Unit := ⟨none, fun _ => True⟩

-- 가능한 모든 전이의 합집합은 비어 있지 않다.
example : ∃ s t, unknown.possible s ∧ partialAction.step s () () t :=
  ⟨true, true, trivial, rfl, rfl⟩

-- 그러나 false 세계에는 후속 상태가 없으므로 이 행동을 허용하면 안 된다.
example : ¬ partialAction.game.Forces unknown () (fun _ => True) := by
  intro h
  obtain ⟨o, t, eq, _⟩ := ((partialAction.forces_iff _ _ _).mp h).1.2 false trivial
  cases eq

-- 후보가 전혀 없는 이력에서도 전칭식을 공허하게 통과시키지 않는다.
example : ¬ partialAction.Enabled ⟨none, fun _ => False⟩ () := by
  rintro ⟨⟨_, impossible⟩, _⟩
  exact impossible

end Checks
end Plant

/-!
## 이미 결과가 고정된 한 요청의 복구

b = false는 과거 실행 0회, true는 1회다. 최초 요청은 더 이상 도착하지 않는다.
관측만 하며 기다리다가 한 번 결정한다. retry는 효과를 반드시 1회 더 만들고
accept는 기존 결과를 인정한다. 이 두 행동 이후에는 추가 실행이나 실패가 없다.
정책은 숨은 b를 받지 않는다. 어떤 유한 이력에서도 잘못된 결정을 제안하면 안 된다.
-/
namespace Recovery
variable {O : Type}

inductive Decision where
  | retry | accept

def count : Bool → Nat
  | false => 0
  | true => 1

def extra : Decision → Nat
  | .retry => 1
  | .accept => 0

def Correct (b : Bool) (d : Decision) : Prop := count b + extra d = 1

theorem incompatible (b : Bool) (d : Decision) :
    Correct b d → Correct (!b) d → False := by
  cases b <;> cases d <;> unfold Correct <;> decide

/-- 최신 관측이 리스트 앞에 있다. 아직 오지 않은 관측은 정책의 입력에 포함되지 않는다. -/
def history (s : Nat → O) : Nat → List O
  | 0 => []
  | n+1 => s n :: history s n

abbrev Sensor (O : Type) := Bool → (Nat → O) → Prop
abbrev Policy (O : Type) := List O → Option Decision

/-- 허용된 스트림 가운데 이 유한 관측 이력을 설명하는 것이 존재한다. -/
def Possible (m : Sensor O) (b : Bool) (h : List O) : Prop :=
  ∃ s n, m b s ∧ history s n = h

def Sound (m : Sensor O) (p : Policy O) : Prop :=
  ∀ b h d, Possible m b h → p h = some d → Correct b d

def Live (m : Sensor O) (p : Policy O) : Prop :=
  ∀ b s, m b s → ∃ n d, p (history s n) = some d

/-- 각 허용 실행에서 언젠가 반대쪽 모든 실행을 배제하는 유한 관측이 존재한다. -/
def Separates (m : Sensor O) : Prop :=
  ∀ b s, m b s → ∃ n, ¬ Possible m (!b) (history s n)

/-- 필요조건. 관측 가능성에 대한 판정 알고리즘을 가정하지 않는다. -/
theorem separation_necessary {m : Sensor O} {p : Policy O}
    (sound : Sound m p) (live : Live m p) : Separates m := by
  intro b s valid
  obtain ⟨n, d, chose⟩ := live b s valid
  refine ⟨n, fun other => ?_⟩
  exact incompatible b d (sound b _ d ⟨s, n, valid, rfl⟩ chose) (sound _ _ d other chose)

/-- 두 세계 모두에서 같은 무한 관측열을 허용하면 기다리는 시간을 늘려도 해결할 수 없다. -/
theorem common_stream_impossible {m : Sensor O} {s : Nat → O}
    (zero : m false s) (one : m true s) :
    ¬ ∃ p, Sound m p ∧ Live m p := by
  rintro ⟨p, sound, live⟩
  obtain ⟨n, excl⟩ := separation_necessary sound live false s zero
  exact excl ⟨s, n, one, rfl⟩

/-- 충분조건을 실행 가능한 정책으로 만들 때만 요구하는 판정기 계약. -/
structure Detector (m : Sensor O) where
  possible : Bool → List O → Bool
  exactAt : ∀ b h, possible b h = true ↔ Possible m b h

/-- 미확정과 모순은 모두 실행을 막지만, 모순은 관측 계약 위반으로 따로 다룬다. -/
inductive Status where
  | pending | inconsistent | decided (d : Decision)

def classify {m : Sensor O} (test : Detector m) (h : List O) : Status :=
  match test.possible false h, test.possible true h with
  | true, false => .decided .retry
  | false, true => .decided .accept
  | false, false => .inconsistent
  | true, true => .pending

def decideFrom {m : Sensor O} (test : Detector m) : Policy O :=
  fun h => match classify test h with
    | .decided d => some d
    | .pending => none
    | .inconsistent => none

theorem decision_sound {m : Sensor O} (test : Detector m) : Sound m (decideFrom test) := by
  intro b h d compatible choice
  have yes := (test.exactAt b h).mpr compatible
  unfold decideFrom classify at choice
  cases b with
  | false =>
    rw [yes] at choice
    cases t : test.possible true h <;> rw [t] at choice <;> cases choice
    rfl
  | true =>
    rw [yes] at choice
    cases t : test.possible false h <;> rw [t] at choice <;> cases choice
    rfl

theorem decision_live {m : Sensor O} (test : Detector m) (sep : Separates m) :
    Live m (decideFrom test) := by
  intro b s valid
  obtain ⟨n, excl⟩ := sep b s valid
  have yes := (test.exactAt b (history s n)).mpr ⟨s, n, valid, rfl⟩
  have no : test.possible (!b) (history s n) = false := by
    cases e : test.possible (!b) (history s n) with
    | false => rfl
    | true => exact (excl ((test.exactAt _ _).mp e)).elim
  cases b with
  | false =>
    change test.possible true _ = false at no
    exact ⟨n, .retry, by unfold decideFrom classify; rw [yes, no]⟩
  | true =>
    change test.possible false _ = false at no
    exact ⟨n, .accept, by unfold decideFrom classify; rw [yes, no]⟩

/-- 검증된 판정기를 전제로 한 실현 가능성의 필요충분조건. -/
theorem recovery_iff {m : Sensor O} (test : Detector m) :
    (∃ p, Sound m p ∧ Live m p) ↔ Separates m :=
  ⟨fun ⟨_, hs, hl⟩ => separation_necessary hs hl,
   fun sep => ⟨decideFrom test, decision_sound test, decision_live test sep⟩⟩

/-- 0부터 n-1까지 같은 관측을 했다면 n개 관측으로 만든 이력도 같다. -/
theorem history_congr {s t : Nat → O} {n : Nat} (same : ∀ i < n, s i = t i) :
    history s n = history t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change s n :: history s n = t n :: history t n
    exact congr (congrArg List.cons (same n (Nat.lt_succ_self n)))
      (ih fun i hi => same i (Nat.lt_succ_of_lt hi))

/-! ### 한쪽에서만 통지가 오는 경우. 무한 기록은 구별돼도 유한한 결정 근거는 부족하다. -/
namespace OneSided

-- 미실행이면 영원히 무통지, 실행됐으면 언젠가 적어도 한 번 통지가 온다.
def sensor : Sensor Bool
  | false, s => ∀ i, s i = false
  | true, s => ∃ i, s i = true

theorem pairwise_distinct (s t : Nat → Bool) (hs : sensor false s) (ht : sensor true t) :
    ∃ i, s i ≠ t i := by
  obtain ⟨i, yes⟩ := ht
  refine ⟨i, ?_⟩
  rw [hs i, yes]
  decide

/-- 얼마를 기다려도 바로 다음 순간에 첫 통지가 오는 실행을 배제할 수 없다. -/
theorem silent_prefix (n : Nat) : Possible sensor true (history (fun _ => false) n) := by
  let delayed := fun i : Nat => decide (i = n)
  refine ⟨delayed, n, ⟨n, ?_⟩, history_congr ?_⟩
  · exact decide_eq_true (Eq.refl n)
  · intro i lt
    exact decide_eq_false (Nat.ne_of_lt lt)

theorem impossible : ¬ ∃ p, Sound sensor p ∧ Live sensor p := by
  rintro ⟨p, sound, live⟩
  obtain ⟨n, excl⟩ := separation_necessary sound live false (fun _ => false) (fun _ => rfl)
  exact excl (silent_prefix n)

end OneSided

/-! ### 양쪽 모두 언젠가 확정 결과가 오는 경우. 전달 시각의 공통 상한은 없다. -/
namespace TwoSided

-- none은 무응답, some false는 이후 실행도 금지된 확정 미실행, some true는 기실행이다.
def legal (b : Bool) : Option Bool → Bool
  | none => true
  | some bit => bit == b

def sensor (b : Bool) (s : Nat → Option Bool) : Prop :=
  (∀ i, legal b (s i) = true) ∧ ∃ i, s i = some b

def fits (b : Bool) : List (Option Bool) → Bool
  | [] => true
  | e :: h => legal b e && fits b h

private theorem both {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem fits_history {b : Bool} {s : Nat → Option Bool} (ok : sensor b s) (n : Nat) :
    fits b (history s n) = true := by
  induction n with
  | zero => rfl
  | succ i ih => exact both.mpr ⟨ok.1 i, ih⟩

/-- 판정기가 인정한 어떤 이력도 허용된 무한 실행으로 확장할 수 있다. -/
theorem extend (b : Bool) (h : List (Option Bool)) :
    fits b h = true → Possible sensor b h := by
  induction h with
  | nil =>
    intro _
    exact ⟨fun _ => some b, 0, ⟨fun _ => by cases b <;> rfl, 0, rfl⟩, rfl⟩
  | cons e h ih =>
    intro fitsAll
    obtain ⟨okE, rest⟩ := both.mp fitsAll
    obtain ⟨s, n, ok, eq⟩ := ih rest
    let t := fun i => if i < n then s i else if i = n then e else some b
    have atN : t n = e := by
      unfold t
      rw [if_neg (Nat.lt_irrefl n), if_pos rfl]
    have earlier : ∀ i < n, t i = s i := fun i lt => if_pos lt
    refine ⟨t, n+1, ⟨?_, n+1, ?_⟩, ?_⟩
    · intro i
      by_cases lt : i < n
      · rw [earlier i lt]
        exact ok.1 i
      by_cases same : i = n
      · rw [same, atN]
        exact okE
      unfold t
      rw [if_neg lt, if_neg same]
      cases b <;> rfl
    · unfold t
      rw [if_neg (Nat.not_lt_of_ge (Nat.le_succ n)), if_neg (Nat.succ_ne_self n)]
    · exact congr (congrArg List.cons atN) ((history_congr earlier).trans eq)

def detector : Detector sensor where
  possible := fits
  exactAt b h := by
    refine ⟨extend b h, ?_⟩
    rintro ⟨s, n, ok, rfl⟩
    exact fits_history ok n

theorem separates : Separates sensor := by
  intro b s ok
  obtain ⟨i, key⟩ := ok.2
  refine ⟨i+1, ?_⟩
  intro other
  have h : fits (!b) (history s (i+1)) = true := (detector.exactAt _ _).mpr other
  have bad : legal (!b) (s i) = true := (both.mp h).1
  rw [key] at bad
  cases b <;> cases bad

/-- 양쪽 세계 모두 임의 길이의 무응답 뒤에 결과가 오는 실행을 갖는다. -/
theorem delayed_witness (b : Bool) (n : Nat) :
    ∃ s, sensor b s ∧ (∀ i < n, s i = none) ∧ s n = some b := by
  let s := fun i => if i < n then none else some b
  have atN : s n = some b := if_neg (Nat.lt_irrefl _)
  refine ⟨s, ⟨?_, n, atN⟩, fun _ lt => if_pos lt, atN⟩
  intro i
  unfold s
  by_cases lt : i < n
  · rw [if_pos lt]
    rfl
  · rw [if_neg lt]
    cases b <;> rfl

theorem verified : Sound sensor (decideFrom detector) ∧ Live sensor (decideFrom detector) :=
  ⟨decision_sound detector, decision_live detector separates⟩

-- 실제로 평가 가능한 결정 함수. 리스트는 최신 관측부터 나열한다.
example : classify detector [none, none] = .pending := rfl
example : decideFrom detector [some false, none] = some .retry := rfl
example : decideFrom detector [some true, none] = some .accept := rfl
example : classify detector [some false, some true] = .inconsistent := rfl

end TwoSided
end Recovery

/-! ## 최초 요청이 아직 도착할 수 있는 별도 모델 -/

namespace LateEffect

-- 한 요청의 누적 효과 횟수만 센다. 재개 시점에는 두 세계 모두 0이다.
-- late = true이면 관측 전에 보낸 원 요청이 관측 뒤에 한 번 도착한다.
def observed (_late : Bool) : Nat := 0

def lateCount : Bool → Nat
  | false => 0
  | true => 1

-- 누적 횟수는 감소하지 않는다. 중간과 끝에서 상한을 지키고 끝에는 1이어야 한다.
def Correct (mid final : Nat) : Prop :=
  mid ≤ 1 ∧ final ≤ 1 ∧ final = 1

-- 중복 제거 없이 재개 측이 관측값만 보고 결정한 횟수만큼 실행한다.
-- 재개 측이 모든 재실행을 끝낼 때까지 원 요청이 지연될 수 있다는 것만으로 충분하다.
def RawOK (retry : Nat → Nat) (late : Bool) : Prop :=
  let k := retry (observed late)
  Correct k (k + lateCount late)

theorem snapshot_insufficient (retry : Nat → Nat) :
    ¬ (∀ late : Bool, RawOK retry late) := by
  intro ok
  have mustRetry : retry 0 = 1 := (ok false).2.2
  have mustLimit : retry 0 + 1 ≤ 1 := (ok true).2.1
  rw [mustRetry] at mustLimit
  exact (by decide : ¬ (1 + 1 : Nat) ≤ 1) mustLimit

-- 원 요청과 재개 측이 같은 요청 키로 아래 원자적 연산을 사용한다고 가정한다.
-- 이미 발생한 효과는 그대로 두며 효과와 중복 제거 기록 사이에 틈이 없다.
def ensure : Nat → Nat
  | 0 => 1
  | n + 1 => n + 1

def original : Bool → Nat → Nat
  | false => id
  | true => ensure

-- 재개 측은 항상 한 번 ensure한다. 원 요청의 도착 여부와 두 선형화 순서를 다룬다.
theorem shared_key_suffices (late : Bool) :
    Correct (ensure 0) (original late (ensure 0)) ∧
    Correct (original late 0) (ensure (original late 0)) := by
  cases late <;> unfold Correct <;> decide

end LateEffect

end PartialObservation
