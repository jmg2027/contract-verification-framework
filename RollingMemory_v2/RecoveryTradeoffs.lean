import PartialObservation
import Information
import Frontier

/-!
# 한 요청의 중복 생성 방지와 완료에 필요한 최소 조합

목표는 허용된 모든 일정에서 같은 요청의 물리적 생성 횟수가 언제나 1 이하이고
마지막에는 1인 것이다. 프로세스 생존 여부나 성공 통지의 도착은 포함하지 않는다.

시간 순서
* 과거에 생성 여부 한 비트가 한 번 제공된다. 보존 여부와 인코딩은 설계 선택이다.
* 공백 중 원 요청이 실행될 수 있다. 이후 복구 결정 시점에 현재 횟수를 읽을 수 있다.
* 복구는 한 번의 유한한 결정이다. 별도 대기·조회 반복, 신규 실패는 이 모델에 없다.
* 차단을 택하면 보류된 원 요청보다 먼저 효력을 발휘한다. 단순 취소 신호는 해당하지 않는다.
* 공유 키 모드는 최초 요청부터 효과 자체가 같은 원자적 중복 제거 영역에 있다는 계약이다.
  복구할 때 로컬 원장에 키를 추가하는 동작으로는 이 모드를 구현할 수 없다.
-/

set_option autoImplicit false
namespace Tradeoffs
open PartialObservation.LateEffect

structure Caps where
  readNow : Bool  -- O, 복구 시점의 신뢰 가능한 조회
  memory  : Bool  -- M, 이전에 관측한 한 비트의 보존
  stable  : Bool  -- S, 과거 관측과 현재 결정 사이에 실행되지 않음
  fence   : Bool  -- F, 지연된 이전 요청을 확실히 무효화하고 한 번 실행
  quiet   : Bool  -- Q, 결정 뒤 도착할 이전 요청이 없음
  keyed   : Bool  -- K, 원 요청과 복구가 공동으로 쓰는 원자적 ensure
  deriving Repr, DecidableEq

inductive World where
  | lost    -- 원 요청은 실행되지 않는다
  | early   -- 첫 관측 전 이미 실행
  | gap     -- 첫 관측 이후 복구 결정 직전에 실행
  | late    -- 차단하지 않으면 결정 후 도착
  deriving Repr

inductive Action where
  | keep | retry | fencedRetry | ensureKey
  deriving Repr

def oldBit : World → Bool
  | .early => true
  | .lost | .gap | .late => false

def nowBit : World → Bool
  | .early | .gap => true
  | .lost | .late => false

def arrives : World → Bool
  | .late => true
  | .lost | .early | .gap => false

def possible (c : Caps) : World → Prop
  | .lost | .early => True
  | .gap => c.stable = false
  | .late => c.quiet = false

def allowed (c : Caps) : Action → Prop
  | .keep | .retry => True
  | .fencedRetry => c.fence = true
  | .ensureKey => c.keyed = true

/-- 복구 직후와 지연 도착까지 처리한 후의 누적 횟수. 감소하는 전이는 없다. -/
def counts (w : World) (a : Action) : Nat × Nat :=
  let n := PartialObservation.Recovery.count (nowBit w)
  let d := lateCount (arrives w)
  match a with
  | .keep => (n, n + d)
  | .retry => (n+1, n+1+d)
  | .fencedRetry => (n+1, n+1)
  | .ensureKey => (ensure n, original (arrives w) (ensure n))

def good (w : World) (a : Action) : Prop :=
  Correct (counts w a).1 (counts w a).2

/-- 저장 인코딩은 현재 관측 전에 결정된다. M이 없으면 저장 입력은 상수다. -/
def task {M : Type} (c : Caps) (save : Bool → M) :
    Information.Problem World (M × Bool) Action where
  possible := possible c
  signal w := (save (c.memory && oldBit w), c.readNow && nowBit w)
  allowed := allowed c
  good := good

/-- 참조 명세. 환경 조건식이나 아래에서 구할 최소 조합은 정의에 사용하지 않는다. -/
def Realizable (c : Caps) : Prop := ∃ save : Bool → Bool, (task c save).Feasible

/-- 가능한 행동 네 가지를 실제 횟수 식에 대입한 뒤 두 세계에서의 교집합을 검사한다. -/
private theorem differentCounts (c : Caps) (noKey : c.keyed = false) (w : World)
    (executed : nowBit w = true) :
    ∀ a, allowed c a → good .lost a → good w a → False := by
  intro a ok left right
  cases a with
  | keep => exact (by decide : ¬ (0 : Nat) = 1) left.2.2
  | retry =>
    have cap := right.1
    change PartialObservation.Recovery.count (nowBit w) + 1 ≤ 1 at cap
    rw [executed] at cap
    exact (by decide : ¬ (1 : Nat) + 1 ≤ 1) cap
  | fencedRetry =>
    have cap := right.1
    change PartialObservation.Recovery.count (nowBit w) + 1 ≤ 1 at cap
    rw [executed] at cap
    exact (by decide : ¬ (1 : Nat) + 1 ≤ 1) cap
  | ensureKey => exact Bool.noConfusion (noKey.symm.trans ok)

private theorem lateRace (c : Caps) (noKey : c.keyed = false) (noFence : c.fence = false) :
    ∀ a, allowed c a → good .lost a → good .late a → False := by
  intro a ok left right
  cases a with
  | keep => exact (by decide : ¬ (0 : Nat) = 1) left.2.2
  | retry => exact (by decide : ¬ (2 : Nat) ≤ 1) right.2.1
  | fencedRetry => exact Bool.noConfusion (noFence.symm.trans ok)
  | ensureKey => exact Bool.noConfusion (noKey.symm.trans ok)

/-- 하한은 저장 타입의 크기에 의존하지 않는다. 보지 못한 사건은 더 큰 메모리로 복원할 수 없다. -/
theorem necessary {M : Type} (c : Caps) (save : Bool → M) (ok : (task c save).Feasible)
    (noKey : c.keyed = false) :
    (c.readNow = true ∨ (c.memory = true ∧ c.stable = true)) ∧
    (c.fence = true ∨ c.quiet = true) := by
  constructor
  · cases o : c.readNow with
    | true => exact Or.inl rfl
    | false =>
      right
      constructor
      · cases m : c.memory with
        | true => rfl
        | false =>
          apply False.elim
          refine (task c save).conflict (x := .lost) (y := .early) trivial trivial ?_
            (differentCounts c noKey .early rfl) ok
          dsimp only [task]
          rw [m, o]
          rfl
      · cases s : c.stable with
        | true => rfl
        | false =>
          apply False.elim
          refine (task c save).conflict (x := .lost) (y := .gap) trivial s ?_
            (differentCounts c noKey .gap rfl) ok
          dsimp only [task]
          rw [o]
          rfl
  · cases f : c.fence with
    | true => exact Or.inl rfl
    | false =>
      right
      cases q : c.quiet with
      | true => rfl
      | false =>
        exact ((task c save).conflict (x := .lost) (y := .late) trivial q rfl
          (lateRace c noKey f) ok).elim

def evidence (c : Caps) (x : Bool × Bool) : Bool :=
  if c.readNow then x.2 else x.1

/-- 실행 가능한 정책. 작업의 숨은 세계 대신 두 비트만 입력받는다. -/
def policy (c : Caps) (x : Bool × Bool) : Action :=
  if c.keyed then .ensureKey
  else if evidence c x then .keep
  else if c.fence then .fencedRetry
  else .retry

theorem read_correct (c : Caps)
    (info : c.readNow = true ∨ (c.memory = true ∧ c.stable = true))
    (w : World) (hw : possible c w) :
    evidence c ((task c id).signal w) = nowBit w := by
  dsimp only [evidence, task]
  cases o : c.readNow with
  | true => rfl
  | false =>
    obtain ⟨m, s⟩ := info.resolve_left (fun h => Bool.noConfusion (o.symm.trans h))
    rw [m]
    cases w with
    | early | lost | late => rfl
    | gap => exact Bool.noConfusion (s.symm.trans hw)

def Condition (c : Caps) : Prop :=
  c.keyed = true ∨
  ((c.readNow = true ∨ (c.memory = true ∧ c.stable = true)) ∧
   (c.fence = true ∨ c.quiet = true))

theorem policy_works (c : Caps) (h : Condition c) : (task c id).Works (policy c) := by
  intro w hw
  change possible c w at hw
  change allowed c (policy c ((task c id).signal w)) ∧ good w (policy c ((task c id).signal w))
  unfold policy
  cases k : c.keyed with
  | true =>
    refine ⟨k, ?_⟩
    change good w .ensureKey
    cases w <;> unfold good Correct <;> decide
  | false =>
    obtain ⟨info, race⟩ := Or.resolve_left h (fun yes => Bool.noConfusion (k.symm.trans yes))
    rw [read_correct c info w hw]
    cases w with
    | early => exact ⟨trivial, (by unfold good Correct; decide : good .early .keep)⟩
    | gap => exact ⟨trivial, (by unfold good Correct; decide : good .gap .keep)⟩
    | lost =>
      cases f : c.fence with
      | true => exact ⟨f, by unfold good Correct; decide⟩
      | false => exact ⟨trivial, by unfold good Correct; decide⟩
    | late =>
      have f := race.resolve_right (fun q => Bool.noConfusion (q.symm.trans hw))
      rw [f]
      exact ⟨f, by unfold good Correct; decide⟩

/-- 성공하는 정책의 존재는 식의 두 대안 중 적어도 하나가 성립하는 것과 동치다. -/
theorem characterization (c : Caps) : Realizable c ↔ Condition c := by
  constructor
  · rintro ⟨save, ok⟩
    cases k : c.keyed with
    | true => exact Or.inl k
    | false => exact Or.inr (necessary c save ok k)
  · exact fun h => ⟨id, ⟨.lost, trivial⟩, policy c, policy_works c h⟩

theorem one_bit_enough {M : Type} (c : Caps) (save : Bool → M)
    (ok : (task c save).Feasible) : Realizable c := by
  apply (characterization c).mpr
  cases k : c.keyed with
  | true => exact Or.inl k
  | false => exact Or.inr (necessary c save ok k)

/-! ## 전체 설계 공간에 대한 계산과 포함 극소성 -/

def feasible (c : Caps) : Bool :=
  c.keyed || ((c.readNow || (c.memory && c.stable)) && (c.fence || c.quiet))

private theorem dis (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem con (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem feasible_exact (c : Caps) : feasible c = true ↔ Realizable c := by
  apply Iff.trans _ (characterization c).symm
  exact (dis _ _).trans (or_congr Iff.rfl ((con _ _).trans (and_congr
    ((dis _ _).trans (or_congr Iff.rfl (con _ _))) (dis _ _))))

/-- x에 있는 모든 기능·환경 보장이 y에도 있다. 서로 다른 축에는 가격을 매기지 않는다. -/
def Below (x y : Caps) : Prop :=
  (x.readNow = true → y.readNow = true) ∧ (x.memory = true → y.memory = true) ∧
  (x.stable = true → y.stable = true) ∧ (x.fence = true → y.fence = true) ∧
  (x.quiet = true → y.quiet = true) ∧ (x.keyed = true → y.keyed = true)

instance (x y : Caps) : Decidable (Below x y) := by unfold Below; infer_instance

theorem monotone {x y : Caps} (le : Below x y) (ok : Realizable x) : Realizable y := by
  obtain ⟨o, m, s, f, q, k⟩ := le
  apply (characterization y).mpr
  rcases (characterization x).mp ok with key | ⟨info, lateSafe⟩
  · exact Or.inl (k key)
  · exact Or.inr ⟨info.imp o (fun h => ⟨m h.1, s h.2⟩), lateSafe.imp f q⟩

def strict (x y : Caps) : Bool := decide (Below x y ∧ ¬ Below y x)
def Minimal (c : Caps) : Prop :=
  Realizable c ∧ ∀ d, Realizable d → Below d c → Below c d

private def bits (f : Bool → List Caps) : List Caps := f false ++ f true

def space : List Caps :=
  bits fun o => bits fun m => bits fun s => bits fun f => bits fun q => bits fun k =>
    [⟨o,m,s,f,q,k⟩]

private theorem leftMem {x : Caps} (xs ys : List Caps) (hx : x ∈ xs) : x ∈ xs ++ ys := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    cases hx with
    | head => exact .head _
    | tail _ mem => exact .tail _ (ih mem)

private theorem rightMem {x : Caps} (xs ys : List Caps) (hx : x ∈ ys) : x ∈ xs ++ ys := by
  induction xs with
  | nil => exact hx
  | cons a xs ih => exact .tail _ ih

private theorem inBits (f : Bool → List Caps) (b : Bool) (x : Caps)
    (mem : x ∈ f b) : x ∈ bits f := by
  cases b with
  | false => exact leftMem _ _ mem
  | true => exact rightMem _ _ mem

theorem exhaustive (c : Caps) : c ∈ space := by
  obtain ⟨o,m,s,f,q,k⟩ := c
  unfold space
  apply inBits _ o
  apply inBits _ m
  apply inBits _ s
  apply inBits _ f
  apply inBits _ q
  exact inBits _ k _ (.head _)

def minima := Frontier.minima strict feasible space

theorem minima_spec (test : Caps → Bool) (verified : ∀ c, test c = true ↔ Realizable c)
    (x : Caps) : x ∈ Frontier.minima strict test space ↔ Minimal x := by
  refine (Frontier.mem_minima_exhaustive strict test space x exhaustive).trans ?_
  constructor
  · rintro ⟨ok, no⟩
    refine ⟨(verified x).mp ok, ?_⟩
    intro y wins le
    by_cases xy : Below x y
    · exact xy
    have fail := no y ((verified y).mpr wins)
    have smaller : strict y x = true := decide_eq_true (And.intro le xy)
    exact Bool.noConfusion (fail.symm.trans smaller)
  · rintro ⟨ok, min⟩
    refine ⟨(verified x).mpr ok, ?_⟩
    intro y wins
    exact decide_eq_false (fun lt => lt.2 (min y ((verified y).mp wins) lt.1))


theorem minimal_iff (x : Caps) : x ∈ minima ↔ Minimal x :=
  minima_spec feasible feasible_exact x

def keyOnly     : Caps := ⟨false, false, false, false, false, true⟩
def savedQuiet  : Caps := ⟨false, true,  true,  false, true,  false⟩
def savedFence  : Caps := ⟨false, true,  true,  true,  false, false⟩
def readQuiet   : Caps := ⟨true,  false, false, false, true,  false⟩
def readFence   : Caps := ⟨true,  false, false, true,  false, false⟩

theorem counts_exact : space.length = 64 ∧ (space.filter feasible).length = 47 := by
  exact ⟨rfl, rfl⟩

/- 계산한 목록 자체의 등식이다. 목록의 의미는 minimal_iff에서 별도로 증명했다. -/
set_option maxHeartbeats 4000000 in
theorem frontier_exact :
    minima = [keyOnly, savedQuiet, savedFence, readQuiet, readFence] := by rfl

end Tradeoffs
