import T3Trade
import StreamCore

/-! 기존 지연 신호 실험의 예측 비트만 살핀다. 기실행 여부용 비트는 별도다. -/
set_option autoImplicit false
namespace T3

abbrev Sample := Bool × Bool × Bool
def oldQ (a : Sample) := a.1
def previous (a : Sample) := a.2.1
def fresh (a : Sample) := a.2.2

-- (갱신 전 홀짝 코드, 직전 신호, 새 신호). 0인 원자는 생략했다.
def trials : List Sample :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,true,false),(true,true,true)]

def weight (a : Sample) : Nat := if oldQ a then 2 else if previous a then 1 else 3

def parity := online Delay.fast.next oldQ fresh

theorem stationary :
    total trials weight = 12 ∧
    (∀ y x, pairMass trials weight previous fresh y x = 3) ∧
    (∀ q y, pairMass trials weight oldQ previous q y =
      pairMass trials weight parity fresh q y) ∧
    (∀ q y x, 2 * total trials (fun a =>
      if oldQ a = q ∧ previous a = y ∧ fresh a = x then weight a else 0) =
        pairMass trials weight oldQ previous q y) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro y x; cases y <;> cases x <;> rfl
  · intro q y; cases q <;> cases y <;> rfl
  · intro q y x; cases q <;> cases y <;> cases x <;> rfl

/-- 이 결합분포에서 어떤 한 비트 갱신기와 두 판독기도 적중 수 합 18을 넘지 못한다. -/
theorem half_trade (u : Bool → Bool → Bool) (d e : Bool → Bool) :
    let z := online u oldQ fresh
    hits trials weight previous z d + hits trials weight fresh z e ≤ 18 := by
  have allBits (q : Bool) : q ∈ [false,true] := by
    cases q
    · exact .head _
    · exact .tail _ (.head _)
  exact write_preserve trials weight previous fresh u oldQ d e [false,true] allBits
    1 3 (by decide) (fun y x => Nat.le_of_eq (stationary.2.1 y x))

/-- 두 판독기의 최적 적중 수를 각각 달성한다. 모든 불 함수에 대해 확인한다. -/
theorem parity_point :
    hits trials weight previous parity Bool.not = 8 ∧
    hits trials weight fresh parity id = 10 ∧
    ∀ f : Bool → Bool, hits trials weight previous parity f ≤ 8 ∧
      hits trials weight fresh parity f ≤ 10 := by
  refine ⟨rfl,rfl,?_⟩
  intro f
  have tab (a b : Bool) :
      hits trials weight previous parity (fun q => if q then b else a) ≤ 8 ∧
      hits trials weight fresh parity (fun q => if q then b else a) ≤ 10 := by
    cases a <;> cases b <;> decide
  let g := fun q : Bool => if q then f true else f false
  have eq (q) : f q = g q := by cases q <;> rfl
  have scores (t : Sample → Bool) : hits trials weight t parity f =
      hits trials weight t parity g := by
    unfold hits
    induction trials with
    | nil => rfl
    | cons a _ ih =>
      rw [total,total,ih]
      exact congrArg (fun v => (if t a = v then weight a else 0) + _) (eq (parity a))
  rw [scores previous, scores fresh]
  exact tab _ _

/-- 새 입력으로 덮어써도 합이 같다. 같은 비용을 다른 비율로 배분할 수 있다. -/
theorem overwrite_point :
    hits trials weight previous fresh id = 6 ∧ hits trials weight fresh fresh id = 12 :=
  ⟨rfl,rfl⟩

/-- 새 입력과 보존할 입력이 같으면 한 코드로 둘 다 정확히 읽을 수 있다. -/
theorem correlated :
    let pairs : List (Bool × Bool) := [(false,false),(true,true)]
    let z := online (fun _ x => x) Prod.fst Prod.snd
    hits pairs (fun _ => 1) Prod.fst z id = 2 ∧
    hits pairs (fun _ => 1) Prod.snd z id = 2 :=
  ⟨rfl,rfl⟩

/-- 한 가지 고정 코드로는 희소한 필수 신호도 무오류로 보존할 수 없다. -/
theorem mandatory_bit :
    (¬∃ (z : Bool → Unit) (d : Unit → Bool), ∀ a, d (z a) = a) ∧
      (∃ (z : Bool → Bool) (d : Bool → Bool), ∀ a, d (z a) = a) := by
  refine ⟨?_,⟨id,id,fun _ => rfl⟩⟩
  rintro ⟨z,d,h⟩
  exact hard_separation id z d h (a := false) (b := true) (by decide) rfl

end T3
