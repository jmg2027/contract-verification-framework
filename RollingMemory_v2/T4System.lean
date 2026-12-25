import T4Core

/-!
# 독립적으로 고정한 4비트 제어기의 환경 명세

입력 (d,x,f)에서 기실행 여부 d와 부하 신호 x만 관측한다. 실제 부하 w와
부하 전환 여부 f는 보이지 않는다. 기실행 여부는 정확하고 모든 경로가
성공한다. 각 요청은 직전 요청이 끝난 뒤 들어온다.
-/
set_option autoImplicit false
namespace T4.Filter

inductive Q where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7
  deriving DecidableEq

inductive R where
  | low | high | any
  deriving DecidableEq

abbrev Memory := Bool × Q
abbrev Event := Bool × Bool × Bool
abbrev Observation := Bool × Bool
abbrev Action := Bool × R
abbrev State := Bool × Memory

def events : List Event :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem covers (x : Event) : x ∈ events := by
  obtain ⟨d,b,f⟩ := x
  cases d <;> cases b <;> cases f
  all_goals repeat first | exact .head _ | apply List.Mem.tail

-- d는 균등하다. x는 3/4 확률로 참 부하와 같다. 부하 전환은 1/10 또는 2/10이다.
def weight (w : Bool) (e : Event) : Nat :=
  let rise := if w then 2 else 1
  (if e.2.1 = w then 3 else 1) * (if e.2.2 then rise else if w then 8 else 9)

def price4 (w : Bool) (e : Event) (a : Action) : Nat :=
  let base := match a.2 with
    | .low => if w then 20 else 4
    | .high => if w then 4 else 20
    | .any => 10
  base + (if (!w && e.2.2) then 12 else 0)

def total (d seen : Bool) := d.toNat + (!seen).toNat

def env (quarter : Nat) : Plant Bool Event Observation Action where
  init := false
  alphabet := events
  den := 80
  scale := 4*quarter
  observe := fun _ e => (e.1,e.2.1)
  weight := weight
  move := fun w e _ => if e.2.2 then !w else w
  price := fun w e a => price4 w e a * quarter
  legal := fun w e a => decide (total e.1 a.1 = 1 ∧ 4 ≤ price4 w e a ∧ price4 w e a ≤ 32)

end T4.Filter
