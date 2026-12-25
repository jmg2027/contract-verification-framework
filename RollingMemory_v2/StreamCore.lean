import Std

/-!
연속된 서로 다른 요청. 매번 (기실행 여부 d, 새 경로 신호 x)를 받아
기억을 한 번 갱신한다. 그 뒤에는 저장된 코드만 보고 명령을 낸다.
이번 빠른 경로를 결정하는 값은 한 단계 전의 신호다.
-/
set_option autoImplicit false
namespace Delay

inductive Route where
  | zero | one | general
  deriving DecidableEq, Repr

structure Machine (S : Type) where
  init : S
  step : S → Bool → Bool → S
  status : S → Bool
  read : S → Route

def Valid {S : Type} (m : Machine S) : Prop :=
  ∀ s d x, m.status (m.step s d x) = d

def Fits {S : Type} (b : Nat) : Prop :=
  ∃ xs : List S, xs.length ≤ 2^b ∧ ∀ s : S, s ∈ xs

structure Tiny where
  next : Bool → Bool → Bool
  read : Bool → Route

def Sim {S : Type} (m : Machine S) (d : Bool) (p : Tiny) : Prop :=
  ∃ repr : Bool → S, (∀ i, m.status (repr i) = d) ∧
    (∀ i x, m.step (repr i) d x = repr (p.next i x)) ∧
    (∀ i, m.read (repr i) = p.read i) ∧
    ∀ s, m.status s = d → ∃ i, repr i = s

def cost (x : Bool) : Route → Nat
  | .zero => if x then 5 else 1
  | .one => if x then 1 else 5
  | .general => 3

def loss (p : Tiny) (i prev x : Bool) := cost prev (p.read (p.next i x))

def fast : Tiny := ⟨fun i x => (!i && x), fun i => if i then .zero else .one⟩
def hedge : Tiny := ⟨fast.next, fun i => if i then .zero else .general⟩
def flat : Tiny := ⟨fun _ _ => false, fun _ => .general⟩

end Delay
