import StreamCore

/-!
144개 이진 전이·출력표의 명목 및 최악 비용 하한 후보와 두 잠재함수.
행의 인덱스는 다음 코드 00, 01, 10, 11 과 출력 0, 1이다.
이 자료 자체를 신뢰하지 않는다. Certificates에서 모든 부등식을 다시 증명한다.
-/
set_option autoImplicit false
namespace Delay

abbrev Joint := Bool × Bool

def quad (a b c d : Nat) (s : Joint) :=
  if s.1 then (if s.2 then d else c) else (if s.2 then b else a)

structure Cert where
  g : Nat
  w : Nat
  h : Joint → Nat
  j : Joint → Nat

def table (a b c d : Bool) (u v : Route) : Cert :=
  match a, b, c, d, u, v with
  | false, false, false, false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, false, false, false, .zero  , .one    => ⟨7, 15, quad 0 8 0 8, quad 0 12 0 12⟩
  | false, false, false, false, .zero  , .general => ⟨7, 15, quad 0 8 0 8, quad 0 12 0 12⟩
  | false, false, false, false, .one   , .zero   => ⟨7, 15, quad 8 0 8 0, quad 12 0 12 0⟩
  | false, false, false, false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, false, false, false, .one   , .general => ⟨7, 15, quad 8 0 8 0, quad 12 0 12 0⟩
  | false, false, false, false, .general, .zero   => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, false, false, false, .general, .one    => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, false, false, false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, false, false, true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, false, false, true , .zero  , .one    => ⟨7, 15, quad 0 8 4 4, quad 0 12 0 0⟩
  | false, false, false, true , .zero  , .general => ⟨7, 15, quad 0 8 3 8, quad 6 18 0 6⟩
  | false, false, false, true , .one   , .zero   => ⟨7, 15, quad 8 0 8 8, quad 12 0 12 12⟩
  | false, false, false, true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, false, false, true , .one   , .general => ⟨7, 15, quad 8 0 8 6, quad 12 0 12 0⟩
  | false, false, false, true , .general, .zero   => ⟨9,  9, quad 3 3 0 3, quad 0 0 0 0⟩
  | false, false, false, true , .general, .one    => ⟨9,  9, quad 6 6 6 0, quad 0 0 0 0⟩
  | false, false, false, true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, false, true , false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, false, true , false, .zero  , .one    => ⟨7, 15, quad 0 8 8 8, quad 0 12 12 12⟩
  | false, false, true , false, .zero  , .general => ⟨7, 15, quad 0 8 6 8, quad 0 12 0 12⟩
  | false, false, true , false, .one   , .zero   => ⟨7, 15, quad 8 0 4 4, quad 12 0 0 0⟩
  | false, false, true , false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, false, true , false, .one   , .general => ⟨7, 15, quad 8 0 8 3, quad 18 6 6 0⟩
  | false, false, true , false, .general, .zero   => ⟨9,  9, quad 6 6 0 6, quad 0 0 0 0⟩
  | false, false, true , false, .general, .one    => ⟨9,  9, quad 3 3 3 0, quad 0 0 0 0⟩
  | false, false, true , false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, false, true , true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, false, true , true , .zero  , .one    => ⟨7, 15, quad 0 8 8 0, quad 0 12 12 0⟩
  | false, false, true , true , .zero  , .general => ⟨9,  9, quad 0 12 12 12, quad 0 6 6 6⟩
  | false, false, true , true , .one   , .zero   => ⟨7, 15, quad 8 0 0 8, quad 12 0 0 12⟩
  | false, false, true , true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, false, true , true , .one   , .general => ⟨9,  9, quad 12 0 12 12, quad 6 0 6 6⟩
  | false, false, true , true , .general, .zero   => ⟨9,  9, quad 12 12 0 12, quad 6 6 0 6⟩
  | false, false, true , true , .general, .one    => ⟨9,  9, quad 12 12 12 0, quad 6 6 6 0⟩
  | false, false, true , true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , false, false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, true , false, false, .zero  , .one    => ⟨7, 15, quad 4 4 0 4, quad 12 12 0 12⟩
  | false, true , false, false, .zero  , .general => ⟨8, 12, quad 3 7 0 7, quad 6 9 0 9⟩
  | false, true , false, false, .one   , .zero   => ⟨7, 15, quad 4 4 4 0, quad 12 0 12 0⟩
  | false, true , false, false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, true , false, false, .one   , .general => ⟨7, 15, quad 6 2 6 0, quad 12 0 12 0⟩
  | false, true , false, false, .general, .zero   => ⟨8, 12, quad 0 6 4 4, quad 0 12 9 9⟩
  | false, true , false, false, .general, .one    => ⟨8, 12, quad 2 0 2 2, quad 3 0 0 0⟩
  | false, true , false, false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , false, true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, true , false, true , .zero  , .one    => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , false, true , .zero  , .general => ⟨8, 12, quad 0 4 0 4, quad 0 3 0 3⟩
  | false, true , false, true , .one   , .zero   => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , false, true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, true , false, true , .one   , .general => ⟨7, 15, quad 2 0 2 0, quad 12 0 12 0⟩
  | false, true , false, true , .general, .zero   => ⟨7, 15, quad 0 2 0 2, quad 0 12 0 12⟩
  | false, true , false, true , .general, .one    => ⟨8, 12, quad 4 0 4 0, quad 3 0 3 0⟩
  | false, true , false, true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , true , false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, true , true , false, .zero  , .one    => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , true , false, .zero  , .general => ⟨8, 12, quad 0 4 0 4, quad 6 9 0 9⟩
  | false, true , true , false, .one   , .zero   => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , true , false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, true , true , false, .one   , .general => ⟨7, 15, quad 2 0 2 0, quad 18 6 6 0⟩
  | false, true , true , false, .general, .zero   => ⟨8, 12, quad 0 4 0 4, quad 0 9 6 9⟩
  | false, true , true , false, .general, .one    => ⟨7, 15, quad 2 0 2 0, quad 6 0 18 6⟩
  | false, true , true , false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true , true , true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | false, true , true , true , .zero  , .one    => ⟨7, 15, quad 4 4 8 0, quad 0 0 12 0⟩
  | false, true , true , true , .zero  , .general => ⟨9,  9, quad 0 6 6 6, quad 0 0 0 0⟩
  | false, true , true , true , .one   , .zero   => ⟨7, 15, quad 8 8 0 8, quad 12 12 0 12⟩
  | false, true , true , true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | false, true , true , true , .one   , .general => ⟨9,  9, quad 3 0 3 3, quad 0 0 0 0⟩
  | false, true , true , true , .general, .zero   => ⟨7, 15, quad 6 8 0 8, quad 0 12 0 12⟩
  | false, true , true , true , .general, .one    => ⟨7, 15, quad 8 3 8 0, quad 6 0 18 6⟩
  | false, true , true , true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, false, false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , false, false, false, .zero  , .one    => ⟨7, 15, quad 4 4 0 4, quad 0 12 0 12⟩
  | true , false, false, false, .zero  , .general => ⟨7, 15, quad 2 6 0 6, quad 0 12 0 12⟩
  | true , false, false, false, .one   , .zero   => ⟨7, 15, quad 4 4 4 0, quad 12 12 12 0⟩
  | true , false, false, false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , false, false, false, .one   , .general => ⟨8, 12, quad 7 3 7 0, quad 9 6 9 0⟩
  | true , false, false, false, .general, .zero   => ⟨8, 12, quad 0 2 2 2, quad 0 3 0 0⟩
  | true , false, false, false, .general, .one    => ⟨8, 12, quad 6 0 4 4, quad 12 0 9 9⟩
  | true , false, false, false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, false, true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , false, false, true , .zero  , .one    => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, false, true , .zero  , .general => ⟨7, 15, quad 0 2 0 2, quad 6 18 0 6⟩
  | true , false, false, true , .one   , .zero   => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, false, true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , false, false, true , .one   , .general => ⟨8, 12, quad 4 0 4 0, quad 9 6 9 0⟩
  | true , false, false, true , .general, .zero   => ⟨7, 15, quad 0 2 0 2, quad 0 6 6 18⟩
  | true , false, false, true , .general, .one    => ⟨8, 12, quad 4 0 4 0, quad 9 0 9 6⟩
  | true , false, false, true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, true , false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , false, true , false, .zero  , .one    => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, true , false, .zero  , .general => ⟨7, 15, quad 0 2 0 2, quad 0 12 0 12⟩
  | true , false, true , false, .one   , .zero   => ⟨7, 15, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, true , false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , false, true , false, .one   , .general => ⟨8, 12, quad 4 0 4 0, quad 3 0 3 0⟩
  | true , false, true , false, .general, .zero   => ⟨8, 12, quad 0 4 0 4, quad 0 3 0 3⟩
  | true , false, true , false, .general, .one    => ⟨7, 15, quad 2 0 2 0, quad 12 0 12 0⟩
  | true , false, true , false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , false, true , true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , false, true , true , .zero  , .one    => ⟨7, 15, quad 8 8 8 0, quad 12 12 12 0⟩
  | true , false, true , true , .zero  , .general => ⟨9,  9, quad 0 3 3 3, quad 0 0 0 0⟩
  | true , false, true , true , .one   , .zero   => ⟨7, 15, quad 4 4 0 8, quad 0 0 0 12⟩
  | true , false, true , true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , false, true , true , .one   , .general => ⟨9,  9, quad 6 0 6 6, quad 0 0 0 0⟩
  | true , false, true , true , .general, .zero   => ⟨7, 15, quad 3 8 0 8, quad 0 6 6 18⟩
  | true , false, true , true , .general, .one    => ⟨7, 15, quad 8 6 8 0, quad 12 0 12 0⟩
  | true , false, true , true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , false, false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , true , false, false, .zero  , .one    => ⟨7, 15, quad 8 0 0 8, quad 12 0 0 12⟩
  | true , true , false, false, .zero  , .general => ⟨8, 12, quad 5 5 0 8, quad 9 9 0 12⟩
  | true , true , false, false, .one   , .zero   => ⟨7, 15, quad 0 8 8 0, quad 0 12 12 0⟩
  | true , true , false, false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , true , false, false, .one   , .general => ⟨8, 12, quad 5 5 8 0, quad 9 9 12 0⟩
  | true , true , false, false, .general, .zero   => ⟨8, 12, quad 0 8 5 5, quad 0 12 9 9⟩
  | true , true , false, false, .general, .one    => ⟨8, 12, quad 8 0 5 5, quad 12 0 9 9⟩
  | true , true , false, false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , false, true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , true , false, true , .zero  , .one    => ⟨7, 15, quad 4 0 4 4, quad 12 0 12 12⟩
  | true , true , false, true , .zero  , .general => ⟨8, 12, quad 2 2 0 2, quad 0 0 0 3⟩
  | true , true , false, true , .one   , .zero   => ⟨7, 15, quad 0 4 4 4, quad 0 12 0 12⟩
  | true , true , false, true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , true , false, true , .one   , .general => ⟨8, 12, quad 4 4 6 0, quad 9 9 12 0⟩
  | true , true , false, true , .general, .zero   => ⟨7, 15, quad 0 6 2 6, quad 0 12 0 12⟩
  | true , true , false, true , .general, .one    => ⟨8, 12, quad 7 0 7 3, quad 9 0 9 6⟩
  | true , true , false, true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , true , false, .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , true , true , false, .zero  , .one    => ⟨7, 15, quad 4 0 4 4, quad 12 0 12 0⟩
  | true , true , true , false, .zero  , .general => ⟨8, 12, quad 4 4 0 6, quad 9 9 0 12⟩
  | true , true , true , false, .one   , .zero   => ⟨7, 15, quad 0 4 4 4, quad 0 12 12 12⟩
  | true , true , true , false, .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , true , true , false, .one   , .general => ⟨8, 12, quad 2 2 2 0, quad 0 0 3 0⟩
  | true , true , true , false, .general, .zero   => ⟨8, 12, quad 0 7 3 7, quad 0 9 6 9⟩
  | true , true , true , false, .general, .one    => ⟨7, 15, quad 6 0 6 2, quad 12 0 12 0⟩
  | true , true , true , false, .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , true , true , .zero  , .zero   => ⟨9,  9, quad 0 12 0 12, quad 0 6 0 6⟩
  | true , true , true , true , .zero  , .one    => ⟨7, 15, quad 8 0 8 0, quad 12 0 12 0⟩
  | true , true , true , true , .zero  , .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , true , true , .one   , .zero   => ⟨7, 15, quad 0 8 0 8, quad 0 12 0 12⟩
  | true , true , true , true , .one   , .one    => ⟨9,  9, quad 12 0 12 0, quad 6 0 6 0⟩
  | true , true , true , true , .one   , .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩
  | true , true , true , true , .general, .zero   => ⟨7, 15, quad 0 8 0 8, quad 0 12 0 12⟩
  | true , true , true , true , .general, .one    => ⟨7, 15, quad 8 0 8 0, quad 12 0 12 0⟩
  | true , true , true , true , .general, .general => ⟨9,  9, quad 0 0 0 0, quad 0 0 0 0⟩

end Delay
