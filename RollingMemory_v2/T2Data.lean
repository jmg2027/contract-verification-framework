import Std
set_option autoImplicit false

/-!
64가지 갱신·출력표에 대한 하한 후보입니다. 시간순 입력의 직전 비트와 현재 비트가
0→1일 때만 오답 비용을 낮춘 모델과, 모든 오답 비용이 같은 대조군을 함께 검사합니다.
T2Rates에서 각 표와 모든 상태에 대해 국소 부등식을 증명합니다.
-/
namespace T2

abbrev Joint := Bool × Bool

def quad (a b c d : Nat) (s : Joint) : Nat :=
  if s.1 then (if s.2 then d else c) else (if s.2 then b else a)

structure Cert where
  g : Nat
  w : Nat
  h : Joint → Nat
  j : Joint → Nat
  sym : Joint → Nat

-- 갱신표 U(00), U(01), U(10), U(11)과 출력표 D(0), D(1) 순입니다.
def lookup (a b c d l r : Bool) : Cert :=
  match a, b, c, d, l, r with
  | false, false, false, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, false, false, false, false, true => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, false, false, false, true, false => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, false, false, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, false, false, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, false, false, true, false, true => ⟨24, 48, quad 12 60 0 12, quad 24 72 0 24, quad 0 48 0 0⟩
  | false, false, false, true, true, false => ⟨18, 48, quad 36 0 36 36, quad 48 0 48 48, quad 48 0 48 48⟩
  | false, false, false, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, false, true, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, false, true, false, false, true => ⟨24, 48, quad 0 48 48 48, quad 0 48 48 48, quad 0 48 48 48⟩
  | false, false, true, false, true, false => ⟨18, 48, quad 48 12 0 12, quad 72 24 0 0, quad 48 0 0 0⟩
  | false, false, true, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, false, true, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, false, true, true, false, true => ⟨18, 48, quad 0 36 36 0, quad 0 48 48 0, quad 0 48 48 0⟩
  | false, false, true, true, true, false => ⟨18, 48, quad 36 0 0 36, quad 48 0 0 48, quad 48 0 0 48⟩
  | false, false, true, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, true, false, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, true, false, false, false, true => ⟨26, 40, quad 20 32 0 48, quad 32 40 0 48, quad 48 48 0 48⟩
  | false, true, false, false, true, false => ⟨16, 48, quad 16 16 16 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, true, false, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, true, false, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, true, false, true, false, true => ⟨18, 36, quad 0 12 0 12, quad 0 12 0 12, quad 0 0 0 0⟩
  | false, true, false, true, true, false => ⟨24, 48, quad 0 0 0 0, quad 0 0 0 0, quad 0 0 0 0⟩
  | false, true, false, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, true, true, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, true, true, false, false, true => ⟨21, 48, quad 0 12 18 18, quad 0 0 72 24, quad 0 0 0 0⟩
  | false, true, true, false, true, false => ⟨21, 48, quad 18 18 0 12, quad 72 24 0 0, quad 0 0 0 0⟩
  | false, true, true, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | false, true, true, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | false, true, true, true, false, true => ⟨18, 48, quad 0 12 48 12, quad 0 0 72 24, quad 0 0 48 0⟩
  | false, true, true, true, true, false => ⟨24, 48, quad 48 48 0 48, quad 48 48 0 48, quad 48 48 0 48⟩
  | false, true, true, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, false, false, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, false, false, false, false, true => ⟨16, 48, quad 16 16 0 16, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, false, false, false, true, false => ⟨26, 40, quad 20 32 36 0, quad 24 40 32 0, quad 48 48 48 0⟩
  | true, false, false, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, false, false, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, false, false, true, false, true => ⟨21, 48, quad 6 6 0 12, quad 24 72 0 24, quad 0 0 0 0⟩
  | true, false, false, true, true, false => ⟨21, 48, quad 0 12 6 6, quad 0 24 24 72, quad 0 0 0 0⟩
  | true, false, false, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, false, true, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, false, true, false, false, true => ⟨24, 48, quad 0 0 0 0, quad 0 0 0 0, quad 0 0 0 0⟩
  | true, false, true, false, true, false => ⟨18, 36, quad 0 12 0 12, quad 0 12 0 12, quad 0 0 0 0⟩
  | true, false, true, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, false, true, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, false, true, true, false, true => ⟨18, 48, quad 36 36 36 0, quad 48 48 48 0, quad 48 48 48 0⟩
  | true, false, true, true, true, false => ⟨24, 48, quad 0 12 12 60, quad 0 24 24 72, quad 0 0 0 48⟩
  | true, false, true, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, false, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, false, false, false, true => ⟨21, 36, quad 39 3 0 48, quad 36 12 0 48, quad 48 0 0 48⟩
  | true, true, false, false, true, false => ⟨21, 36, quad 0 48 39 3, quad 0 48 36 12, quad 0 48 48 0⟩
  | true, true, false, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, false, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, false, true, false, true => ⟨26, 40, quad 36 0 20 32, quad 32 0 24 40, quad 48 0 48 48⟩
  | true, true, false, true, true, false => ⟨16, 48, quad 0 16 16 16, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, false, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, true, false, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, true, false, false, true => ⟨16, 48, quad 16 0 16 16, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, true, false, true, false => ⟨26, 40, quad 0 48 20 32, quad 0 48 32 40, quad 0 48 48 48⟩
  | true, true, true, false, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, true, true, false, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, true, true, false, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩
  | true, true, true, true, true, false => ⟨24, 48, quad 0 48 0 48, quad 0 48 0 48, quad 0 48 0 48⟩
  | true, true, true, true, true, true => ⟨18, 48, quad 36 0 36 0, quad 48 0 48 0, quad 48 0 48 0⟩

end T2
