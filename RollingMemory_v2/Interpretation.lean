import MemoryRule

/-!
직전 신호와 보조 비트의 정상분포를 이용해 fast가 작동하는 이유를 해석한다.
장기 최적성 증명은 이 분포나 이 분포로의 수렴을 전제하지 않는다.
-/
set_option autoImplicit false
namespace Delay

/-- (기억, 직전 신호)의 확률 질량을 6배 한다. -/
def weight6 := quad 3 1 0 2

private def sum6 (f : Joint → Nat) :=
  let term (i j : Bool) := weight6 (i,j) * f (i,j)
  term false false + term false true + term true false + term true true

/-- 각 상태에서 새 입력 두 값이 같은 확률로 발생한다. -/
def sum12 (f : Joint → Bool → Nat) := sum6 (fun s => f s false + f s true)

private def after (s : Joint) (x : Bool) := (tinyK fast).next s false x

theorem stationary :
    sum6 (fun _ => 1) = 6 ∧
    ∀ i v : Bool, sum12 (fun s x =>
      if (after s x).1 = i ∧ (after s x).2 = v then 1 else 0) = 2 * weight6 (i,v) := by
  refine ⟨rfl,?_⟩
  intro i v
  cases i <;> cases v <;> rfl

def joint12 (updated previous : Bool) :=
  sum12 (fun s x => if (after s x).1 = updated ∧ s.2 = previous then 1 else 0)

/-- 갱신된 비트가 1이면 직전 신호 0이 3/4, 0이면 직전 신호 1이 5/8이다. -/
theorem posterior :
    joint12 true false = 3 ∧ joint12 true true = 1 ∧
    joint12 false false = 3 ∧ joint12 false true = 5 := by decide

theorem stationary_cost :
    sum12 (fun s x => loss fast s.1 s.2 x) = 28 ∧
    sum12 (fun s x => loss hedge s.1 s.2 x) = 32 ∧
    sum12 (fun s x => loss flat s.1 s.2 x) = 36 := by decide

end Delay
