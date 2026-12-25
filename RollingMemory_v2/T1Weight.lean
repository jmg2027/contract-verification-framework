import T1Horizon
set_option autoImplicit false

namespace T1Line
open RandomMoore RandomMoore.Values
variable {R : Type} [Values R]

private theorem join (v : R) (m n : Nat) : copies v m + copies v n = copies v (m+n) := by
  induction n with
  | zero => exact zero _
  | succ n ih => exact (assoc (copies v m) (copies v n) v).symm.trans (congrArg (fun y => y + v) ih)

def weighted (x y : R) (g w : Nat) := copies x g + copies y w

/-- 정수 가중치를 넘어 임의의 비음수 크기로도 중간점은 단독 최소가 될 수 없다.
    x와 y를 1-α와 α로 잡으면 세 점수는 목적함수의 3배다. -/
theorem all_weights [Size R] (x y : R) :
    weighted x y 8 12 + weighted x y 8 12 = weighted x y 7 15 + weighted x y 9 9 ∧
    (weighted x y 7 15 ≤ weighted x y 8 12 ∨ weighted x y 9 9 ≤ weighted x y 8 12) := by
  have e : weighted x y 8 12 + weighted x y 8 12 =
      weighted x y 7 15 + weighted x y 9 9 := by
    unfold weighted
    rw [swap4,swap4 (copies x 7),join,join,join,join]
  refine ⟨e,?_⟩
  rcases Size.total (weighted x y 7 15) (weighted x y 9 9) with l | r
  · left
    apply twice
    rw [e]
    exact addLe (Values.refl _) l
  · right
    apply twice
    rw [e]
    exact addLe r (Values.refl _)

end T1Line
