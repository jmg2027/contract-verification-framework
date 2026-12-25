import Std

/-!
# 명목 비용과 최악 비용의 혼합

x와 y는 두 비용의 가중치다. 명목 비용 m의 분모 t를 공통 분모로 삼는다.
잠재함수로부터 얻은 공통 오차 한계는 가중치의 합에 비례한다.
-/
set_option autoImplicit false
namespace Delay

private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm _ c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem swap (a b c : Nat) : a*b*c = a*c*b := by
  rw [assoc, Nat.mul_comm b c, ← assoc]

private theorem mix (n g w t x y : Nat) :
    (n*(g*x+w*y))*t = (n*g)*t*x + (n*w)*t*y := by
  rw [Nat.mul_add, ← assoc n g x, ← assoc n w y, dist, swap _ x t, swap _ y t]

private theorem errorMix (u t x y : Nat) :
    (u*(x+y))*t = u*t*x + u*t*y := by
  rw [Nat.mul_add, dist, swap _ x t, swap _ y t]

theorem blend_lo {n g w L t m p : Nat} (h : (n*g)*t ≤ m + L*t) (j : n*w ≤ p + L)
    (x y : Nat) :
    (n*(g*x+w*y))*t ≤ (m*x + (p*t)*y) + (L*(x+y))*t := by
  rw [mix, errorMix, Nat.add_add_add_comm (m*x) (p*t*y) (L*t*x) (L*t*y),
    ← dist m, ← dist (p*t), ← dist p]
  exact Nat.add_le_add (Nat.mul_le_mul_right x h)
    (Nat.mul_le_mul_right y (Nat.mul_le_mul_right t j))

theorem blend_hi {n g w U t m p : Nat} (h : m ≤ (n*g+U)*t) (j : p ≤ n*w+U)
    (x y : Nat) :
    m*x + (p*t)*y ≤ (n*(g*x+w*y)+U*(x+y))*t := by
  rw [dist, mix, errorMix, Nat.add_add_add_comm (n*g*t*x) (n*w*t*y) (U*t*x) (U*t*y),
    ← dist (n*g*t), ← dist (n*w*t), ← dist (n*g), ← dist (n*w)]
  exact Nat.add_le_add (Nat.mul_le_mul_right x h)
    (Nat.mul_le_mul_right y (Nat.mul_le_mul_right t j))

end Delay
