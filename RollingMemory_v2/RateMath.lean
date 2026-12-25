import Std
set_option autoImplicit false
namespace Delay

private theorem distrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm _ c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem swap (a b c : Nat) : a*b*c = a*c*b := by
  rw [assoc, Nat.mul_comm b c, ← assoc]

private theorem cancel {a b c : Nat} : a+b ≤ a+c ↔ b ≤ c := by
  refine ⟨?_, fun h => Nat.add_le_add_left h a⟩
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact id
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact fun h => ih (Nat.le_of_succ_le_succ h)

theorem rate_bound {g a r n L U m t : Nat} (size : L*r + U < n) (pos : 0 < t)
    (lo : (n*g)*t ≤ m + L*t) (hi : m*r ≤ (n*a + U)*t) : g*r ≤ a := by
  have endBound : (m+L*t)*r ≤ (n*a + (L*r+U))*t := by
    rw [distrib m, swap L, Nat.add_comm (L*r), ← Nat.add_assoc, distrib (n*a+U)]
    exact Nat.add_le_add_right hi _
  have both := Nat.le_trans (Nat.mul_le_mul_right r lo) endBound
  rw [swap _ t r, assoc n g r, Nat.mul_comm _ t, Nat.mul_comm _ t] at both
  have le := Nat.le_of_mul_le_mul_left both pos
  by_cases e : g*r ≤ a
  · exact e
  have contra := Nat.le_trans (Nat.mul_le_mul_left n (Nat.lt_of_not_ge e)) le
  rw [Nat.mul_succ] at contra
  exact (Nat.not_lt_of_ge (cancel.mp contra) size).elim

private theorem diff (m p d x y : Nat) (hd : 0 < d) :
    (m*x + (p+d*3)*y ≤ (m+d)*x + p*y ↔ 3*y ≤ x) ∧
    ((m+d)*x + p*y ≤ m*x + (p+d*3)*y ↔ x ≤ 3*y) := by
  rw [distrib m, distrib p, Nat.add_right_comm (m*x), Nat.add_assoc, assoc d 3]
  constructor
  · exact cancel.trans (cancel.trans ⟨fun h => Nat.le_of_mul_le_mul_left h hd,Nat.mul_le_mul_left d⟩)
  · exact cancel.trans (cancel.trans ⟨fun h => Nat.le_of_mul_le_mul_left h hd,Nat.mul_le_mul_left d⟩)

theorem threshold (x y : Nat) :
    (7*x + 15*y ≤ 9*x + 9*y ↔ 3*y ≤ x) ∧ (9*x + 9*y ≤ 7*x + 15*y ↔ x ≤ 3*y) ∧
    (7*x+15*y ≤ 8*x+12*y ↔ 3*y ≤ x) ∧ (9*x+9*y ≤ 8*x+12*y ↔ x ≤ 3*y) :=
  ⟨(diff 7 9 2 x y (by decide)).1,(diff 7 9 2 x y (by decide)).2,
    (diff 7 12 1 x y (by decide)).1,(diff 8 9 1 x y (by decide)).2⟩

theorem tradeoff {g w : Nat} (h : (g=7 ∧ w=15) ∨ (g=8 ∧ w=12) ∨ (g=9 ∧ w=9)) (x y : Nat) :
    (3*y ≤ x → 7*x + 15*y ≤ g*x + w*y) ∧ (x ≤ 3*y → 9*x + 9*y ≤ g*x + w*y) := by
  obtain ⟨a,b,c,d⟩ := threshold x y
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨fun _ => Nat.le_refl _,b.mpr⟩
  · exact ⟨c.mpr,d.mpr⟩
  · exact ⟨a.mpr,fun _ => Nat.le_refl _⟩

end Delay
