import StreamResults
set_option autoImplicit false

/-!
2비트 Moore 제어기의 세 파레토 비용 쌍을 3배 단위로 비교합니다.
x와 y는 각각 명목 비용과 최악 비용의 가중치입니다.
-/
namespace T1Line
open Delay

private theorem dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm _ c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem midpoint : 8+8 = 7+9 ∧ 12+12 = 15+9 := by decide

theorem linear_midpoint (x y : Nat) :
    2*(8*x + 12*y) = (7*x + 15*y) + (9*x + 9*y) := by
  rw [Nat.two_mul, Nat.add_add_add_comm (8*x), Nat.add_add_add_comm (7*x),
    ← dist 8 8, ← dist 12 12, ← dist 7 9, ← dist 15 9]

theorem never_unique (x y : Nat) :
    7*x + 15*y ≤ 8*x + 12*y ∨ 9*x + 9*y ≤ 8*x + 12*y :=
  Or.imp (threshold x y).2.2.1.mpr (threshold x y).2.2.2.mpr (Nat.le_total (3*y) x)

theorem strict_outside (x y : Nat) :
    (3*y < x → 7*x + 15*y < 8*x + 12*y) ∧ (x < 3*y → 9*x + 9*y < 8*x + 12*y) := by
  constructor
  · intro h
    change 7*x + (12+3)*y < (7+1)*x + 12*y
    rw [dist 12 3, Nat.succ_mul 7 x, ← Nat.add_assoc, Nat.add_right_comm (7*x) x]
    exact Nat.add_lt_add_left h _
  · intro h
    change (8+1)*x + 9*y < 8*x + (9+3)*y
    rw [dist 9 3, Nat.succ_mul 8 x, ← Nat.add_assoc, Nat.add_right_comm (8*x) x]
    exact Nat.add_lt_add_left h _

theorem quarter (y : Nat) :
    7*(3*y) + 15*y = 8*(3*y) + 12*y ∧ 8*(3*y) + 12*y = 9*(3*y) + 9*y := by
  rw [← assoc 7, ← assoc 8, ← assoc 9, ← dist, ← dist, ← dist]
  exact ⟨rfl, rfl⟩

variable {S : Type} {m : Machine S} {r a b : Nat}

/-- W ≤ 4일 때 평균 최저치는 8/3이며 그때의 비용 쌍은 유일합니다. -/
theorem capped_pair (pos : 0 < r) (ok : Correct m) (fit : Fits (S := S) 2)
    (hi : Budget m r a b) (cap : b ≤ 12*r) :
    8*r ≤ a ∧ (a ≤ 8*r → a = 8*r ∧ b = 12*r) := by
  have low := capped_optimum pos ok fit hi cap
  refine ⟨low, fun limit => ⟨Nat.le_antisymm limit low, Nat.le_antisymm cap ?_⟩⟩
  obtain ⟨g,w,front,_,lg,lw⟩ := two_pareto ok fit hi
  rcases front with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 12 ≤ 15)) lw
  · exact lw
  · exact (Nat.not_lt_of_ge (Nat.le_trans lg limit)
      (Nat.mul_lt_mul_of_pos_right (by decide : 8 < 9) pos)).elim

-- a/(3r), b/(3r)가 실제 비용이면 다음 정수는 9r²(24μ + W²)입니다.
def score (r a b : Nat) := 72*a*r + b*b

theorem hedge_attains : Correct (tiny hedge) ∧ Fits (S := Bool × Bool) 2 ∧
    Budget (tiny hedge) 1 8 12 ∧ score 1 8 12 = 720 :=
  ⟨fun _ _ _ => rfl, two_fits, hedge_budget, rfl⟩

private theorem scales (r a b : Nat) : score r (a*r) (b*r) = score 1 a b * r * r := by
  unfold score
  rw [Nat.mul_one, dist, dist, ← assoc 72 a r, ← assoc (b*r) b r,
    assoc b r b, Nat.mul_comm r b, ← assoc b b r]

private theorem strictly {x y : Nat} (pos : 0 < r) (left : x ≤ a) (right : y ≤ b)
    (change : x < a ∨ y < b) : score r x y < score r a b := by
  rcases change with h | h
  · exact Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 72)) pos)
      (Nat.mul_le_mul right right)
  · have square : y*y < b*b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y right)
      (Nat.mul_lt_mul_of_pos_left h (Nat.lt_of_le_of_lt (Nat.zero_le y) h))
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 72 left)) square

/-- 상한 분모는 임의의 양의 정수입니다. 등호 조건은 구현의 동일성을 요구하지 않습니다. -/
theorem nonlinear_optimum (pos : 0 < r) (ok : Correct m) (fit : Fits (S := S) 2)
    (hi : Budget m r a b) :
    720*r*r ≤ score r a b ∧ (score r a b = 720*r*r ↔ a = 8*r ∧ b = 12*r) := by
  obtain ⟨g,w,front,_,lg,lw⟩ := two_pareto ok fit hi
  have base : 720 ≤ score 1 g w ∧ (score 1 g w ≤ 720 → g = 8 ∧ w = 12) := by
    rcases front with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold score <;> decide
  have below : score r (g*r) (w*r) ≤ score r a b :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 72 lg)) (Nat.mul_le_mul lw lw)
  have lower : 720*r*r ≤ score r (g*r) (w*r) := by
    rw [scales]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ base.1)
  refine ⟨Nat.le_trans lower below, ?_, ?_⟩
  · intro eq
    have upper : score r a b ≤ score r (g*r) (w*r) := eq.symm ▸ lower
    have tight : score 1 g w ≤ 720 := by
      by_cases h : score 1 g w ≤ 720
      · exact h
      rw [scales, eq] at below
      exact (Nat.not_lt_of_ge below (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) pos) pos)).elim
    obtain ⟨rfl,rfl⟩ := base.2 tight
    constructor
    · rcases Nat.eq_or_lt_of_le lg with e | h
      · exact e.symm
      · exact (Nat.not_lt_of_ge upper (strictly pos lg lw (Or.inl h))).elim
    · rcases Nat.eq_or_lt_of_le lw with e | h
      · exact e.symm
      · exact (Nat.not_lt_of_ge upper (strictly pos lg lw (Or.inr h))).elim
  · rintro ⟨rfl,rfl⟩
    exact scales r 8 12

end T1Line
