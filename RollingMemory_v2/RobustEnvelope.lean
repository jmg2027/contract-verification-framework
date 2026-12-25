import Machines

/-!
# 명목 분포와 임의 분포의 혼합 비율 전체

x : y를 각각 명목 질량과 교체 질량의 비로 둔다. x+y가 양수이면
score / (100 * (x+y))가 최악 기대비용이다. 나눗셈 없이 정수로 비교한다.
-/

set_option autoImplicit false
namespace Retry

def score (x y : Nat) (v : Hint → Nat) := mean100 v * x + (100 * peak v) * y

def blend (x y : Nat) (v : Hint → Nat) : List Hint → Nat
  | [] => 0
  | i :: tail => blend x y v tail + (mean100 v * x + (100 * v i) * y)

theorem score_exact (x y : Nat) (v : Hint → Nat) (bound : Nat) :
    (∀ hs : List Hint, hs ≠ [] → blend x y v hs ≤ hs.length * bound)
    ↔ score x y v ≤ bound := by
  constructor
  · intro holds
    obtain ⟨i, hi⟩ := peak_attained v
    have h := holds [i] (by intro h; cases h)
    change 0 + (mean100 v * x + 100 * v i * y) ≤ 1 * bound at h
    rw [Nat.zero_add, hi, Nat.one_mul] at h
    exact h
  · intro le hs _
    suffices h : ∀ xs, blend x y v xs ≤ xs.length * bound from h hs
    intro xs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih =>
      rw [blend, List.length_cons, Nat.succ_mul xs.length]
      have small := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 100 (peak_upper v i))
      exact Nat.add_le_add ih (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) small) le)

def Better (v w : Hint → Nat) : Prop :=
  mean100 v ≤ mean100 w ∧ peak v ≤ peak w

instance (v w : Hint → Nat) : Decidable (Better v w) := by unfold Better; infer_instance

def Covered (k : Nat) (v : Hint → Nat) : Prop :=
  Better (best (meanOpt k)) v ∨ Better (best (riskOpt k)) v

instance (k : Nat) (v : Hint → Nat) : Decidable (Covered k v) := by unfold Covered; infer_instance

private def Check (m : Menu) : Prop :=
  active m = true →
    (slots m ≤ 2 → Covered 0 (best m)) ∧
    (slots m ≤ 4 → Covered 1 (best m)) ∧
    (slots m ≤ 8 → Covered 2 (best m)) ∧
    Covered 3 (best m)

private instance (m : Menu) : Decidable (Check m) := by unfold Check; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem checked (m : Menu) : Check m := certify Check (by rfl) m

private theorem dominated (k : Nat) (m : Menu) (fit : Fits (k+1) m) :
    Covered k (best m) := by
  obtain ⟨one,two,three,four⟩ := checked m fit.1
  cases k with
  | zero => exact one fit.2
  | succ k =>
    cases k with
    | zero => exact two fit.2
    | succ k =>
      cases k with
      | zero => exact three fit.2
      | succ _ => exact four

/-- 모든 유효한 구현은 두 대표 정책 중 하나보다 평균과 최대 비용 모두 작을 수 없다.
    더 강하게, 두 축에서 동시에 그 구현 이하인 대표 정책이 존재한다. -/
theorem envelope (k : Nat) {v : Hint → Nat} (ach : Achieves (k+1) v) :
    Covered k v := by
  obtain ⟨m, fit, point⟩ := project ach
  obtain ⟨i, hi⟩ := peak_attained (best m)
  have pk : peak (best m) ≤ peak v := hi ▸ Nat.le_trans (point i) (peak_upper v i)
  have lift {w} (h : Better w (best m)) : Better w v :=
    ⟨Nat.le_trans h.1 (mean_mono point), Nat.le_trans h.2 pk⟩
  exact Or.imp lift lift (dominated k m fit)

theorem optimal_mixture (k x y : Nat) {v : Hint → Nat} (ach : Achieves (k+1) v) :
    score x y (best (meanOpt k)) ≤ score x y v ∨
    score x y (best (riskOpt k)) ≤ score x y v := by
  have le {w} (h : Better w v) : score x y w ≤ score x y v :=
    Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.2))
  exact Or.imp le le (envelope k ach)

-- 공리 의존성을 남기지 않기 위해 아래 자연수 항등식은 직접 귀납한다.
private theorem distributive (a b c : Nat) : (a+b)*c = a*c + b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih, ← Nat.add_assoc, Nat.add_right_comm (a*c) (b*c) a, Nat.add_assoc (a*c+a)]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem cancel {a b c : Nat} : a+b ≤ a+c ↔ b ≤ c := by
  refine ⟨?_, fun h => Nat.add_le_add_left h a⟩
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact id
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact fun h => ih (Nat.le_of_succ_le_succ h)

private theorem cross (m p d k x y : Nat) (hd : 0 < d) :
    (m+d)*x + p*y ≤ m*x + (p+d*k)*y ↔ x ≤ k*y := by
  rw [distributive m, distributive p, Nat.add_right_comm (m*x), Nat.add_assoc, assoc d k]
  refine cancel.trans (cancel.trans ?_)
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hd, Nat.mul_le_mul_left d⟩

/-- 1비트에서 범용 경로가 유리하거나 동률인 조건. 교체율 1/6 이상. -/
theorem threshold_one (x y : Nat) :
    score x y (best (riskOpt 0)) ≤ score x y (best (meanOpt 0)) ↔ x ≤ 5*y :=
  cross 260 300 40 5 x y (by decide)

/-- 3비트에서 범용 경로를 남겨두는 편이 유리하거나 동률인 조건. 교체율 1/101 이상. -/
theorem threshold_three (x y : Nat) :
    score x y (best (riskOpt 2)) ≤ score x y (best (meanOpt 2)) ↔ x ≤ 100*y :=
  cross 108 300 2 100 x y (by decide)

end Retry
