import RetryCapacity
import RobustCost

/-!
# 0비트부터 포화까지의 정확한 최적값

미실행으로 확정된 경우에 조건부 비용을 계산한다.
명목 가중치는 60,12,8,6,5,4,3,2이고 합은 100이다.
강건 비용은 80% 명목 분포와 20% 임의 분포의 혼합에 대한 최악의 기대비용이다.
-/
set_option autoImplicit false
namespace Retry

def mean100 (v : Hint → Nat) : Nat :=
  60 * v .a + 12 * v .b + 8 * v .c + 6 * v .d +
  5 * v .e + 4 * v .f + 3 * v .g + 2 * v .h

def risk500 (v : Hint → Nat) : Nat := 4 * mean100 v + 100 * peak v

theorem risk_exact (v : Hint → Nat) (limit : Nat) :
    (∀ xs : List Hint, xs ≠ [] → mixedTotal500 v (mean100 v) xs ≤ xs.length * limit)
      ↔ risk500 v ≤ limit := worst_mean500 v _ _

theorem mean_mono {v w : Hint → Nat} (lower : ∀ i, v i ≤ w i) :
    mean100 v ≤ mean100 w := by
  unfold mean100
  repeat' first | apply Nat.add_le_add | exact Nat.mul_le_mul_left _ (lower _)

theorem risk_mono {v w : Hint → Nat} (lower : ∀ i, v i ≤ w i) :
    risk500 v ≤ risk500 w := by
  obtain ⟨i, eq⟩ := peak_attained v
  have pk : peak v ≤ peak w := eq ▸ Nat.le_trans (lower i) (peak_upper w i)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (mean_mono lower)) (Nat.mul_le_mul_left _ pk)

-- 모든 메뉴를 한 번에 검사할 명제. 4비트 이상은 용량과 무관한 절대 하한을 사용한다.
private def Bounds (m : Menu) : Prop :=
  active m = true →
  2 ≤ slots m ∧ 100 ≤ mean100 (best m) ∧ 500 ≤ risk500 (best m) ∧
  (slots m ≤ 2 → 260 ≤ mean100 (best m) ∧ 1500 ≤ risk500 (best m)) ∧
  (slots m ≤ 4 → 156 ≤ mean100 (best m) ∧ 924 ≤ risk500 (best m)) ∧
  (slots m ≤ 8 → 108 ≤ mean100 (best m) ∧ 740 ≤ risk500 (best m))

private instance (m : Menu) : Decidable (Bounds m) := by unfold Bounds; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem all_bounds (m : Menu) : Bounds m := certify Bounds (by rfl) m

def meanOpt : Nat → Menu
  | 0 => ⟨false,true,false,false,false,false,false,false,false⟩
  | 1 => ⟨true,true,true,false,false,false,false,false,false⟩
  | 2 => ⟨false,true,true,true,true,true,true,true,false⟩
  | _+3 => ⟨false,true,true,true,true,true,true,true,true⟩

def riskOpt : Nat → Menu
  | 0 => ⟨true,false,false,false,false,false,false,false,false⟩
  | 1 => ⟨true,true,true,false,false,false,false,false,false⟩
  | 2 => ⟨true,true,true,true,true,true,true,false,false⟩
  | _+3 => ⟨false,true,true,true,true,true,true,true,true⟩

/-- k는 필수 1비트에 추가한 비트 수다. -/
theorem winners_fit (k : Nat) :
    Fits (k+1) (meanOpt k) ∧ Fits (k+1) (riskOpt k) := by
  cases k with
  | zero => exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩
  | succ k =>
    cases k with
    | zero => exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩
    | succ k =>
      cases k with
      | zero => exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩
      | succ k =>
        have four : 4 ≤ k+4 := Nat.add_le_add_right (Nat.zero_le k) 4
        have enough := Nat.le_trans (by decide : 9 ≤ 2^4)
          (Nat.pow_le_pow_right (by decide) four)
        exact ⟨⟨rfl,enough⟩,⟨rfl,enough⟩⟩

theorem zero_impossible (m : Menu) : ¬ Fits 0 m := by
  rintro ⟨live, cap⟩
  exact (by decide : ¬ 2 ≤ 1) (Nat.le_trans ((all_bounds m live).1) cap)

theorem menu_optima (k : Nat) (m : Menu) (fits : Fits (k+1) m) :
    mean100 (best (meanOpt k)) ≤ mean100 (best m) ∧
    risk500 (best (riskOpt k)) ≤ risk500 (best m) := by
  obtain ⟨_, avg, worst, one, two, three⟩ := all_bounds m fits.1
  cases k with
  | zero => exact one fits.2
  | succ k =>
    cases k with
    | zero => exact two fits.2
    | succ k =>
      cases k with
      | zero => exact three fits.2
      | succ _ => exact ⟨avg, worst⟩

end Retry
