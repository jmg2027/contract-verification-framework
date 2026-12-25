import T1Stochastic
set_option autoImplicit false

namespace RandomMoore
open Values Delay
variable {I R : Type} [Values R]

/-- 비음수 크기의 반분과 순서. 아르키메데스 조건은 양의 크기를 무한소와 구분한다. -/
class Size (R : Type) [Values R] where
  half : R → R
  double (x : R) : half x + half x = x
  cancel {x y : R} : x+x = y+y → x = y
  antisymm {x y : R} : x ≤ y → y ≤ x → x = y
  arch {x : R} : ¬ x ≤ num 0 → ∀ y : R, ∃ n, y ≤ copies x n
  pos : ¬ (num 1 : R) ≤ num 0
  total (x y : R) : x ≤ y ∨ y ≤ x

open Size
variable [Size R]

private theorem halves (x y : R) : half (x+y) = half x + half y := by
  apply cancel
  rw [double,swap4,double,double]

private theorem half_le {x y : R} (h : x ≤ y) : half x ≤ half y := by
  apply twice
  rw [double,double]
  exact h

private theorem sameHalf (x : R) : half (x+x) = x := cancel (double _)

private theorem halfZero : half (num 0 : R) = num 0 := by
  have h := sameHalf (num 0 : R)
  rw [zero] at h
  exact h

namespace Predictor
variable (p : Predictor I R)

/-- 지지집합에 한정한 기댓값의 엄격 단조성. 질량 0인 표는 표본형에서 제외한다. -/
def FullSupport (p : Predictor I R) : Prop :=
  (∀ f g : I → R, (∀ i, f i ≤ g i) → p.law.E g ≤ p.law.E f → ∀ i, g i ≤ f i) ∧
  (∀ f : I → Nat, (∃ i, 0 < f i) ∨ ∀ i, ¬0 < f i)

/-- 입력 두 갈래의 균등 평균과 새 제어기 난수를 반영한 실제 한 요청의 가격. -/
def first (i z : Bool) := p.law.E fun t => num (6 * (
  cost z (p.out t (p.upd t i false)) + cost z (p.out t (p.upd t i true))))

def joint (f : Bool → Bool → R) (i : Bool) :=
  p.law.E fun t => f (p.upd t i false) false + f (p.upd t i true) true

/-- 실제 요청 수 n에 대한 누적 기댓값의 12배. z는 직전 입력이며 제어기에 노출되지 않는다. -/
def full : Nat → Bool → Bool → R
  | 0, _, _ => num 0
  | n+1, i, z => p.first i z + half (p.joint (full n) i)

/-- 최초 한 요청을 제외한 창. 현재 x에 따른 비용은 다음 요청에서 부과된다. -/
def future : Nat → Bool → R
  | 0, _ => num 0
  | n+1, i => p.pay i + half (p.move (future n) i)

omit [Size R] in
private theorem jointFirst (i : Bool) : p.joint p.first i = p.pay i + p.pay i := by
  unfold joint first pay
  rw [← p.law.lin]
  apply p.law.eq; intro u
  rw [← p.law.lin,← p.law.lin]
  apply p.law.eq; intro v
  rw [← nadd,← nadd]
  unfold trials
  dsimp only
  rw [← Nat.mul_add 6, ← Nat.add_assoc _ (cost true _) (cost true _)]
  generalize cost false _ = a
  generalize cost false _ = b
  generalize cost true _ = c
  generalize cost true _ = d
  rw [← Nat.mul_add 3,← Nat.mul_add 3,← Nat.mul_add 3]
  rw [Nat.mul_comm 6, Nat.mul_comm 3]
  have dble (k : Nat) : k*6 = k*3+k*3 := Nat.mul_add k 3 3
  rw [dble]

theorem full_shift (n : Nat) (i z : Bool) :
    p.full (n+1) i z = p.first i z + p.future n i := by
  induction n generalizing i z with
  | zero =>
    have h : p.joint (p.full 0) i = num 0 := by
      change p.law.E (fun _ => num 0 + num 0) = num 0
      rw [p.law.fix,zero]
    rw [full,h,halfZero,future]
  | succ n ih =>
    have parts : p.joint (p.full (n+1)) i = p.joint p.first i + p.move (p.future n) i := by
      unfold joint move
      rw [← p.law.lin]
      apply p.law.eq; intro t
      rw [ih,ih,swap4]
    rw [full,parts,p.jointFirst,halves,sameHalf,future]

private theorem scaleHalf (x : R) : p.scale (half x) = half (p.scale x) := by
  apply cancel
  rw [← p.scale_add,double,double]

/-- Bellman 부등식의 망원합. 기억이 어느 비트에서 시작해도 같은 상수 72가 적용된다. -/
theorem amortized (n : Nat) (i : Bool) :
    p.scale (num (n*28)) + (p.bias i + p.bias i) ≤ p.scale (p.future n i) + num 72 := by
  induction n generalizing i with
  | zero =>
    rw [Nat.zero_mul,future]
    exact addLe (refl _) (p.bias_bound i)
  | succ n ih =>
    have step := p.move_mono
      (f := fun j => p.scale (num (n*28)) + (p.bias j + p.bias j))
      (g := fun j => p.scale (p.future n j) + num 72) ih i
    rw [p.move_add (fun _ => p.scale (num (n*28))) (fun j => p.bias j + p.bias j),
        p.move_const,p.move_add p.bias p.bias,
        p.move_add (fun j => p.scale (p.future n j)) (fun _ => num 72),
        p.move_const,← p.exchange] at step
    have reduced := half_le step
    rw [halves,sameHalf,sameHalf,halves,sameHalf] at reduced
    rw [Nat.succ_mul,nadd,p.scale_add,assoc]
    apply Values.trans (addLe (refl _) (p.local_bound i))
    rw [← assoc,comm (p.scale (num (n*28))),assoc]
    apply Values.trans (addLe (refl _) reduced)
    rw [future,p.scale_add,p.scaleHalf,assoc]
    exact refl _

end Predictor
end RandomMoore
