import Std

/-!
# 반복 전이의 누적 비용

d는 각 단계의 고정 입력이고 x는 해당 단계의 가변 비트다. 명목 비용은
동일 확률의 두 가지 x를 모두 합산하고, 최악 비용은 매번 더 비싼 가지를 고른다.
비용의 단위는 사용자가 정하며 자연수만으로 계산한다.
-/
set_option autoImplicit false
namespace Delay

structure Kernel (S : Type) where
  next : S → Bool → Bool → S
  fee : S → Bool → Bool → Nat

variable {S : Type}

/-- 고정 입력 목록은 시간 순서다. 2의 길이 승으로 나누면 명목 기대 누적 비용이다. -/
def mass (k : Kernel S) (s : S) : List Bool → Nat
  | [] => 0
  | d :: ds =>
    (k.fee s d false + k.fee s d true) * 2^ds.length +
      (mass k (k.next s d false) ds + mass k (k.next s d true) ds)

def peak (k : Kernel S) (s : S) : List Bool → Nat
  | [] => 0
  | d :: ds =>
    max (k.fee s d false + peak k (k.next s d false) ds)
        (k.fee s d true + peak k (k.next s d true) ds)

/-- h와 j는 각각 명목 비용과 최악 비용에 대한 잠재함수다. -/
def Lower (k : Kernel S) (g w : Nat) (h j : S → Nat) : Prop :=
  ∀ s d, (2 * (g + h s) ≤ (k.fee s d false + k.fee s d true) +
      (h (k.next s d false) + h (k.next s d true))) ∧
    (∃ x, w + j s ≤ k.fee s d x + j (k.next s d x))

def Upper (k : Kernel S) (g w : Nat) (h j : S → Nat) : Prop :=
  ∀ s d, ((k.fee s d false + k.fee s d true) +
      (h (k.next s d false) + h (k.next s d true)) ≤ 2 * (g + h s)) ∧
    (∀ x, k.fee s d x + j (k.next s d x) ≤ w + j s)

-- 자연수 계산을 그대로 유지해 별도의 공리에 의존하지 않는다.
private theorem distrib (a b t : Nat) : (a+b)*t = a*t+b*t := by
  rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t a, Nat.mul_comm t b]

private theorem double (a t : Nat) : a*(t*2) = a*t + a*t := by
  rw [Nat.mul_two, Nat.mul_add]

private theorem branch (n g r t : Nat) :
    (n.succ*g + r)*(t*2) = (2*(g+r) + (n*g + n*g))*t := by
  rw [Nat.succ_mul, Nat.add_assoc, double, Nat.two_mul, Nat.add_comm (g+r + (g+r)),
      Nat.add_add_add_comm (n*g) (n*g) (g+r) (g+r), distrib (n*g+(g+r))]

private theorem unfoldBranch (f a b v t : Nat) :
    (f + (a + b) + (v + v))*t = f*t + ((v+a)*t + (v+b)*t) := by
  rw [Nat.add_assoc, Nat.add_comm (a+b), Nat.add_add_add_comm v v a b,
      distrib f, distrib (v+a)]

private theorem bothBranches (fee p q B t : Nat) :
    fee + ((p+B*t) + (q+B*t)) = fee + (p+q) + B*(t*2) := by
  rw [Nat.add_add_add_comm p _ q, double, Nat.add_assoc fee (p+q)]

private theorem maxLeft (p q : Nat) : p ≤ max p q := by
  rw [Nat.max_def]
  split
  · exact ‹p ≤ q›
  · exact Nat.le_refl _

private theorem maxRight (p q : Nat) : q ≤ max p q := by
  rw [Nat.max_def]
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge ‹¬p ≤ q›

private theorem maxUpper {p q u : Nat} (a : p ≤ u) (b : q ≤ u) : max p q ≤ u := by
  rw [Nat.max_def]
  split
  · exact b
  · exact a

variable {k : Kernel S} {g w B : Nat} {h j : S → Nat}

/-- 매 단계 하한의 오차를 마지막 잠재함수의 최대치 B 한 번으로 제한한다. -/
theorem lower_bound (step : Lower k g w h j) (bound : ∀ s, h s ≤ B ∧ j s ≤ B)
    (s : S) (ds : List Bool) :
    (ds.length*g) * 2^ds.length ≤ mass k s ds + B * 2^ds.length ∧
    ds.length*w ≤ peak k s ds + B := by
  suffices stronger : (ds.length*g + h s) * 2^ds.length ≤ mass k s ds + B * 2^ds.length ∧
      ds.length*w + j s ≤ peak k s ds + B from
    ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) stronger.1,
     Nat.le_trans (Nat.le_add_right _ _) stronger.2⟩
  induction ds generalizing s with
  | nil =>
    rw [mass, peak, List.length_nil, Nat.pow_zero, Nat.zero_mul, Nat.zero_mul,
      Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.zero_add, Nat.zero_add]
    exact bound s
  | cons d ds ih =>
    obtain ⟨avg, x, worst⟩ := step s d
    rw [mass, peak, List.length_cons, Nat.pow_succ, branch]
    constructor
    · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right avg _))
      rw [unfoldBranch, ← bothBranches]
      exact Nat.add_le_add_left
        (Nat.add_le_add (ih (k.next s d false)).1 (ih (k.next s d true)).1) _
    · rw [Nat.succ_mul, Nat.add_assoc]
      apply Nat.le_trans (Nat.add_le_add_left worst _)
      rw [Nat.add_left_comm]
      apply Nat.le_trans (Nat.add_le_add_left (ih (k.next s d x)).2 _)
      rw [← Nat.add_assoc]
      apply Nat.add_le_add_right
      cases x
      · exact maxLeft _ _
      · exact maxRight _ _

/-- 모든 길이, 모든 시작 상태와 고정 입력열에 대한 누적 비용의 상한. -/
theorem upper_bound (step : Upper k g w h j) (bound : ∀ s, h s ≤ B ∧ j s ≤ B)
    (s : S) (ds : List Bool) :
    mass k s ds ≤ (ds.length*g + B) * 2^ds.length ∧
    peak k s ds ≤ ds.length*w + B := by
  suffices stronger : mass k s ds ≤ (ds.length*g + h s) * 2^ds.length ∧
      peak k s ds ≤ ds.length*w + j s from
    ⟨Nat.le_trans stronger.1 (Nat.mul_le_mul_right _ (Nat.add_le_add_left (bound s).1 _)),
     Nat.le_trans stronger.2 (Nat.add_le_add_left (bound s).2 _)⟩
  induction ds generalizing s with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons d ds ih =>
    obtain ⟨avg, worst⟩ := step s d
    rw [mass, peak, List.length_cons, Nat.pow_succ, branch]
    constructor
    · refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.add_le_add_right avg _))
      rw [unfoldBranch]
      exact Nat.add_le_add_left
        (Nat.add_le_add (ih (k.next s d false)).1 (ih (k.next s d true)).1) _
    · have each (x) : k.fee s d x + peak k (k.next s d x) ds ≤
          ds.length.succ*w + j s := by
        rw [Nat.succ_mul, Nat.add_assoc]
        apply Nat.le_trans (Nat.add_le_add_left (ih (k.next s d x)).2 _)
        rw [Nat.add_left_comm]
        exact Nat.add_le_add_left (worst x) _
      exact maxUpper (each false) (each true)


/-- 두 목록의 앞에서부터 같은 길이만큼 진행한 실제 비용.
아래 정리에서는 길이가 같은 두 목록을 사용한다. -/
def pathCost (kernel : Kernel S) (s : S) : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | d :: ds, x :: xs => kernel.fee s d x + pathCost kernel (kernel.next s d x) ds xs

theorem path_le_peak (kernel : Kernel S) (s : S) (ds xs : List Bool)
    (len : xs.length = ds.length) : pathCost kernel s ds xs ≤ peak kernel s ds := by
  induction ds generalizing s xs with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [pathCost, peak]
      apply Nat.le_trans (Nat.add_le_add_left (ih (kernel.next s d x) xs (Nat.succ.inj len)) _)
      cases x
      · exact maxLeft _ _
      · exact maxRight _ _

/-- 한 단계씩 불리한 분기를 선택해 계산한 값은 한 입력열 전체에서 실제로 달성된다. -/
theorem peak_attained (kernel : Kernel S) (s : S) (ds : List Bool) :
    ∃ xs : List Bool, xs.length = ds.length ∧ pathCost kernel s ds xs = peak kernel s ds := by
  induction ds generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    by_cases cheaper : kernel.fee s d false + peak kernel (kernel.next s d false) ds ≤
        kernel.fee s d true + peak kernel (kernel.next s d true) ds
    · obtain ⟨xs, len, eq⟩ := ih (kernel.next s d true)
      refine ⟨true :: xs, congrArg Nat.succ len, ?_⟩
      rw [pathCost, eq, peak, Nat.max_def, if_pos cheaper]
    · obtain ⟨xs, len, eq⟩ := ih (kernel.next s d false)
      refine ⟨false :: xs, congrArg Nat.succ len, ?_⟩
      rw [pathCost, eq, peak, Nat.max_def, if_neg cheaper]

end Delay
