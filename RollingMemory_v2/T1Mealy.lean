import JointFrontier
import MemoryRule

/-!
출력 함수가 갱신 전 코드와 이번 입력을 함께 읽습니다.
비용, 이전 신호의 초기값, 이력과 미래 입력의 순서, 확률 모형은 Delay와 같습니다.
기억 예산은 요청 사이에 보존되는 상태에만 부과합니다.
-/
set_option autoImplicit false
namespace Mealy
open Delay

abbrev History := List (Bool × Bool)

structure Controller (S : Type) where
  init : S
  step : S → Bool → Bool → S
  reply : S → Bool → Bool → Bool × Route

variable {S T : Type} {m : Controller S} {p : Delay.Machine T} {r g w b : Nat}

def run (c : Controller S) : History → S
  | [] => c.init
  | (d,x) :: h => c.step (run c h) d x

def Correct (c : Controller S) : Prop :=
  ∀ h d x, (c.reply (run c h) d x).1 = d

def kernel (c : Controller S) : Kernel (S × Bool) where
  next s d x := (c.step s.1 d x, x)
  fee s d x := 3 * cost s.2 (c.reply s.1 d x).2

def start (c : Controller S) (h : History) := (run c h, last h)

def Budget (c : Controller S) (r g w : Nat) : Prop :=
  ∃ C : Nat, ∀ h ds,
    mass (kernel c) (start c h) ds * r ≤ (ds.length*g + C) * 2^ds.length ∧
    peak (kernel c) (start c h) ds * r ≤ ds.length*w + C

theorem exact_effect (ok : Correct m) (h : History) (d x : Bool) :
    let a := m.reply (run m h) d x
    total d a.1 = 1 ∧ 1 ≤ cost (last h) a.2 ∧ cost (last h) a.2 ≤ 5 := by
  have e := (exact_iff d _).mpr (ok h d x)
  exact ⟨Nat.le_antisymm e.1 e.2, cost_range _ _⟩

-- 모든 도달 이력에서 경로가 같으면 임의 길이의 기대 비용과 최대 비용이 모두 같습니다.
def SameRoute (m : Controller S) (p : Delay.Machine T) : Prop :=
  ∀ h d x, (m.reply (run m h) d x).2 = p.read (p.step (Delay.run p h) d x)

theorem same_cost (eq : SameRoute m p) (h : History) (ds : List Bool) :
    mass (kernel m) (start m h) ds = mass (Delay.kernel p) (Delay.start p h) ds ∧
    peak (kernel m) (start m h) ds = peak (Delay.kernel p) (Delay.start p h) ds := by
  induction ds generalizing h with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    have fee (x) : (kernel m).fee (start m h) d x =
        (Delay.kernel p).fee (Delay.start p h) d x :=
      congrArg (fun a => 3*cost (last h) a) (eq h d x)
    have child (x) :
        mass (kernel m) ((kernel m).next (start m h) d x) ds =
          mass (Delay.kernel p) ((Delay.kernel p).next (Delay.start p h) d x) ds ∧
        peak (kernel m) ((kernel m).next (start m h) d x) ds =
          peak (Delay.kernel p) ((Delay.kernel p).next (Delay.start p h) d x) ds :=
      ih ((d,x)::h)
    constructor
    · rw [mass, mass, fee, fee, (child false).1, (child true).1]
    · rw [peak, peak, fee, fee, (child false).2, (child true).2]

private theorem inherit_budget (eq : SameRoute m p) (cap : Delay.Budget p r g w) :
    Budget m r g w := by
  obtain ⟨C, top⟩ := cap
  refine ⟨C, fun h ds => ?_⟩
  rw [(same_cost eq h ds).1, (same_cost eq h ds).2]
  exact top h ds

/-- Moore의 다음 코드를 조합 논리로 계산해, 상태 수를 유지하면서 출력을 재현합니다. -/
def embed (p : Delay.Machine T) : Controller T :=
  ⟨p.init, p.step, fun s d x => (p.status (p.step s d x), p.read (p.step s d x))⟩

theorem preserve_moore (ok : Delay.Correct p) (cap : Delay.Budget p r g w) :
    Correct (embed p) ∧ Budget (embed p) r g w := by
  have states (h : History) : run (embed p) h = Delay.run p h := by
    induction h with
    | nil => rfl
    | cons t h ih => cases t; rw [run, ih]; rfl
  refine ⟨?_, inherit_budget (p := p) ?_ cap⟩
  · intro h d x
    rw [states]; exact ok h d x
  · intro h d x
    rw [states]; rfl

def fallback : Controller Unit := ⟨(), fun _ _ _ => (), fun _ d _ => (d, .general)⟩
def remember : Controller Bool :=
  ⟨false, fun _ _ x => x, fun q d _ => (d, if q then .one else .zero)⟩

theorem fallback_budget : Budget fallback 1 9 9 :=
  inherit_budget (p := single) (fun _ _ _ => rfl) single_budget

theorem remember_route : SameRoute remember shift := by
  intro h d x
  cases h with
  | nil => rfl
  | cons t _ => cases t; rfl

theorem every_request_cost_one (h : History) (d x : Bool) :
    cost (last h) (remember.reply (run remember h) d x).2 = 1 := by
  rw [remember_route h d x]
  exact shift_exact h d x

theorem remember_budget : Budget remember 1 3 3 :=
  inherit_budget remember_route shift_budget

def optimum : Nat → Nat
  | 0 => 9
  | _ + 1 => 3

def Attain (bits t : Nat) : Prop :=
  ∃ (S : Type) (m : Controller S), Fits (S := S) bits ∧ Correct m ∧ Budget m 1 t t

theorem achieve (bits : Nat) : Attain bits (optimum bits) := by
  cases bits with
  | zero =>
    have fit : Fits (S := Unit) 0 := ⟨[()], by decide, fun s => by cases s; exact .head _⟩
    exact ⟨Unit, fallback, fit, fun _ _ _ => rfl, fallback_budget⟩
  | succ n =>
    obtain ⟨xs, len, all⟩ := one_fits
    exact ⟨Bool, remember, ⟨xs, Nat.le_trans len (Nat.pow_le_pow_right (by decide)
      (Nat.succ_pos n)), all⟩, fun _ _ _ => rfl, remember_budget⟩

-- 하한은 동일한 이력과 길이에 대해 두 비용을 동시에 제한합니다.
def Floor (m : Controller S) (t : Nat) : Prop :=
  ∃ (C : Nat) (h : History), ∀ n,
    (n*t)*2^n ≤ mass (kernel m) (start m h) (fixed false n) + C*2^n ∧
    n*t ≤ peak (kernel m) (start m h) (fixed false n) + C

private theorem one_state (fit : Fits (S := S) 0) (s t : S) : s = t := by
  obtain ⟨xs, len, cover⟩ := fit
  cases xs with
  | nil => cases cover s
  | cons a tail =>
    cases tail with
    | cons _ _ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ len)).elim
    | nil =>
      have eq (u : S) : u = a := by
        cases cover u with
        | head => rfl
        | tail _ no => cases no
      exact (eq s).trans (eq t).symm

/-- 0비트에서 d를 false로 고정하면 어떤 출력도 최신 x만 쓰는 두 경로 선택과 같습니다.
동일한 직전 신호에서 시작해 두 비용을 재귀적으로 대조합니다. -/
theorem zero_floor (m : Controller S) (fit : Fits (S := S) 0) : Floor m 9 := by
  let u := (m.reply m.init false false).2
  let v := (m.reply m.init false true).2
  let p := raw u v
  obtain ⟨C, h, d, bound⟩ := raw_floor u v
  have same (s : S) (z : Bool × Bool) (prev : Bool) (n : Nat) :
      mass (kernel m) (s,prev) (fixed false n) = mass (Delay.kernel p) (z,prev) (fixed d n) ∧
      peak (kernel m) (s,prev) (fixed false n) = peak (Delay.kernel p) (z,prev) (fixed d n) := by
    induction n generalizing s z prev with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have fee (x) : (kernel m).fee (s,prev) false x = (Delay.kernel p).fee (z,prev) d x := by
        rw [one_state fit s m.init]
        cases x <;> rfl
      have child (x) :
          mass (kernel m) ((kernel m).next (s,prev) false x) (fixed false n) =
            mass (Delay.kernel p) ((Delay.kernel p).next (z,prev) d x) (fixed d n) ∧
          peak (kernel m) ((kernel m).next (s,prev) false x) (fixed false n) =
            peak (Delay.kernel p) ((Delay.kernel p).next (z,prev) d x) (fixed d n) :=
        ih (m.step s false x) (p.step z d x) x
      constructor
      · rw [fixed, fixed, mass, mass, fee, fee, (child false).1, (child true).1,
            fixed_length, fixed_length]
      · rw [fixed, fixed, peak, peak, fee, fee, (child false).2, (child true).2]
  refine ⟨C, h, fun n => ?_⟩
  have eq := same (run m h) (Delay.run p h) (last h) n
  unfold start
  rw [eq.1, eq.2]
  exact bound n

theorem all_floors (m : Controller S) (fit : Fits (S := S) b) : Floor m (optimum b) := by
  cases b with
  | zero => exact zero_floor m fit
  | succ n =>
    have step : Lower (kernel m) 3 3 (fun _ => 0) (fun _ => 0) := by
      intro s d
      have c (x) : 3 ≤ (kernel m).fee s d x :=
        Nat.mul_le_mul_left 3 (cost_range s.2 (m.reply s.1 d x).2).1
      have pair := Nat.add_le_add (c false) (c true)
      exact ⟨pair, false, c false⟩
    refine ⟨0, [], fun i => ?_⟩
    have lo := lower_bound (B := 0) step (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (start m []) (fixed false i)
    rw [fixed_length] at lo
    exact lo

theorem lower_cost (fit : Fits (S := S) b) (hi : Budget m r g w) :
    optimum b * r ≤ g ∧ optimum b * r ≤ w := by
  obtain ⟨L, h, lo⟩ := all_floors m fit
  obtain ⟨U, cap⟩ := hi
  let n := L*r + U + 1
  have top := cap h (fixed false n)
  rw [fixed_length] at top
  refine ⟨rate_bound (Nat.lt_succ_self _) (Nat.pow_pos (by decide : 0 < 2))
    (lo n).1 top.1, ?_⟩
  apply rate_bound (t := 1) (m := peak (kernel m) (start m h) (fixed false n))
    (Nat.lt_succ_self (L*r + U)) (by decide)
  · rw [Nat.mul_one, Nat.mul_one]; exact (lo n).2
  · rw [Nat.mul_one]; exact top.2

-- 구간 단위 혼합계약만 요구해도 두 하한은 같은 이력과 d열에서 성립합니다.
def Mixed (c : Controller S) (x y r a : Nat) : Prop :=
  ∃ C : Nat, ∀ h ds, (mass (kernel c) (start c h) ds * x +
    (peak (kernel c) (start c h) ds * 2^ds.length) * y) * r ≤
    (ds.length*a + C)*2^ds.length

theorem mixed_lower (x y : Nat) (fit : Fits (S := S) b) (hi : Mixed m x y r g) :
    (optimum b*x + optimum b*y)*r ≤ g := by
  obtain ⟨L, h, lo⟩ := all_floors m fit
  obtain ⟨U, cap⟩ := hi
  let n := L*(x+y)*r + U + 1
  have top := cap h (fixed false n)
  rw [fixed_length] at top
  exact rate_bound (Nat.lt_succ_self _) (Nat.pow_pos (by decide : 0 < 2))
    (blend_lo (lo n).1 (lo n).2 x y) top

theorem mixed_achieve (b x y : Nat) :
    ∃ (T : Type) (c : Controller T), Fits (S := T) b ∧ Correct c ∧
      Mixed c x y 1 (optimum b*x + optimum b*y) := by
  obtain ⟨T, c, fit, ok, C, cap⟩ := achieve b
  refine ⟨T,c,fit,ok,C*(x+y),fun h ds => ?_⟩
  have bnd := cap h ds
  rw [Nat.mul_one, Nat.mul_one] at bnd
  rw [Nat.mul_one]
  exact blend_hi bnd.1 bnd.2 x y

theorem timing_boundary :
    Attain 0 9 ∧ Attain 1 3 ∧ ¬ Delay.Attain 2 3 3 ∧ Delay.Attain 3 3 3 := by
  refine ⟨achieve 0, achieve 1, ?_, (winners 0).2.2.2.2⟩
  rintro ⟨T, c, fit, ok, cap⟩
  obtain ⟨g, w, frontier, _, avg, _⟩ := two_pareto ok fit cap
  rcases frontier with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide : ¬ 7*1 ≤ (3:Nat)) avg
  · exact (by decide : ¬ 8*1 ≤ (3:Nat)) avg
  · exact (by decide : ¬ 9*1 ≤ (3:Nat)) avg

end Mealy
