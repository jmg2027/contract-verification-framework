import T2Rates
set_option autoImplicit false

/-!
최소성의 비교 범위입니다. 환경은 자기 상태와 새 관측만으로 변하고, 비용은
현재 환경 상태·관측·행동만 봅니다. 모든 행동이 허용되며 기억 갱신 비용은 없습니다.
관측은 동전의 두 면을 신호로 바꾸어 얻습니다. 신호가 하나라면 두 면이 일치합니다.
-/
namespace T2
open Delay

structure Game (E O A : Type) where
  signal : Bool → O
  move : E → O → E
  fee : E → O → A → Nat

variable {E M O A : Type}

def play (g : Game E O A) (u : M → O → M) (d : M → A) : Kernel (M × E) where
  next s _ x := (u s.1 (g.signal x), g.move s.2 (g.signal x))
  fee s _ x := g.fee s.2 (g.signal x) (d (u s.1 (g.signal x)))

/-- 각자 달성한 어떤 두 상한도 갱신표 한 개와 출력표 두 개로 달성할 수 있습니다. -/
def Shared (g : Game E O A) (s : M × E) : Prop :=
  ∀ u d v f r a b, Nominal (play g u d) s r a → Worst (play g v f) s r b →
    ∃ t l k, Nominal (play g t l) s r a ∧ Worst (play g t k) s r b

private theorem max_mono {a b c d : Nat} (left : a ≤ c) (right : b ≤ d) :
    max a b ≤ max c d := by
  rw [Nat.max_def, Nat.max_def]
  split
  · split
    · exact right
    · exact Nat.le_trans right (Nat.le_of_not_ge ‹¬ c ≤ d›)
  · split
    · exact Nat.le_trans left ‹c ≤ d›
    · exact left

-- 같은 외부 조건에서 각 단계의 비용이 작으면 기대 누적값과 최대 누적값 모두 작습니다.
private theorem transport {g : Game E O A} {u v : M → O → M} {d f : M → A}
    (le : ∀ q i e x, g.fee e x (d (u q x)) ≤ g.fee e x (f (v i x)))
    (s : M × E) (r a : Nat) :
    (Nominal (play g v f) s r a → Nominal (play g u d) s r a) ∧
    (Worst (play g v f) s r a → Worst (play g u d) s r a) := by
  have each (q i : M) (e : E) (xs : List Bool) :
      mass (play g u d) (q,e) xs ≤ mass (play g v f) (i,e) xs ∧
      peak (play g u d) (q,e) xs ≤ peak (play g v f) (i,e) xs := by
    induction xs generalizing q i e with
    | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | cons x xs ih =>
      rw [mass, mass, peak, peak]
      let rest := fun y => ih (u q (g.signal y)) (v i (g.signal y)) (g.move e (g.signal y))
      have fee := fun y => le q i e (g.signal y)
      exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (fee false) (fee true)))
                 (Nat.add_le_add (rest false).1 (rest true).1),
             max_mono (Nat.add_le_add (fee false) (rest false).2)
                 (Nat.add_le_add (fee true) (rest true).2)⟩
  constructor
  · rintro ⟨C, top⟩
    exact ⟨C, fun xs => Nat.le_trans (Nat.mul_le_mul_right _ (each s.1 s.1 s.2 xs).1) (top xs)⟩
  · rintro ⟨C, top⟩
    exact ⟨C, fun xs => Nat.le_trans (Nat.mul_le_mul_right _ (each s.1 s.1 s.2 xs).2) (top xs)⟩

theorem singleton_memory (g : Game E O A) (s : M × E) (one : ∀ x y : M, x = y) :
    Shared g s := by
  intro u d v f r a b lo hi
  refine ⟨u, d, f, lo, (transport ?_ s r b).2 hi⟩
  intro q i e x
  rw [one (u q x) (v i x)]
  exact Nat.le_refl _

theorem singleton_action (g : Game E O A) (s : M × E) (one : ∀ x y : A, x = y) :
    Shared g s := by
  intro u d v f r a b lo hi
  refine ⟨u, d, f, lo, (transport ?_ s r b).2 hi⟩
  intro q i e x
  rw [one (f (u q x)) (f (v i x))]
  exact Nat.le_refl _

/-- 환경 상태가 하나이고 관측과 행동이 각각 이진이면 현 관측별 최선 행동으로 충분합니다. -/
theorem singleton_environment (g : Game E Bool Bool) (s : Bool × E) (one : ∀ x y : E, x = y) :
    Shared g s := by
  let d := fun x => if g.fee s.2 x false ≤ g.fee s.2 x true then false else true
  have cheapest (e : E) (x y : Bool) : g.fee e x (d x) ≤ g.fee e x y := by
    rw [one e s.2]
    unfold d
    split
    · cases y
      · exact Nat.le_refl _
      · assumption
    · cases y
      · exact Nat.le_of_not_ge ‹¬ _ ≤ _›
      · exact Nat.le_refl _
  intro u p v f r a b lo hi
  refine ⟨fun _ x => x, d, d, (transport ?_ s r a).1 lo, (transport ?_ s r b).2 hi⟩
  all_goals exact fun _ _ e x => cheapest e x _

private theorem swap (m t r : Nat) : m*t*r = m*r*t := by
  have assoc (x y z : Nat) : x*y*z = x*(y*z) := by
    induction z with
    | zero => rfl
    | succ z ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]
  rw [assoc, Nat.mul_comm t r, ← assoc]

private theorem same_signal (g : Game E O A) (s : M × E) (eq : g.signal true = g.signal false)
    (u : M → O → M) (d : M → A) (r a : Nat) :
    Nominal (play g u d) s r a ↔ Worst (play g u d) s r a := by
  let k := play g u d
  have identity (t : M × E) (xs : List Bool) : mass k t xs = peak k t xs * 2^xs.length := by
    induction xs generalizing t with
    | nil => rfl
    | cons y xs ih =>
      have nx : k.next t y true = k.next t y false := by dsimp [k, play]; rw [eq]
      have fee : k.fee t y true = k.fee t y false := by dsimp [k, play]; rw [eq]
      have dist (z w t : Nat) : (z+w)*t = z*t+w*t := by
        rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t z, Nat.mul_comm t w]
      rw [mass, peak, nx, fee, ih, Nat.max_def, if_pos (Nat.le_refl _), List.length_cons,
          Nat.pow_succ, Nat.mul_two, Nat.mul_add, dist, dist, Nat.add_add_add_comm]
  constructor
  · rintro ⟨C, top⟩
    refine ⟨C, fun xs => ?_⟩
    have h : mass k s xs * r ≤ (xs.length*a+C) * 2^xs.length := top xs
    rw [identity, swap, Nat.mul_comm _ (2^xs.length), Nat.mul_comm _ (2^xs.length)] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  · rintro ⟨C, top⟩
    refine ⟨C, fun xs => ?_⟩
    change mass k s xs * r ≤ _
    rw [identity, swap]
    exact Nat.mul_le_mul_right _ (top xs)

theorem singleton_observation (g : Game E O A) (s : M × E) (one : ∀ x y : O, x = y) :
    Shared g s := by
  intro u d v f r a b lo hi
  rcases Nat.le_total a b with ab | ba
  · refine ⟨u, d, d, lo, ?_⟩
    obtain ⟨C, cap⟩ := (same_signal g s (one _ _) u d r a).mp lo
    exact ⟨C, fun xs => Nat.le_trans (cap xs) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ab) _)⟩
  · refine ⟨v, f, f, (same_signal g s (one _ _) v f r a).mpr ?_, hi⟩
    obtain ⟨C, cap⟩ := hi
    exact ⟨C, fun xs => Nat.le_trans (cap xs) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ba) _)⟩

def experiment : Game Bool Bool Bool :=
  ⟨id, fun _ x => x, fun p x a => 24 * penalty true p x a⟩

theorem binary_failure (s : Joint) : ¬ Shared experiment s := by
  intro share
  obtain ⟨u,d,f,avg,worst⟩ := share average Bool.not robust id 1 16 36
    (average_cert true s).1 (robust_cert s).2
  exact no_shared_update u ⟨⟨d,s,avg⟩,⟨f,s,worst⟩⟩

end T2
