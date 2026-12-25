import T2Minimal
set_option autoImplicit false

/-!
공통 갱신이 두 목표 갱신으로 각각 사영되면 두 출력기를 따로 붙여 원래 상한을 보존한다.
이 조건은 충분조건이다. 달성할 비용이 같다는 것만으로 코드 간 사영이 존재할 필요는 없다.
-/
namespace T2
open Delay

variable {E O A C M N : Type}

/-- 사영과 갱신의 순서를 바꾸어도 코드가 같으면 모든 길이의 두 비용이 같다. -/
theorem projected_cost (g : Game E O A) {t : C → O → C} {u : M → O → M}
    {p : C → M} (commute : ∀ i x, p (t i x) = u (p i) x)
    (d : M → A) (c : C) (e : E) (xs : List Bool) :
    mass (play g t (fun i => d (p i))) (c,e) xs = mass (play g u d) (p c,e) xs ∧
    peak (play g t (fun i => d (p i))) (c,e) xs = peak (play g u d) (p c,e) xs := by
  induction xs generalizing c e with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    let left := play g t (fun i => d (p i))
    let right := play g u d
    have fee (x) : left.fee (c,e) a x = right.fee (p c,e) a x :=
      congrArg (fun j => g.fee e (g.signal x) (d j)) (commute c (g.signal x))
    have child (x) :
        mass left (left.next (c,e) a x) xs = mass right (right.next (p c,e) a x) xs ∧
        peak left (left.next (c,e) a x) xs = peak right (right.next (p c,e) a x) xs := by
      have h := ih (t c (g.signal x)) (g.move e (g.signal x))
      rw [commute] at h
      exact h
    change mass left (c,e) (a::xs) = mass right (p c,e) (a::xs) ∧
      peak left (c,e) (a::xs) = peak right (p c,e) (a::xs)
    constructor
    · rw [mass,mass,fee,fee,(child false).1,(child true).1]
    · rw [peak,peak,fee,fee,(child false).2,(child true).2]

/-- 두 출력기와 두 초기 사영을 허용한다. 환경 상태 e는 고정하고 제어기만 바꾼다. -/
theorem common_projection {g : Game E O A} {u : M → O → M} {v : N → O → N}
    {d : M → A} {f : N → A} {r a b : Nat} {m : M} {n : N} {e : E}
    (t : C → O → C) (c : C) (p : C → M) (q : C → N)
    (init₁ : p c = m) (init₂ : q c = n)
    (step₁ : ∀ i x, p (t i x) = u (p i) x) (step₂ : ∀ i x, q (t i x) = v (q i) x)
    (avg : Nominal (play g u d) (m,e) r a) (worst : Worst (play g v f) (n,e) r b) :
    Nominal (play g t (fun i => d (p i))) (c,e) r a ∧
    Worst (play g t (fun i => f (q i))) (c,e) r b := by
  obtain ⟨K,h⟩ := avg
  obtain ⟨L,j⟩ := worst
  refine ⟨⟨K,fun xs => ?_⟩,⟨L,fun xs => ?_⟩⟩
  · rw [(projected_cost g step₁ d c e xs).1,init₁]
    exact h xs
  · rw [(projected_cost g step₂ f c e xs).2,init₂]
    exact j xs

def pairUpdate (u : M → O → M) (v : N → O → N) (s : M × N) (x : O) :=
  (u s.1 x,v s.2 x)

/-- 원래 두 메모리 공간의 곱을 쓸 수 있으면 목표별 상한 두 개를 보존한다. -/
theorem product_caps {g : Game E O A} {u : M → O → M} {v : N → O → N}
    {d : M → A} {f : N → A} {r a b : Nat} {m : M} {n : N} {e : E}
    (avg : Nominal (play g u d) (m,e) r a) (worst : Worst (play g v f) (n,e) r b) :
    Nominal (play g (pairUpdate u v) (fun i => d i.1)) ((m,n),e) r a ∧
    Worst (play g (pairUpdate u v) (fun i => f i.2)) ((m,n),e) r b :=
  common_projection (pairUpdate u v) (m,n) Prod.fst Prod.snd rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) avg worst

/-- 한 비트 제어기의 두 최적 목표를 두 비트 공통 갱신으로 함께 지원한다. -/
theorem binary_product (m n e : Bool) :
    Nominal (play experiment (pairUpdate average robust) (fun i => !i.1)) ((m,n),e) 1 16 ∧
    Worst (play experiment (pairUpdate average robust) (fun i => i.2)) ((m,n),e) 1 36 :=
  product_caps (g := experiment) (u := average) (v := robust) (d := Bool.not) (f := id)
    (average_cert true (m,e)).1 (robust_cert (n,e)).2

-- (true,false)는 갱신 후 나타나지 않는다.
inductive Three where
  | ff | ft | tt

def first : Three → Bool
  | .ff => false
  | .ft => false
  | .tt => true

def second : Three → Bool
  | .ff => false
  | .ft => true
  | .tt => true

def threeUpdate (s : Three) (x : Bool) : Three :=
  if x then (if first s then .ft else .tt) else .ff

theorem binary_three_codes (s : Three) (e : Bool) :
    Nominal (play experiment threeUpdate (fun i => !first i)) (s,e) 1 16 ∧
    Worst (play experiment threeUpdate second) (s,e) 1 36 :=
  common_projection (g := experiment) (u := average) (v := robust) (d := Bool.not) (f := id)
    threeUpdate s first second rfl rfl
    (by intro i x; cases i <;> cases x <;> rfl)
    (by intro i x; cases i <;> cases x <;> rfl)
    (average_cert true (first s,e)).1 (robust_cert (second s,e)).2

/-- 어떤 코드 타입이든 Bool 하나에 손실 없이 들어가면 두 상한을 함께 달성할 수 없다. -/
theorem binary_two_impossible (pack : C → Bool) (read : Bool → C)
    (roundtrip : ∀ c, read (pack c) = c)
    (t : C → Bool → C) (d f : C → Bool) (s : C) (e : Bool) :
    ¬ (Nominal (play experiment t d) (s,e) 1 16 ∧ Worst (play experiment t f) (s,e) 1 36) := by
  rintro ⟨avg,worst⟩
  let u := fun i x => pack (t (read i) x)
  have step (i x) : read (u i x) = t (read i) x := roundtrip _
  obtain ⟨lo,hi⟩ := common_projection u (pack s) read read (roundtrip s) (roundtrip s)
    step step avg worst
  exact no_shared_update u
    ⟨⟨fun i => d (read i),(pack s,e),lo⟩,⟨fun i => f (read i),(pack s,e),hi⟩⟩

end T2
