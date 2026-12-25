import StreamCore

/-!
한 비트는 효과 상태를 구분하는 데 필요하다. 남은 코드 수의 하한을 얻으려면
각 상태마다 같은 크기의 기억을 할당했다고 가정할 수 없다. 임의의 디코더를
두 그룹으로 나누고, 그중 작은 쪽으로 외부 상태를 고정한다.
-/
set_option autoImplicit false
namespace Delay

variable {S : Type} {m : Machine S}

private def Group (f : S → Bool) (d : Bool) (xs ys : List S) : Prop :=
  (∀ s, s ∈ ys → f s = d) ∧ ∀ s, s ∈ xs → f s = d → s ∈ ys

private theorem keep {f : S → Bool} {d : Bool} {xs ys : List S} {s : S}
    (h : Group f d xs ys) (eq : f s = d) :
    Group f d (s :: xs) (s :: ys) := by
  constructor
  · intro t ht
    cases ht with
    | head => exact eq
    | tail _ ht => exact h.1 _ ht
  · intro t ht hd
    cases ht with
    | head => exact .head _
    | tail _ ht => exact .tail _ (h.2 _ ht hd)

private theorem skip {f : S → Bool} {d : Bool} {xs ys : List S} {s : S}
    (h : Group f d xs ys) (ne : f s ≠ d) :
    Group f d (s :: xs) ys := by
  refine ⟨h.1, ?_⟩
  intro t ht hd
  cases ht with
  | head => exact (ne hd).elim
  | tail _ ht => exact h.2 _ ht hd

private theorem partition (f : S → Bool) (xs : List S) :
    ∃ a b : List S, Group f false xs a ∧ Group f true xs b ∧
      a.length + b.length = xs.length := by
  induction xs with
  | nil =>
    exact ⟨[], [], ⟨(fun _ h => by cases h), fun _ h _ => h⟩,
      ⟨(fun _ h => by cases h), fun _ h _ => h⟩, rfl⟩
  | cons s xs ih =>
    obtain ⟨a,b,ha,hb,len⟩ := ih
    cases e : f s with
    | false =>
      refine ⟨s :: a, b, keep ha e, skip hb (fun h => ?_), ?_⟩
      · rw [e] at h
        cases h
      · rw [List.length_cons, List.length_cons, Nat.succ_add, len]
    | true =>
      refine ⟨a, s :: b, skip ha (fun h => ?_), keep hb e, ?_⟩
      · rw [e] at h
        cases h
      · exact congrArg Nat.succ len

private def Layer (m : Machine S) (d : Bool) (xs : List S) : Prop :=
  (∀ s, s ∈ xs → m.status s = d) ∧ (∀ s, m.status s = d → s ∈ xs)

private theorem small {bits k : Nat} (m : Machine S)
    (fit : Fits (S := S) bits) (cap : 2^bits < (k+1)+(k+1)) :
    ∃ d xs, Layer m d xs ∧ xs.length ≤ k := by
  obtain ⟨xs, len, covers⟩ := fit
  obtain ⟨a,b,ha,hb,sum⟩ := partition m.status xs
  by_cases h : a.length ≤ k
  · exact ⟨false,a,⟨ha.1, fun s hs => ha.2 _ (covers s) hs⟩,h⟩
  refine ⟨true,b,⟨hb.1, fun s hs => hb.2 _ (covers s) hs⟩,?_⟩
  by_cases t : b.length ≤ k
  · exact t
  have ge := Nat.add_le_add (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge t)
  rw [sum] at ge
  exact (Nat.not_lt_of_ge (Nat.le_trans ge len) cap).elim

private theorem nonempty {d : Bool} (ok : Valid m) (h : Layer m d []) : False := by
  cases h.2 _ (ok m.init d false)

/-- 허용된 두 상태가 모두 실제로 한 번의 전이로 생성되므로 0비트는 불가능하다. -/
theorem no_zero (ok : Valid m) (fit : Fits (S := S) 0) : False := by
  obtain ⟨d,xs,h,len⟩ := small (k := 0) m fit (by decide)
  cases xs with
  | nil => exact nonempty ok h
  | cons _ _ => exact Nat.not_succ_le_zero _ len

-- 두 코드가 같은 경우도 허용한다. 메모리 값의 동등성 판정도 선택 공리도 필요 없다.
private theorem simulate {d : Bool} {r : Bool → S} (ok : Valid m)
    (hd : ∀ i, m.status (r i) = d)
    (covers : ∀ s, m.status s = d → ∃ i, r i = s) :
    ∃ p, Sim m d p ∧ ∀ i, p.read i = m.read (r i) := by
  have step (i x : Bool) := covers _ (ok (r i) d x)
  obtain ⟨a,ha⟩ := step false false
  obtain ⟨b,hb⟩ := step false true
  obtain ⟨c,hc⟩ := step true false
  obtain ⟨e,he⟩ := step true true
  let next : Bool → Bool → Bool := fun i x => if i then (if x then e else c)
    else (if x then b else a)
  let p : Tiny := ⟨next, fun i => m.read (r i)⟩
  refine ⟨p, ⟨r,hd,?_,fun _ => rfl,covers⟩,fun _ => rfl⟩
  intro i x
  cases i <;> cases x
  · exact ha.symm
  · exact hb.symm
  · exact hc.symm
  · exact he.symm

private theorem singleton {d : Bool} {s : S} (ok : Valid m) (h : Layer m d [s]) :
    ∃ p, Sim m d p ∧ p.read false = p.read true := by
  have cover (t : S) (ht : m.status t = d) : ∃ _ : Bool, s = t := by
    cases h.2 t ht with
    | head => exact ⟨false,rfl⟩
    | tail _ mem => cases mem
  obtain ⟨p,sim,readEq⟩ := simulate (r := fun _ => s) ok (fun _ => h.1 _ (.head _)) cover
  exact ⟨p,sim,(readEq false).trans (readEq true).symm⟩

/-- 1비트에서는 어떤 고정 효과 상태에 대해 경로 선택이 상수다. -/
theorem slice_one (ok : Valid m) (fit : Fits (S := S) 1) :
    ∃ d p, Sim m d p ∧ p.read false = p.read true := by
  obtain ⟨d,xs,h,len⟩ := small (k := 1) m fit (by decide)
  cases xs with
  | nil => exact (nonempty ok h).elim
  | cons s rest =>
    cases rest with
    | nil => exact ⟨d, singleton ok h⟩
    | cons _ _ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ len)).elim

/-- 2비트에서는 적어도 한 효과 상태의 전체 전이와 출력을 이진 기계로 모사한다.
    디코더가 코드 네 개를 1+3으로 불균등하게 나눈 구현에도 적용된다. -/
theorem slice_two (ok : Valid m) (fit : Fits (S := S) 2) : ∃ d p, Sim m d p := by
  obtain ⟨d,xs,h,len⟩ := small (k := 2) m fit (by decide)
  cases xs with
  | nil => exact (nonempty ok h).elim
  | cons s rest =>
    cases rest with
    | nil =>
      obtain ⟨p,sim,_⟩ := singleton ok h
      exact ⟨d,p,sim⟩
    | cons t tail =>
      cases tail with
      | cons _ _ =>
        exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ len))).elim
      | nil =>
        let r : Bool → S := fun i => if i then t else s
        have hd (i : Bool) : m.status (r i) = d := by
          cases i
          · exact h.1 _ (.head _)
          · exact h.1 _ (.tail _ (.head _))
        have cover (y : S) (hy : m.status y = d) : ∃ i, r i = y := by
          cases h.2 y hy with
          | head => exact ⟨false,rfl⟩
          | tail _ mem =>
            cases mem with
            | head => exact ⟨true,rfl⟩
            | tail _ no => cases no
        obtain ⟨p,sim,_⟩ := simulate ok hd cover
        exact ⟨d,p,sim⟩

end Delay
