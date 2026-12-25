import RetryModel
import CodeCapacity

set_option autoImplicit false
namespace Retry
open CodeCapacity

/-- 아홉 개의 독립적인 포함 여부를 모두 열거한다. -/
private def pair (f : Bool → List Menu) : List Menu := f false ++ f true

def menus : List Menu :=
  pair fun x => pair fun a => pair fun b => pair fun c => pair fun d =>
  pair fun e => pair fun f => pair fun g => pair fun h => [⟨x,a,b,c,d,e,f,g,h⟩]

private theorem inPair (f : Bool → List Menu) (b : Bool) (m : Menu)
    (h : m ∈ f b) : m ∈ pair f := by
  cases b with
  | false =>
    have left (xs ys : List Menu) (hx : m ∈ xs) : m ∈ xs ++ ys := by
      induction xs with
      | nil => cases hx
      | cons a xs ih =>
        cases hx with
        | head => exact .head _
        | tail _ mem => exact .tail _ (ih mem)
    exact left _ _ h
  | true =>
    have right (xs : List Menu) : m ∈ xs ++ f true := by
      induction xs with
      | nil => exact h
      | cons a xs ih => exact .tail _ ih
    exact right _

theorem covers (m : Menu) : m ∈ menus := by
  obtain ⟨x,a,b,c,d,e,f,g,h⟩ := m
  unfold menus
  apply inPair _ x
  apply inPair _ a
  apply inPair _ b
  apply inPair _ c
  apply inPair _ d
  apply inPair _ e
  apply inPair _ f
  apply inPair _ g
  exact inPair _ h _ (.head _)

private theorem check_all (f : Menu → Bool) (ms : List Menu)
    (ok : ms.all f = true) (m : Menu) (mem : m ∈ ms) : f m = true := by
  induction ms with
  | nil => cases mem
  | cons a ms ih =>
    change (f a && ms.all f) = true at ok
    cases h : f a with
    | false => rw [h] at ok; cases ok
    | true =>
      rw [h] at ok
      cases mem with
      | head => exact h
      | tail _ ht => exact ih ok ht

theorem certify (P : Menu → Prop) [inst : ∀ m, Decidable (P m)]
    (check : menus.all (fun m => decide (P m)) = true) (m : Menu) : P m :=
  of_decide_eq_true (check_all _ _ check m (covers m))

/-- 실제 디코더 표에서 사용할 수 있는 재시도 행동만 꺼낸다. -/
def readTable (xs : List Nat) : Menu :=
  ⟨has xs 1, has xs 2, has xs 3, has xs 4, has xs 5,
   has xs 6, has xs 7, has xs 8, has xs 9⟩

private theorem toBit (v : Bool) : bit v = v.toNat := by cases v <;> rfl

theorem slot_bound {xs : List Nat} (recorded : 0 ∈ xs) :
    slots (readTable xs) ≤ xs.length := by
  have h := capacity xs 10
  have eq : count xs 10 = slots (readTable xs) := by
    have hz := (has_iff xs 0).mpr recorded
    repeat rw [count]
    rw [hz]
    repeat rw [toBit]
    rfl
  exact eq ▸ h

/-- 고정 길이 코드의 디코더. 같은 명령의 중복과 사용하지 않는 슬롯을 허용한다.
    0이 있어야 기실행 요청에 대해 추가 생성을 피하고, 재시도 경로가 있어야 미실행도 끝난다. -/
def Valid (b : Nat) (xs : List Nat) : Prop :=
  xs.length ≤ 2^b ∧ 0 ∈ xs ∧ active (readTable xs) = true

theorem table_bound {b : Nat} {xs : List Nat} (h : Valid b xs) : Fits b (readTable xs) :=
  ⟨h.2.2, Nat.le_trans (slot_bound h.2.1) h.1⟩

theorem offered_code (xs : List Nat) (a : Nat) :
    Offered (readTable xs) a ↔ a ∈ xs ∧ (a = 1 ∨ ∃ i, a = tag i) := by
  have present (i : Hint) : fast (readTable xs) i = has xs (tag i) := by cases i <;> rfl
  constructor
  · rintro (⟨h,rfl⟩ | ⟨i,h,rfl⟩)
    · exact ⟨(has_iff xs 1).mp h, Or.inl rfl⟩
    · exact ⟨(has_iff xs _).mp ((present i) ▸ h), Or.inr ⟨i,rfl⟩⟩
  · rintro ⟨mem, rfl | ⟨i,rfl⟩⟩
    · exact Or.inl ⟨(has_iff xs _).mpr mem, rfl⟩
    · exact Or.inr ⟨i, (present i).symm ▸ (has_iff xs _).mpr mem, rfl⟩

def pack (m : Menu) : List Nat :=
  0 :: [1,2,3,4,5,6,7,8,9].filter (fun i =>
    match i with
    | 1 => m.general
    | 2 => m.a
    | 3 => m.b
    | 4 => m.c
    | 5 => m.d
    | 6 => m.e
    | 7 => m.f
    | 8 => m.g
    | _ => m.h)

private def RoundTrip (m : Menu) : Prop :=
  (pack m).length = slots m ∧ readTable (pack m) = m

private instance (m : Menu) : Decidable (RoundTrip m) := by unfold RoundTrip; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked (m : Menu) : RoundTrip m := certify RoundTrip (by rfl) m

theorem realizable (b : Nat) (m : Menu) :
    Fits b m ↔ ∃ xs, Valid b xs ∧ readTable xs = m := by
  constructor
  · rintro ⟨activeM, cap⟩
    obtain ⟨len, eq⟩ := checked m
    exact ⟨pack m, ⟨len.symm ▸ cap, .head _, eq.symm ▸ activeM⟩, eq⟩
  · rintro ⟨xs, valid, rfl⟩
    exact table_bound valid

end Retry
