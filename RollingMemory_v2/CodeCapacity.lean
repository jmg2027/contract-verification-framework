import Std

set_option autoImplicit false
namespace CodeCapacity

def has (xs : List Nat) (a : Nat) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if a = x then true else has rest a

theorem has_iff (xs : List Nat) (a : Nat) : has xs a = true ↔ a ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | cons x xs ih =>
    by_cases eq : a = x
    · subst x
      rw [has, if_pos rfl]
      exact ⟨fun _ => .head xs, fun _ => rfl⟩
    rw [has, if_neg eq]
    constructor
    · exact fun h => .tail x (ih.mp h)
    · intro h
      cases h with
      | head => exact (eq rfl).elim
      | tail _ mem => exact ih.mpr mem

def bit (v : Bool) : Nat := if v then 1 else 0

/-- 표에 나타나는 0 이상 n 미만의 명령 번호를 중복 없이 센다. -/
def count (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count xs n + bit (has xs n)

private theorem outside (xs : List Nat) (a n : Nat) (ge : n ≤ a) :
    count (a :: xs) n = count xs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [count, count, has, if_neg (Nat.ne_of_lt ge), ih (Nat.le_of_succ_le ge)]

-- 한 칸을 추가하면 명령 번호 a에 해당하는 항만 증가할 수 있다.
private theorem cons_le (xs : List Nat) (a n : Nat) :
    count (a :: xs) n ≤ count xs n + 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [count, count, has]
    by_cases eq : i = a
    · subst a
      rw [if_pos rfl, outside xs i i (Nat.le_refl i)]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    rw [if_neg eq, Nat.add_right_comm (count xs i) (bit _) 1]
    exact Nat.add_le_add_right ih _

/-- 서로 다른 명령 수는 물리적 디코더 표의 길이를 넘지 않는다. -/
theorem capacity (xs : List Nat) (n : Nat) : count xs n ≤ xs.length := by
  induction xs with
  | nil =>
    induction n with
    | zero => exact Nat.le_refl 0
    | succ i ih => exact ih
  | cons a xs ih => exact Nat.le_trans (cons_le xs a n) (Nat.succ_le_succ ih)

end CodeCapacity
