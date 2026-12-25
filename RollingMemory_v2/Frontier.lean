import Std
set_option autoImplicit false

namespace Frontier

variable {α : Type _}

-- 후보 목록에서 실행 가능하며 더 작은 실행 가능 후보가 없는 원소를 남긴다.
def minima (strict : α → α → Bool) (feasible : α → Bool) (space : List α) : List α :=
  space.filter fun x => feasible x && space.all (fun y => !(feasible y && strict y x))

-- 공리 없이 목록의 멤버십을 양방향으로 증명한다.
private theorem filtered (p : α → Bool) (xs : List α) (x : α) :
    x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => nomatch h.1⟩
  | cons a xs ih =>
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha]
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _, ha⟩
        | tail _ ht => exact ⟨.tail _ (ih.mp ht).1, (ih.mp ht).2⟩
      · rintro ⟨h, hp⟩
        cases h with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih.mpr ⟨ht, hp⟩)
    · rw [List.filter_cons_of_neg ha]
      refine ih.trans ⟨fun h => ⟨.tail _ h.1, h.2⟩, ?_⟩
      rintro ⟨h, hp⟩
      cases h with
      | head => exact (ha hp).elim
      | tail _ ht => exact ⟨ht, hp⟩

private theorem both (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem excludes (a b : Bool) : (!(a && b)) = true ↔ (a = true → b = false) := by
  cases a <;> cases b <;> decide

private theorem noneSmaller (p q : α → Bool) (xs : List α) :
    xs.all (fun y => !(p y && q y)) = true ↔ ∀ y, y ∈ xs → p y = true → q y = false := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons a xs ih =>
    refine (both _ _).trans ⟨fun h y hy => ?_, fun h => ?_⟩
    · cases hy with
      | head => exact (excludes _ _).mp h.1
      | tail _ ht => exact ih.mp h.2 _ ht
    · exact ⟨(excludes _ _).mpr (h _ (.head _)), ih.mpr (fun y hy => h y (.tail _ hy))⟩

theorem mem_minima (strict : α → α → Bool) (feasible : α → Bool) (space : List α) (x : α) :
    x ∈ minima strict feasible space ↔ x ∈ space ∧ feasible x = true ∧
      ∀ y, y ∈ space → feasible y = true → strict y x = false := by
  refine (filtered _ _ _).trans (and_congr Iff.rfl ?_)
  exact (both _ _).trans (and_congr Iff.rfl (noneSmaller feasible (fun y => strict y x) space))

-- 모든 원소를 열거했다면 목록 내부의 극소성과 전체 타입에서의 극소성이 일치한다.
theorem mem_minima_exhaustive (strict : α → α → Bool) (feasible : α → Bool) (space : List α)
    (x : α) (exhaustive : ∀ y : α, y ∈ space) :
    x ∈ minima strict feasible space ↔ feasible x = true ∧
      ∀ y, feasible y = true → strict y x = false := by
  refine (mem_minima strict feasible space x).trans ?_
  exact ⟨fun h => ⟨h.2.1, fun y => h.2.2 y (exhaustive y)⟩,
         fun h => ⟨exhaustive x, h.1, fun y _ => h.2 y⟩⟩

end Frontier
