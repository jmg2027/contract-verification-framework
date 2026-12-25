import Std

/-!
# 추가 관측이 있는 복구 실험

과거에 실행 여부와 미실행 시 최단 경로 신호를 한 번 관측한다. 이후 원 요청은
도착하지 않으며 결정 시 재조회나 별도 기억은 없다. 저장한 단일 코드만으로
한 행동을 고른다. 어느 재시도 경로도 반드시 정확히 한 번 완료한다.
0은 기실행 인정, 1은 범용 재시도, 2부터 9까지는 전용 재시도다.
-/

set_option autoImplicit false
namespace Retry

inductive Hint where
  | a | b | c | d | e | f | g | h
  deriving DecidableEq

def tag : Hint → Nat
  | .a => 2
  | .b => 3
  | .c => 4
  | .d => 5
  | .e => 6
  | .f => 7
  | .g => 8
  | .h => 9

/-- 0번 코드 하나를 항상 예약하고, 나머지는 서로 다른 재시도 행동에 배정한다. -/
structure Menu where
  general : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  deriving Repr, DecidableEq

def fast (m : Menu) : Hint → Bool
  | .a => m.a
  | .b => m.b
  | .c => m.c
  | .d => m.d
  | .e => m.e
  | .f => m.f
  | .g => m.g
  | .h => m.h

def active (m : Menu) : Bool :=
  m.general || m.a || m.b || m.c || m.d || m.e || m.f || m.g || m.h

def slots (m : Menu) : Nat :=
  1 + m.general.toNat + m.a.toNat + m.b.toNat + m.c.toNat + m.d.toNat +
  m.e.toNat + m.f.toNat + m.g.toNat + m.h.toNat

def Fits (bits : Nat) (m : Menu) : Prop :=
  active m = true ∧ slots m ≤ 2^bits

def Offered (m : Menu) (a : Nat) : Prop :=
  (m.general = true ∧ a = 1) ∨ ∃ i, fast m i = true ∧ a = tag i

/-- 아래 수치는 실측이 아닌 모형의 정수 비용이다. -/
def cost (i : Hint) (a : Nat) : Nat :=
  if a = tag i then 1 else if a = 1 then 3 else 5

def best (m : Menu) (i : Hint) : Nat :=
  if fast m i then 1 else if m.general then 3 else 5

private theorem tag_ne (i : Hint) : 1 ≠ tag i := by cases i <;> decide

private theorem tag_inj {x y : Hint} (eq : tag x = tag y) : x = y := by
  let back : Nat → Hint := fun n =>
    if n = 2 then .a else if n = 3 then .b else if n = 4 then .c else
    if n = 5 then .d else if n = 6 then .e else if n = 7 then .f else
    if n = 8 then .g else .h
  have inverse (i : Hint) : back (tag i) = i := by cases i <;> rfl
  exact (inverse x).symm.trans ((congrArg back eq).trans (inverse y))

private theorem either (x y : Bool) : (x || y) = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> decide

theorem active_iff (m : Menu) :
    active m = true ↔ m.general = true ∨ ∃ i, fast m i = true := by
  unfold active
  apply Iff.trans (either _ _)
  apply Iff.trans (or_congr (either _ _) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (or_congr (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (or_congr (or_congr (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl)
  apply Iff.trans (or_congr (or_congr (or_congr (or_congr (or_congr (or_congr (or_congr (either _ _) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl)
  constructor
  · intro yes
    rcases yes with ((((((((x|x)|x)|x)|x)|x)|x)|x)|x)
    · exact Or.inl x
    · exact Or.inr ⟨.a,x⟩
    · exact Or.inr ⟨.b,x⟩
    · exact Or.inr ⟨.c,x⟩
    · exact Or.inr ⟨.d,x⟩
    · exact Or.inr ⟨.e,x⟩
    · exact Or.inr ⟨.f,x⟩
    · exact Or.inr ⟨.g,x⟩
    · exact Or.inr ⟨.h,x⟩
  · intro yes
    rcases yes with g | ⟨i, x⟩
    · repeat left
      exact g
    cases i
    all_goals repeat first | (right; exact x) | left

theorem best_attained {m : Menu} (live : active m = true) (i : Hint) :
    ∃ a, Offered m a ∧ cost i a = best m i := by
  unfold best
  by_cases hit : fast m i = true
  · refine ⟨tag i, Or.inr ⟨i, hit, rfl⟩, ?_⟩
    unfold cost
    rw [if_pos hit, if_pos rfl]
  rw [if_neg hit]
  by_cases backup : m.general = true
  · refine ⟨1, Or.inl ⟨backup, rfl⟩, ?_⟩
    unfold cost
    rw [if_pos backup, if_neg (tag_ne i), if_pos rfl]
  obtain ⟨j, yes⟩ := ((active_iff m).mp live).resolve_left backup
  have miss : tag j ≠ tag i := fun eq => hit (tag_inj eq ▸ yes)
  refine ⟨tag j, Or.inr ⟨j, yes, rfl⟩, ?_⟩
  unfold cost
  rw [if_neg backup, if_neg miss, if_neg (Ne.symm (tag_ne j))]

theorem best_lower {m : Menu} {a : Nat} (h : Offered m a) (i : Hint) :
    best m i ≤ cost i a := by
  unfold cost best
  by_cases hit : a = tag i
  · have yes : fast m i = true := by
      rcases h with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
      · exact (tag_ne i hit).elim
      · exact tag_inj hit ▸ hj
    rw [if_pos yes, if_pos hit]
    exact Nat.le_refl _
  rw [if_neg hit]
  by_cases gen : a = 1
  · have yes : m.general = true := by
      rcases h with ⟨g, _⟩ | ⟨j, _, eq⟩
      · exact g
      · exact (tag_ne j (gen.symm.trans eq)).elim
    rw [if_pos yes, if_pos gen]
    split <;> decide
  rw [if_neg gen]
  split
  · decide
  · split <;> decide

end Retry
