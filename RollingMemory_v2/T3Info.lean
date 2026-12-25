import T3Trade

/-! 로그 구현 없이 결정적 이력 압축의 점별 정보비와 적중률 상한을 비교한다. -/
set_option autoImplicit false
namespace T3
variable {A X Y Q V : Type}

def count [DecidableEq Y] (xs : List A) (w : A → Nat) (y : A → Y) (i : Y) :=
  total xs (fun a => if y a = i then w a else 0)

variable [DecidableEq Y] [DecidableEq Q]

/-- 코드가 이력의 함수이면 실제 쌍의 결합 질량은 이력 질량과 같다. -/
theorem joint_history (xs : List A) (w : A → Nat) (h : A → Y) (f : Y → Q) (y : Y) :
    pairMass xs w h (fun a => f (h a)) y (f y) = count xs w h y := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    unfold pairMass count at *
    rw [total,total,ih]
    by_cases e : h a = y
    · rw [if_pos e,if_pos (And.intro e (congrArg f e))]
    · rw [if_neg e,if_neg (fun l => e l.1)]

omit [DecidableEq Q] in
private theorem active (xs : List A) (w : A → Nat) (h : A → Y) (a : A)
    (mem : a ∈ xs) (pos : 0 < w a) : 0 < count xs w h (h a) := by
  induction xs with
  | nil => cases mem
  | cons b r ih =>
    unfold count
    rw [total]
    cases mem with
    | head =>
      rw [if_pos rfl]
      exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
    | tail _ m => exact Nat.lt_of_lt_of_le (ih m) (Nat.le_add_left _ _)

/-- 정규화 질량 N, 이력 질량 h, 코드 질량 m에서 실제 원자의 두 점수
    F(p(h,m)N/(h m))와 F(N/m)가 같다. 0 질량 원자는 목록에서 뺀다.
    F는 동일 비율의 표현에서 같은 값을 주면 된다. -/
theorem information_terms (xs : List A) (w : A → Nat) (h : A → Y) (f : Y → Q)
    (score : Nat → Nat → V)
    (ratio : ∀ k n d, 0 < k → 0 < d → score (k*n) (k*d) = score n d)
    (pos : ∀ a, a ∈ xs → 0 < w a) :
    let N := total xs w
    let m := fun a => f (h a)
    xs.map (fun a => (w a,score (pairMass xs w h m (h a) (m a)*N)
      (count xs w h (h a)*count xs w m (m a)))) =
    xs.map (fun a => (w a,score N (count xs w m (m a)))) := by
  dsimp only
  have maps (ys : List A) (g j : A → Nat × V)
      (eq : ∀ a, a ∈ ys → g a = j a) : ys.map g = ys.map j := by
    induction ys with
    | nil => rfl
    | cons b r ih =>
      rw [List.map_cons,List.map_cons,eq b (.head _),ih (fun a mem => eq a (.tail _ mem))]
  apply maps
  intro a mem
  rw [joint_history,ratio _ _ _ (active xs w h a mem (pos _ mem))
    (active xs w (fun b => f (h b)) a mem (pos _ mem))]

omit [DecidableEq Q] in
theorem bounded_hits [DecidableEq X] (xs : List A) (w : A → Nat) (y : A → Y) (x : A → X)
    (z : A → Q) (d : Q → Y) (e : Q → X) (codes : List Q) (full : ∀ i, i ∈ codes)
    (aMax : Nat) (atom : ∀ p q, pairMass xs w y x p q ≤ aMax) :
    hits xs w y z d + hits xs w x z e ≤ total xs w + min (total xs w) (codes.length*aMax) := by
  have bound : covered xs w y x d e codes ≤ total xs w := by
    unfold covered
    clear atom
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a tail ih =>
      rw [total,total]
      apply Nat.add_le_add _ ih
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
  apply Nat.le_trans (hit_cover xs w y x z d e codes full)
  apply Nat.add_le_add_left
  rw [Nat.min_def]
  split
  · exact bound
  · exact cover_bound xs w y x d e codes aMax atom

end T3
