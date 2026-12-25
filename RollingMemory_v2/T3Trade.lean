import Std

/-!
# 온라인 기억의 두 가지 용도

a는 이전 상태, 지연된 신호, 새 입력 등의 결합 원자다. 원자의 가중치는
음이 아닌 정수이며 전체 질량으로 나누면 유리 확률이 된다. 과거 목표에
이전 기억 자체와 이전의 실제 입력 중 어느 쪽도 대입할 수 있다.
-/
set_option autoImplicit false
namespace T3

variable {A X Y Q : Type}

def total (xs : List A) (v : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | a::tail => v a + total tail v

def hits [DecidableEq Y] (xs : List A) (w : A → Nat) (y : A → Y) (z : A → Q)
    (d : Q → Y) := total xs (fun a => if y a = d (z a) then w a else 0)

def pairMass [DecidableEq X] [DecidableEq Y] (xs : List A) (w : A → Nat)
    (y : A → Y) (x : A → X) (old : Y) (fresh : X) :=
  total xs (fun a => if y a = old ∧ x a = fresh then w a else 0)

def sees [DecidableEq X] [DecidableEq Y] (d : Q → Y) (e : Q → X)
    (old : Y) (fresh : X) : List Q → Bool
  | [] => false
  | i :: r => if old = d i ∧ fresh = e i then true else sees d e old fresh r

/-- 두 판독기가 함께 출력할 수 있는 쌍들의 질량이다. 동일한 쌍은 한 번만 센다. -/
def covered [DecidableEq X] [DecidableEq Y] (xs : List A) (w : A → Nat)
    (y : A → Y) (x : A → X) (d : Q → Y) (e : Q → X) (codes : List Q) :=
  total xs (fun a => if sees d e (y a) (x a) codes then w a else 0)

/-- 실제 갱신은 이전 코드와 새 관측만 읽는다. -/
def online (u : Q → X → Q) (before : A → Q) (x : A → X) (a : A) : Q :=
  u (before a) (x a)

private theorem sum_mono (xs : List A) {f g : A → Nat} (point : ∀ a, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.add_le_add (point a) ih

private theorem sum_plus (xs : List A) (f g : A → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a _ ih => rw [total,ih,total,total,Nat.add_add_add_comm]

variable [DecidableEq X] [DecidableEq Y]

private theorem seen {i : Q} {codes : List Q} (d : Q → Y) (e : Q → X)
    (mem : i ∈ codes) : sees d e (d i) (e i) codes = true := by
  induction codes with
  | nil => cases mem
  | cons q r ih =>
    rw [sees]
    cases mem with
    | head => rw [if_pos (And.intro rfl rfl)]
    | tail _ m =>
      split
      · rfl
      · exact ih m

/-- 두 추론이 모두 맞으려면 같은 코드의 두 출력이 실제 쌍을 나타내야 한다.
    이 보조 정리는 전체 이력을 참조하는 인코더에도 적용된다. -/
theorem hit_cover (xs : List A) (w : A → Nat) (y : A → Y) (x : A → X)
    (z : A → Q) (d : Q → Y) (e : Q → X) (codes : List Q) (full : ∀ i, i ∈ codes) :
    hits xs w y z d + hits xs w x z e ≤
      total xs w + covered xs w y x d e codes := by
  unfold hits covered
  rw [← sum_plus,← sum_plus]
  apply sum_mono
  intro a
  by_cases old : y a = d (z a)
  · rw [if_pos old]
    by_cases fresh : x a = e (z a)
    · rw [if_pos fresh,old,fresh,seen d e (full (z a)),if_pos rfl]
      exact Nat.le_refl _
    · rw [if_neg fresh]; exact Nat.le_add_right _ _
  · rw [if_neg old,Nat.zero_add]
    by_cases fresh : x a = e (z a)
    · rw [if_pos fresh]; exact Nat.le_add_right _ _
    · rw [if_neg fresh]; exact Nat.zero_le _

/-- 한 코드가 표현할 수 있는 쌍은 하나뿐이므로 최대 원자 질량으로 상계할 수 있다. -/
theorem cover_bound (xs : List A) (w : A → Nat) (y : A → Y) (x : A → X)
    (d : Q → Y) (e : Q → X) (codes : List Q) (aMax : Nat)
    (atom : ∀ old fresh, pairMass xs w y x old fresh ≤ aMax) :
    covered xs w y x d e codes ≤ codes.length*aMax := by
  induction codes with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    have h : covered xs w y x d e [] = 0 := by
      unfold covered
      clear atom
      induction xs with
      | nil => rfl
      | cons item _ ih => exact (Nat.zero_add _).trans ih
    exact Nat.le_of_eq h
  | cons i r ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans _ (Nat.add_le_add (atom (d i) (e i)) ih)
    unfold covered pairMass
    rw [← sum_plus]
    apply sum_mono
    intro item
    rw [sees]
    by_cases both : y item = d i ∧ x item = e i
    · rw [if_pos both,if_pos both,if_pos rfl]; exact Nat.le_add_right _ _
    · rw [if_neg both,if_neg both,Nat.zero_add]; exact Nat.le_refl _

/-- b비트에 사전 지정한 기준의 최적 두 판독기도 이 상한을 넘을 수 없다.
    전체 질량으로 나누면 과거 적중률 + 쓰기 적중률 ≤ 1 + 2^b·최대 결합확률이다. -/
theorem write_preserve (xs : List A) (w : A → Nat) (y : A → Y) (x : A → X)
    (u : Q → X → Q) (before : A → Q) (d : Q → Y) (e : Q → X)
    (codes : List Q) (full : ∀ i, i ∈ codes) (b aMax : Nat)
    (bits : codes.length ≤ 2^b)
    (atom : ∀ old fresh, pairMass xs w y x old fresh ≤ aMax) :
    hits xs w y (online u before x) d + hits xs w x (online u before x) e ≤
      total xs w + 2^b*aMax :=
  Nat.le_trans (hit_cover xs w y x _ d e codes full)
    (Nat.add_le_add_left (Nat.le_trans (cover_bound xs w y x d e codes aMax atom)
      (Nat.mul_le_mul_right _ bits)) _)

/-- 모두 정확히 복구하려면 필요한 코드 수의 하한이다. -/
theorem perfect_requires (xs : List A) (w : A → Nat) (y : A → Y) (x : A → X)
    (z : A → Q) (d : Q → Y) (e : Q → X) (codes : List Q) (full : ∀ i, i ∈ codes)
    (old : hits xs w y z d = total xs w) (fresh : hits xs w x z e = total xs w)
    (aMax : Nat) (atom : ∀ p q, pairMass xs w y x p q ≤ aMax) :
    total xs w ≤ codes.length*aMax := by
  have le := hit_cover xs w y x z d e codes full
  rw [old,fresh] at le
  have cancel {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
    induction a with
    | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
    | succ n ih =>
      rw [Nat.succ_add,Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)
  exact Nat.le_trans (cancel le) (cover_bound xs w y x d e codes aMax atom)

omit [DecidableEq Y] in
/-- 보편적 의무로 서로 다른 출력을 요구하는 두 이력은 확률이 0이어도 합칠 수 없다. -/
theorem hard_separation (truth : A → Y) (z : A → Q) (d : Q → Y)
    (must : ∀ a, d (z a) = truth a) {a b : A} (diff : truth a ≠ truth b) : z a ≠ z b :=
  fun same => diff ((must a).symm.trans ((congrArg d same).trans (must b)))


-- 유한한 코드 목록은 자연수 전체를 충돌 없이 담을 수 없다.
private theorem smaller {i : Q} {qs : List Q} (mem : i ∈ qs) :
    ∃ tail : List Q, qs.length = tail.length + 1 ∧
    ∀ j, j ∈ qs → j ≠ i → j ∈ tail := by
  induction qs with
  | nil => cases mem
  | cons a rest ih =>
    cases mem with
    | head =>
      refine ⟨rest,rfl,?_⟩
      intro j hj ne
      cases hj with
      | head => exact (ne rfl).elim
      | tail _ h => exact h
    | tail _ m =>
      obtain ⟨tail,len,other⟩ := ih m
      refine ⟨a::tail,congrArg Nat.succ len,?_⟩
      intro j hj ne
      cases hj with
      | head => exact .head _
      | tail _ h => exact .tail _ (other _ h ne)

private theorem finiteLimit (n : Nat) (qs : List Q) (len : qs.length = n)
    (f : Nat → Q) (inside : ∀ i, f i ∈ qs)
    (inj : ∀ i j, f i = f j → i = j) : False := by
  induction n generalizing f qs with
  | zero =>
    cases qs with
    | nil => cases inside 0
    | cons a b => cases len
  | succ n ih =>
    obtain ⟨tail,length,keep⟩ := smaller (inside 0)
    refine ih tail (Nat.succ.inj (length.symm.trans len)) (fun i => f (i+1)) ?_ ?_
    · intro i
      exact keep _ (inside _) (fun eq => Nat.noConfusion (inj (i+1) 0 eq))
    · exact fun i j eq => Nat.succ.inj (inj (i+1) (j+1) eq)

private def orbit (f : Q → Q) (s : Q) : Nat → Q
  | 0 => s
  | n+1 => f (orbit f s n)

omit [DecidableEq X] in
/-- 고정 크기의 모든 이전 코드가 가능하고 어떤 새 입력에서도 이전 코드를
    복원해야 한다면, 갱신된 코드는 새로운 입력에 전혀 의존할 수 없다. -/
theorem retain_blocks_write [DecidableEq Q] (codes : List Q) (full : ∀ i, i ∈ codes)
    (u : Q → X → Q) (read : Q → Q) (retain : ∀ i x, read (u i x) = i)
    (i : Q) (x y : X) : u i x = u i y := by
  by_cases eq : u i x = u i y
  · exact eq
  let seq := orbit (fun j => u j y) (u i x)
  have impossible (j : Q) (bad : u i x = u j y) : False := by
    have same := (retain i x).symm.trans ((congrArg read bad).trans (retain j y))
    exact eq (bad.trans (congrArg (fun q => u q y) same.symm))
  apply False.elim
  apply finiteLimit codes.length codes rfl seq (fun _ => full _)
  intro a b e
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (impossible (seq b) e).elim
  | succ a ih =>
    cases b with
    | zero => exact (impossible (seq a) e.symm).elim
    | succ b =>
      exact congrArg Nat.succ (ih b ((retain (seq a) y).symm.trans
        ((congrArg read e).trans (retain (seq b) y))))

end T3
