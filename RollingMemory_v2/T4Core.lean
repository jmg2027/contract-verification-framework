import Std

/-!
# 후보 한 개를 검증하는 닫힌 전이계

관측·행동·외란·메모리의 형식을 독립적으로 선택한다. 제어기는 현재 기억과
관측으로 기억을 갱신한 뒤 그 결과만 보고 행동한다. 숨은 세계는 환경만 읽는다.
하나의 외란은 관측과 효과를 함께 결정한다. 분모가 공통인 유리수만 사용한다.
-/
set_option autoImplicit false
namespace T4

structure Policy (M O A : Type) where
  init : M
  update : M → O → M
  output : M → A

structure Plant (W X O A : Type) where
  init : W
  alphabet : List X
  den : Nat
  scale : Nat
  observe : W → X → O
  weight : W → X → Nat
  move : W → X → A → W
  price : W → X → A → Nat
  legal : W → X → A → Bool

structure Graph (S X : Type) where
  start : S
  letters : List X
  den : Nat
  scale : Nat
  weight : S → X → Nat
  next : S → X → S
  cost : S → X → Nat
  safe : S → X → Bool

variable {W M X O A S : Type}

/-- 메모리를 추가하거나 관측되지 않은 정보를 출력에 넣지 않는다. -/
def close (e : Plant W X O A) (p : Policy M O A) : Graph (W × M) X :=
  let upd := fun (s : W × M) x => p.update s.2 (e.observe s.1 x)
  let act := fun (s : W × M) x => p.output (upd s x)
  { start := (e.init,p.init), letters := e.alphabet, den := e.den, scale := e.scale,
    weight := fun s x => e.weight s.1 x
    next := fun s x => (e.move s.1 x (act s x), upd s x)
    cost := fun s x => e.price s.1 x (act s x)
    safe := fun s x => e.legal s.1 x (act s x) }

/-- 비용, 평균, 잠재함수는 모두 scale 배의 정수다. H는 상수를 더해 음수를 없앨 수 있다.
    lead는 초기 상태에서 최악 사이클까지의 경로다. -/
structure Cert (S X : Type) where
  inv : List S
  low : Nat
  high : Nat
  hLo : S → Nat
  hHi : S → Nat
  worstLo : Nat
  worstHi : Nat
  bias : S → Nat
  bound : Nat
  lead : List X
  cycle : List X

def tot (xs : List X) (v : X → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => v x + tot ys v

def avg (k : Graph S X) (s : S) (v : X → Nat) : Nat :=
  tot k.letters (fun x => k.weight s x * v x)

/-- 명목 누적 비용의 분자다. 분모는 scale × den^n이다. -/
def mass (k : Graph S X) (s : S) : Nat → Nat
  | 0 => 0
  | n+1 => avg k s (fun x => k.cost s x * k.den^n + mass k (k.next s x) n)

def run (k : Graph S X) (s : S) : List X → S
  | [] => s
  | x :: xs => run k (k.next s x) xs

def charge (k : Graph S X) (s : S) : List X → Nat
  | [] => 0
  | x :: xs => k.cost s x + charge k (k.next s x) xs

def All (f : X → Bool) : List X → Bool
  | [] => true
  | x :: xs => f x && All f xs

def Has [DecidableEq S] (s : S) : List S → Bool
  | [] => false
  | a :: tail => if s = a then true else Has s tail

def Row [DecidableEq S] (k : Graph S X) (c : Cert S X) (s : S) : Bool :=
  decide (tot k.letters (k.weight s) = k.den ∧
    c.hLo s ≤ c.bound ∧ c.hHi s ≤ c.bound ∧ c.bias s ≤ c.bound ∧
    k.den * (c.low + c.hLo s) ≤ avg k s (fun x => k.cost s x + c.hLo (k.next s x)) ∧
    avg k s (fun x => k.cost s x + c.hHi (k.next s x)) ≤ k.den * (c.high + c.hHi s)) &&
  All (fun x => k.safe s x && (Has (k.next s x) c.inv &&
    decide (k.cost s x + c.bias (k.next s x) ≤ c.worstHi + c.bias s))) k.letters

/-- 입력 형식 X의 모든 값을 letters가 덮는다는 별도 증명을 요구한다.
    inv에는 모든 상태를 넣을 필요가 없다. 초기점 포함과 전이 폐쇄성을 검사한다. -/
def verify [DecidableEq S] (k : Graph S X) (c : Cert S X) : Bool :=
  let z := run k k.start c.lead
  Has k.start c.inv && (All (Row k c) c.inv &&
    decide (0 < k.den ∧ 0 < k.scale ∧ 0 < c.cycle.length ∧
      run k z c.cycle = z ∧ c.cycle.length * c.worstLo ≤ charge k z c.cycle))

structure Checked (k : Graph S X) (c : Cert S X) : Prop where
  init : k.start ∈ c.inv
  positive : 0 < k.den ∧ 0 < k.scale
  localAvg : ∀ s, s ∈ c.inv →
    tot k.letters (k.weight s) = k.den ∧
    c.hLo s ≤ c.bound ∧ c.hHi s ≤ c.bound ∧ c.bias s ≤ c.bound ∧
    k.den * (c.low + c.hLo s) ≤ avg k s (fun x => k.cost s x + c.hLo (k.next s x)) ∧
    avg k s (fun x => k.cost s x + c.hHi (k.next s x)) ≤ k.den * (c.high + c.hHi s)
  edges : ∀ s, s ∈ c.inv → ∀ x, k.safe s x = true ∧ k.next s x ∈ c.inv ∧
    k.cost s x + c.bias (k.next s x) ≤ c.worstHi + c.bias s
  loop : 0 < c.cycle.length ∧
    run k (run k k.start c.lead) c.cycle = run k k.start c.lead ∧
    c.cycle.length * c.worstLo ≤ charge k (run k k.start c.lead) c.cycle

private theorem both {a b : Bool} (p : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases p
  · exact ⟨rfl,p⟩

private theorem allAt {f : X → Bool} {xs : List X} (h : All f xs = true)
    {x : X} (mem : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases mem
  | cons y tail ih =>
    obtain ⟨first,rest⟩ := both h
    cases mem with
    | head => exact first
    | tail _ m => exact ih rest m

private theorem hasMem [DecidableEq S] {s : S} {ss : List S}
    (h : Has s ss = true) : s ∈ ss := by
  induction ss with
  | nil => cases h
  | cons a tail ih =>
    rw [Has] at h
    by_cases eq : s = a
    · subst a; exact .head _
    · rw [if_neg eq] at h; exact .tail _ (ih h)

/-- 유한 검사의 성공을 모든 상태·입력에 적용 가능한 논리적 명제로 변환한다. -/
theorem sound [DecidableEq S] {k : Graph S X} {c : Cert S X}
    (cover : ∀ x, x ∈ k.letters) (ok : verify k c = true) : Checked k c := by
  obtain ⟨start,rest⟩ := both ok
  obtain ⟨rows,other⟩ := both rest
  obtain ⟨d,q,loop⟩ := of_decide_eq_true other
  refine ⟨hasMem start,⟨d,q⟩,?_,?_,loop⟩
  · intro s mem
    exact of_decide_eq_true (both (allAt rows mem)).1
  · intro s mem x
    obtain ⟨safe,tail⟩ := both (allAt (both (allAt rows mem)).2 (cover x))
    exact ⟨safe, hasMem (both tail).1, of_decide_eq_true (both tail).2⟩

/-- 임의 길이 이력에서 도달하는 상태와 다음 모든 행동이 안전하다.
    명목 가중치가 0인 입력도 포함한다. -/
theorem safety {k : Graph S X} {c : Cert S X} (v : Checked k c) (xs : List X) :
    run k k.start xs ∈ c.inv ∧ ∀ x, k.safe (run k k.start xs) x = true := by
  have inside (s : S) (start : s ∈ c.inv) : run k s xs ∈ c.inv := by
    induction xs generalizing s with
    | nil => exact start
    | cons x tail ih => exact ih _ (v.edges s start x).2.1
  have mem := inside _ v.init
  exact ⟨mem, fun x => (v.edges _ mem x).1⟩

end T4
