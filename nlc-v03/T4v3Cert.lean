import Std
set_option autoImplicit false

/-!
# T4v3: Zero-Axiom Primal (ε-Slack) + Dual (Global Lower Bound) + α-BWC Infinite-Horizon Certifier

Extends `RollingMemory_v2`'s `T4Core` / `T4Bounds` with three new machine-checked capabilities:
1. **Primal ε-Slack Certification (`certify`)**: certifies infinite-horizon safety, nominal average
   bounds `[low, high]` (allowing tiny integer scales instead of 13-digit exact denominators), and
   worst-case bounds `[worstLo, worstHi]` for any closed `Plant × Policy` graph.
2. **In-Lean α-Contaminated BWC Bound & Strict Dominance (`bwc_upper`, `bwc_lower`, `bwc_dominates`)**:
   proves directly inside Lean (0 axioms) that when controller C's α-BWC upper bound is strictly
   below controller B's α-BWC lower bound, C strictly beats B for ALL sufficiently large horizons `n`.
3. **Dual Optimality Certificate (`DualCert`, `dual_lower_bound`, `primal_dual_gap`)**:
   proves a global lower bound `gStar` over **ALL legal policies `p : Policy M O A` of ARBITRARY
   memory type `M`** (even unbounded memory!) via a Bellman/LP dual potential `V : W → Nat`,
   closing the primal-dual optimality gap `high - gStar` inside Lean.

Pure constructive Lean 4 — ZERO axiom dependencies on Lean 4.16.0 and 4.33.1.
-/

namespace T4v3

structure Policy (M O A : Type) where
  init   : M
  update : M → O → M
  output : M → A

structure Plant (W X O A : Type) where
  init     : W
  alphabet : List X
  den      : Nat
  scale    : Nat
  observe  : W → X → O
  weight   : W → X → Nat
  move     : W → X → A → W
  price    : W → X → A → Nat
  legal    : W → X → A → Bool

structure Graph (S X : Type) where
  start   : S
  letters : List X
  den     : Nat
  scale   : Nat
  weight  : S → X → Nat
  next    : S → X → S
  cost    : S → X → Nat
  safe    : S → X → Bool

variable {W M X O A S : Type}

/-- Closes a `Plant` with a `Policy` (Moore timing: update memory from observation, then output). -/
def close (e : Plant W X O A) (p : Policy M O A) : Graph (W × M) X :=
  let upd := fun (s : W × M) x => p.update s.2 (e.observe s.1 x)
  let act := fun (s : W × M) x => p.output (upd s x)
  { start   := (e.init, p.init)
    letters := e.alphabet
    den     := e.den
    scale   := e.scale
    weight  := fun s x => e.weight s.1 x
    next    := fun s x => (e.move s.1 x (act s x), upd s x)
    cost    := fun s x => e.price s.1 x (act s x)
    safe    := fun s x => e.legal s.1 x (act s x) }

/-- Primal certificate (supports ε-slack `low ≤ high` with compact integer scales). -/
structure Cert (S X : Type) where
  inv     : List S
  low     : Nat
  high    : Nat
  hLo     : S → Nat
  hHi     : S → Nat
  worstLo : Nat
  worstHi : Nat
  bias    : S → Nat
  bound   : Nat
  lead    : List X
  cycle   : List X

def tot (xs : List X) (v : X → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => v x + tot ys v

def avg (k : Graph S X) (s : S) (v : X → Nat) : Nat :=
  tot k.letters (fun x => k.weight s x * v x)

def mass (k : Graph S X) (s : S) : Nat → Nat
  | 0 => 0
  | n + 1 => avg k s (fun x => k.cost s x * k.den ^ n + mass k (k.next s x) n)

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

def verify [DecidableEq S] (k : Graph S X) (c : Cert S X) : Bool :=
  let z := run k k.start c.lead
  Has k.start c.inv && (All (Row k c) c.inv &&
    decide (0 < k.den ∧ 0 < k.scale ∧ c.low ≤ c.high ∧ c.worstLo ≤ c.worstHi ∧
      0 < c.cycle.length ∧
      run k z c.cycle = z ∧ c.cycle.length * c.worstLo ≤ charge k z c.cycle))

structure Checked (k : Graph S X) (c : Cert S X) : Prop where
  init     : k.start ∈ c.inv
  positive : 0 < k.den ∧ 0 < k.scale
  ordered  : c.low ≤ c.high ∧ c.worstLo ≤ c.worstHi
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
  · exact ⟨rfl, p⟩

private theorem allAt {f : X → Bool} {xs : List X} (h : All f xs = true)
    {x : X} (mem : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases mem
  | cons y tail ih =>
    obtain ⟨first, rest⟩ := both h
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

private theorem dist (a b t : Nat) : (a + b) * t = a * t + b * t := by
  rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t a, Nat.mul_comm t b]

private theorem assoc (a b t : Nat) : a * b * t = a * (b * t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem flip (a d t : Nat) : a * (t * d) = d * a * t := by
  rw [← assoc, Nat.mul_comm _ d, ← assoc d]

private theorem tot_mono {xs : List X} {u v : X → Nat} (le : ∀ x, u x ≤ v x) :
    tot xs u ≤ tot xs v := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x tail ih => exact Nat.add_le_add (le x) ih

private theorem mono (k : Graph S X) (s : S) {u v : X → Nat} (le : ∀ x, u x ≤ v x) :
    avg k s u ≤ avg k s v := by
  unfold avg
  exact tot_mono (fun x => Nat.mul_le_mul_left _ (le x))

private theorem addConst (k : Graph S X) (s : S) (u : X → Nat) (b : Nat)
    (row : tot k.letters (k.weight s) = k.den) :
    avg k s (fun x => u x + b) = avg k s u + k.den * b := by
  unfold avg
  rw [← row]
  induction k.letters with
  | nil => change 0 = 0 + 0 * b; rw [Nat.zero_mul]
  | cons x tail ih =>
    rw [tot, ih, tot, tot, Nat.mul_add, dist, Nat.add_add_add_comm]

private theorem mulConst (k : Graph S X) (s : S) (u : X → Nat) (b : Nat) :
    avg k s (fun x => u x * b) = avg k s u * b := by
  unfold avg
  induction k.letters with
  | nil => change 0 = 0 * b; rw [Nat.zero_mul]
  | cons x xs ih => rw [tot, ih, tot, dist, assoc]

private theorem accumulate (k : Graph S X) (s : S) (n g : Nat) (h : S → Nat)
    (row : tot k.letters (k.weight s) = k.den) :
    avg k s (fun x => k.cost s x * k.den ^ n + (n * g + h (k.next s x)) * k.den ^ n) =
      (avg k s (fun x => k.cost s x + h (k.next s x)) + k.den * (n * g)) * k.den ^ n := by
  rw [← addConst k s _ _ row, ← mulConst]
  have eq (x : X) :
      k.cost s x * k.den ^ n + (n * g + h (k.next s x)) * k.den ^ n =
        (k.cost s x + h (k.next s x) + n * g) * k.den ^ n := by
    rw [← dist, Nat.add_comm (n * g), Nat.add_assoc]
  unfold avg
  induction k.letters with
  | nil => rfl
  | cons x xs ih => rw [tot, tot, ih]; exact congrArg (fun z => k.weight s x * z + _) (eq x)

private theorem grow (n g u d : Nat) :
    (n.succ * g + u) * d ^ n.succ = (d * (g + u) + d * (n * g)) * d ^ n := by
  rw [Nat.pow_succ, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (n * g), flip, Nat.mul_add]

/-- Soundness of finite decidable primal certificate verification. -/
theorem sound [DecidableEq S] {k : Graph S X} {c : Cert S X}
    (cover : ∀ x, x ∈ k.letters) (ok : verify k c = true) : Checked k c := by
  obtain ⟨start, rest⟩ := both ok
  obtain ⟨rows, other⟩ := both rest
  obtain ⟨d, q, hlh, hwlh, loop⟩ := of_decide_eq_true other
  refine ⟨hasMem start, ⟨d, q⟩, ⟨hlh, hwlh⟩, ?_, ?_, loop⟩
  · intro s mem
    exact of_decide_eq_true (both (allAt rows mem)).1
  · intro s mem x
    obtain ⟨safe, tail⟩ := both (allAt (both (allAt rows mem)).2 (cover x))
    exact ⟨safe, hasMem (both tail).1, of_decide_eq_true (both tail).2⟩

/-- Infinite-horizon safety over ALL finite histories (including 0-probability bursts). -/
theorem safety {k : Graph S X} {c : Cert S X} (v : Checked k c) (xs : List X) :
    run k k.start xs ∈ c.inv ∧ ∀ x, k.safe (run k k.start xs) x = true := by
  have inside (s : S) (start : s ∈ c.inv) : run k s xs ∈ c.inv := by
    induction xs generalizing s with
    | nil => exact start
    | cons x tail ih => exact ih _ (v.edges s start x).2.1
  have mem := inside _ v.init
  exact ⟨mem, fun x => (v.edges _ mem x).1⟩

private theorem lowerSum {k : Graph S X} {c : Cert S X}
    (v : Checked k c) (s : S) (mem : s ∈ c.inv) (n : Nat) :
    (n * c.low + c.hLo s) * k.den ^ n ≤ mass k s n + c.bound * k.den ^ n := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one, mass, Nat.zero_add, Nat.mul_one]
    exact (v.localAvg s mem).2.1
  | succ n ih =>
    obtain ⟨row, _, _, _, lo, _⟩ := v.localAvg s mem
    rw [grow]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right lo _))
    rw [← accumulate k s _ _ _ row, mass, Nat.pow_succ, flip, assoc k.den c.bound,
      ← addConst k s _ _ row]
    apply mono
    intro x
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (ih _ (v.edges s mem x).2.1) _

private theorem upperSum {k : Graph S X} {c : Cert S X}
    (v : Checked k c) (s : S) (mem : s ∈ c.inv) (n : Nat) :
    mass k s n ≤ (n * c.high + c.hHi s) * k.den ^ n := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨row, _, _, _, _, hi⟩ := v.localAvg s mem
    rw [grow]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _))
    rw [← accumulate k s _ _ _ row, mass]
    exact mono k s (fun x => Nat.add_le_add_left (ih _ (v.edges s mem x).2.1) _)

/-- Exact finite-horizon nominal average bounds after any history `past`. -/
theorem average {k : Graph S X} {c : Cert S X} (v : Checked k c) (past : List X) (n : Nat) :
    n * c.low * k.den ^ n ≤ mass k (run k k.start past) n + c.bound * k.den ^ n ∧
    mass k (run k k.start past) n ≤ (n * c.high + c.bound) * k.den ^ n := by
  have mem := (safety v past).1
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (lowerSum v _ mem n),
    Nat.le_trans (upperSum v _ mem n)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (v.localAvg _ mem).2.2.1 _))⟩

/-- Adversarial worst-case cumulative upper bound after any history `past`. -/
theorem worst_upper {k : Graph S X} {c : Cert S X} (v : Checked k c) (past xs : List X) :
    charge k (run k k.start past) xs ≤ xs.length * c.worstHi + c.bound := by
  have aux (s : S) (mem : s ∈ c.inv) : charge k s xs ≤ xs.length * c.worstHi + c.bias s := by
    induction xs generalizing s with
    | nil => exact Nat.zero_le _
    | cons x tail ih =>
      obtain ⟨_, next, le⟩ := v.edges s mem x
      rw [charge, List.length_cons, Nat.succ_mul, Nat.add_assoc]
      apply Nat.le_trans (Nat.add_le_add_left (ih _ next) _)
      rw [Nat.add_left_comm]
      exact Nat.add_le_add_left le _
  have mem := (safety v past).1
  exact Nat.le_trans (aux _ mem) (Nat.add_le_add_left (v.localAvg _ mem).2.2.2.1 _)

private theorem appendCharge (k : Graph S X) (s : S) (a b : List X) :
    charge k s (a ++ b) = charge k s a + charge k (run k s a) b := by
  induction a generalizing s with
  | nil => exact (Nat.zero_add _).symm
  | cons x tail ih =>
    change k.cost s x + charge k (k.next s x) (tail ++ b) =
      k.cost s x + charge k (k.next s x) tail + charge k (run k (k.next s x) tail) b
    rw [ih, Nat.add_assoc]

private theorem appendLen (a b : List X) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x tail ih =>
    rw [List.length_cons, Nat.succ_add]
    exact congrArg Nat.succ ih

private theorem splitLen {a n : Nat} (le : a ≤ n) : ∃ m, n = a + m := by
  induction le with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨m, e⟩ := ih
    exact ⟨m + 1, congrArg Nat.succ e⟩

private theorem someWord (x : X) (n : Nat) : ∃ xs : List X, xs.length = n := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨xs, e⟩ := ih
    exact ⟨x :: xs, congrArg Nat.succ e⟩

private theorem repeatLoop (k : Graph S X) (z : S) (a : List X) (x : X) (w : Nat)
    (pos : 0 < a.length) (closed : run k z a = z) (hi : a.length * w ≤ charge k z a) (n : Nat) :
    ∃ xs : List X, xs.length = n ∧ n * w ≤ charge k z xs + a.length * w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : a.length ≤ n
    · obtain ⟨m, eq⟩ := splitLen le
      have small : m < n := eq.symm ▸ Nat.lt_add_of_pos_left pos
      obtain ⟨ys, len, lower⟩ := ih m small
      refine ⟨a ++ ys, (appendLen a ys).trans ((congrArg (a.length + ·) len).trans eq.symm), ?_⟩
      rw [appendCharge, closed, Nat.add_assoc, eq, dist]
      exact Nat.add_le_add hi lower
    · obtain ⟨ys, len⟩ := someWord x n
      exact ⟨ys, len, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge le))
        (Nat.le_add_left _ _)⟩

/-- Constructive worst-case cycle attainment for every horizon `n`. -/
theorem worst_lower {k : Graph S X} {c : Cert S X} (v : Checked k c) (n : Nat) :
    ∃ xs : List X, xs.length = n ∧
      n * c.worstLo ≤ charge k k.start xs + (c.lead.length + c.cycle.length) * c.worstLo := by
  obtain ⟨pos, closed, hi⟩ := v.loop
  have witness : ∃ _ : X, True := by
    cases h : c.cycle with
    | nil => rw [h] at pos; cases pos
    | cons x _ => exact ⟨x, True.intro⟩
  obtain ⟨x, _⟩ := witness
  by_cases le : c.lead.length ≤ n
  · obtain ⟨m, eq⟩ := splitLen le
    obtain ⟨ys, len, h⟩ := repeatLoop k _ _ x _ pos closed hi m
    refine ⟨c.lead ++ ys, (appendLen _ ys).trans ((congrArg (c.lead.length + ·) len).trans eq.symm), ?_⟩
    rw [appendCharge, eq, dist, dist, Nat.add_assoc (charge k k.start c.lead)]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [Nat.add_left_comm (charge k (run k k.start c.lead) ys)]
    exact Nat.add_le_add_left h _
  · obtain ⟨ys, len⟩ := someWord x n
    exact ⟨ys, len, Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_of_not_ge le) (Nat.le_add_right _ _))) (Nat.le_add_left _ _)⟩

/-! ### Part 2: In-Lean α-Contaminated BWC Infinite-Horizon Bounds & Dominance -/

/-- α-contaminated BWC mixture numerator for horizon `n` and concrete worst-case path `xs`,
    at contamination fraction `α = y / (x + y)` (so nominal weight is `x`, worst-case weight is `y`).
    Denominator is `(x + y) * scale * den^n`. -/
def bwcMass (k : Graph S X) (x y n : Nat) (xs : List X) : Nat :=
  x * mass k k.start n + y * (charge k k.start xs * k.den ^ n)

/-- Certified α-BWC upper bound per step (numerator over `(x + y) * scale`). -/
def bwcHi (c : Cert S X) (x y : Nat) : Nat :=
  x * c.high + y * c.worstHi

/-- Certified α-BWC lower bound per step (numerator over `(x + y) * scale`). -/
def bwcLo (c : Cert S X) (x y : Nat) : Nat :=
  x * c.low + y * c.worstLo

/-- Finite-horizon α-BWC upper bound over EVERY adversarial trace `xs` of length `n`. -/
theorem bwc_upper {k : Graph S X} {c : Cert S X} (v : Checked k c)
    (x y n : Nat) (xs : List X) (hlen : xs.length = n) :
    bwcMass k x y n xs ≤ (n * bwcHi c x y + (x + y) * c.bound) * k.den ^ n := by
  unfold bwcMass bwcHi
  have hnom : mass k k.start n ≤ (n * c.high + c.bound) * k.den ^ n := (average v [] n).2
  have hwor : charge k k.start xs ≤ n * c.worstHi + c.bound := by
    rw [← hlen]; exact worst_upper v [] xs
  have h1 : x * mass k k.start n ≤ x * ((n * c.high + c.bound) * k.den ^ n) :=
    Nat.mul_le_mul_left x hnom
  have h2 : y * (charge k k.start xs * k.den ^ n) ≤ y * ((n * c.worstHi + c.bound) * k.den ^ n) :=
    Nat.mul_le_mul_left y (Nat.mul_le_mul_right (k.den ^ n) hwor)
  have hsum := Nat.add_le_add h1 h2
  have heq :
      x * ((n * c.high + c.bound) * k.den ^ n) + y * ((n * c.worstHi + c.bound) * k.den ^ n) =
      (n * (x * c.high + y * c.worstHi) + (x + y) * c.bound) * k.den ^ n := by
    rw [← assoc x, ← assoc y, ← dist, Nat.mul_add x, Nat.mul_add y,
      Nat.add_add_add_comm, Nat.mul_add n, ← dist x y c.bound]
    have hx : x * (n * c.high) = n * (x * c.high) := by
      rw [← assoc x n, Nat.mul_comm x n, assoc n x]
    have hy : y * (n * c.worstHi) = n * (y * c.worstHi) := by
      rw [← assoc y n, Nat.mul_comm y n, assoc n y]
    rw [hx, hy]
  rw [← heq]
  exact hsum

/-- Constructive finite-horizon α-BWC lower bound witness for EVERY horizon `n`. -/
theorem bwc_lower {k : Graph S X} {c : Cert S X} (v : Checked k c) (x y n : Nat) :
    ∃ xs : List X, xs.length = n ∧
      n * bwcLo c x y * k.den ^ n ≤
        bwcMass k x y n xs +
          (x * c.bound + y * ((c.lead.length + c.cycle.length) * c.worstLo)) * k.den ^ n := by
  obtain ⟨xs, hlen, hwor⟩ := worst_lower v n
  have hnom := (average v [] n).1
  refine ⟨xs, hlen, ?_⟩
  unfold bwcMass bwcLo
  have h1 : x * (n * c.low * k.den ^ n) ≤
      x * (mass k k.start n + c.bound * k.den ^ n) :=
    Nat.mul_le_mul_left x hnom
  have h2 : y * (n * c.worstLo * k.den ^ n) ≤
      y * (charge k k.start xs * k.den ^ n +
        (c.lead.length + c.cycle.length) * c.worstLo * k.den ^ n) := by
    rw [← dist]
    exact Nat.mul_le_mul_left y (Nat.mul_le_mul_right (k.den ^ n) hwor)
  have hsum := Nat.add_le_add h1 h2
  have hlhs :
      n * (x * c.low + y * c.worstLo) * k.den ^ n =
      x * (n * c.low * k.den ^ n) + y * (n * c.worstLo * k.den ^ n) := by
    rw [Nat.mul_add n, dist]
    have hx : n * (x * c.low) * k.den ^ n = x * (n * c.low * k.den ^ n) := by
      rw [← assoc n x, Nat.mul_comm n x, assoc x n, assoc x]
    have hy : n * (y * c.worstLo) * k.den ^ n = y * (n * c.worstLo * k.den ^ n) := by
      rw [← assoc n y, Nat.mul_comm n y, assoc y n, assoc y]
    rw [hx, hy]
  have hrhs :
      x * (mass k k.start n + c.bound * k.den ^ n) +
        y * (charge k k.start xs * k.den ^ n +
          (c.lead.length + c.cycle.length) * c.worstLo * k.den ^ n) =
      (x * mass k k.start n + y * (charge k k.start xs * k.den ^ n)) +
        (x * c.bound + y * ((c.lead.length + c.cycle.length) * c.worstLo)) * k.den ^ n := by
    rw [Nat.mul_add x, Nat.mul_add y, Nat.add_add_add_comm, ← assoc x c.bound,
      ← assoc y ((c.lead.length + c.cycle.length) * c.worstLo), ← dist]
  rw [hlhs, ← hrhs]
  exact hsum

private theorem pow_pos {d : Nat} (hd : 0 < d) (n : Nat) : 0 < d ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hd

/-- **Infinite-Horizon α-BWC Strict Dominance Theorem**:
    Given two certified controllers `(kC, cC)` and `(kB, cB)` sharing the same `den` and `scale`,
    if `bwcHi cC x y < bwcLo cB x y`, then there exists an explicit threshold `N` such that for
    EVERY horizon `n ≥ N`, there is a witness path `xsB` of length `n` on `kB` whose α-BWC cost
    is STRICTLY GREATER than `kC`'s α-BWC cost on EVERY path `xsC` of length `n`! -/
theorem bwc_dominates {S1 S2 : Type}
    {kC : Graph S1 X} {cC : Cert S1 X} {kB : Graph S2 X} {cB : Cert S2 X}
    (vC : Checked kC cC) (vB : Checked kB cB)
    (hden : kC.den = kB.den) (_hscale : kC.scale = kB.scale)
    (x y : Nat) (hlt : bwcHi cC x y < bwcLo cB x y) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ xsB : List X, xsB.length = n ∧
        ∀ xsC : List X, xsC.length = n →
          bwcMass kC x y n xsC < bwcMass kB x y n xsB := by
  let eC := (x + y) * cC.bound
  let eB := x * cB.bound + y * ((cB.lead.length + cB.cycle.length) * cB.worstLo)
  refine ⟨eC + eB + 1, ?_⟩
  intro n hn
  obtain ⟨xsB, hlenB, hloB⟩ := bwc_lower vB x y n
  refine ⟨xsB, hlenB, ?_⟩
  intro xsC hlenC
  have hhiC := bwc_upper vC x y n xsC hlenC
  rw [hden] at hhiC
  have hdpos : 0 < kB.den ^ n := pow_pos vB.positive.1 n
  -- Since `bwcHi cC x y + 1 ≤ bwcLo cB x y` and `eC + eB + 1 ≤ n`,
  -- `n * bwcHi cC + eC + eB < n * bwcLo cB`.
  have hstep : bwcHi cC x y + 1 ≤ bwcLo cB x y := hlt
  have hmul : n * bwcHi cC x y + n ≤ n * bwcLo cB x y := by
    have h1 := Nat.mul_le_mul_left n hstep
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact h1
  have hlt_coeff : n * bwcHi cC x y + eC + eB < n * bwcLo cB x y := by
    have h2 : n * bwcHi cC x y + (eC + eB + 1) ≤ n * bwcHi cC x y + n :=
      Nat.add_le_add_left hn _
    have h3 : n * bwcHi cC x y + (eC + eB) + 1 ≤ n * bwcLo cB x y := by
      rw [← Nat.add_assoc (n * bwcHi cC x y) (eC + eB) 1] at h2
      exact Nat.le_trans h2 hmul
    rw [Nat.add_assoc (n * bwcHi cC x y) eC eB]
    exact h3
  have hlt_pow :
      (n * bwcHi cC x y + eC + eB) * kB.den ^ n < n * bwcLo cB x y * kB.den ^ n :=
    Nat.mul_lt_mul_of_pos_right hlt_coeff hdpos
  have hlt_comb :
      bwcMass kC x y n xsC + eB * kB.den ^ n < bwcMass kB x y n xsB + eB * kB.den ^ n := by
    have hl : bwcMass kC x y n xsC + eB * kB.den ^ n ≤
        (n * bwcHi cC x y + eC + eB) * kB.den ^ n := by
      rw [dist (n * bwcHi cC x y + eC) eB (kB.den ^ n)]
      exact Nat.add_le_add_right hhiC (eB * kB.den ^ n)
    exact Nat.lt_of_le_of_lt hl (Nat.lt_of_lt_of_le hlt_pow hloB)
  exact Nat.lt_of_add_lt_add_right hlt_comb

/-! ### Part 3: Dual Optimality Certificate (Global Lower Bound Over ALL Policies!) -/

/-- Dual Bellman/LP lower-bound certificate on a `Plant` (independent of ANY policy or memory size!).
    If for every reachable world state `w ∈ invW` and every legal observation-measurable action map
    `f : O → A`, the Bellman inequality holds with potential `V : W → Nat` bounded by `bound`,
    then NO legal policy `p : Policy M O A` (of ANY memory type `M`, finite or infinite!) can
    beat `gStar` in long-run nominal average cost. -/
structure DualCert (W : Type) where
  invW  : List W
  gStar : Nat
  pot   : W → Nat
  bound : Nat

structure DualChecked (e : Plant W X O A) (dc : DualCert W) : Prop where
  init     : e.init ∈ dc.invW
  positive : 0 < e.den ∧ 0 < e.scale
  rowSum   : ∀ w, w ∈ dc.invW → tot e.alphabet (e.weight w) = e.den
  potBound : ∀ w, w ∈ dc.invW → dc.pot w ≤ dc.bound
  closed   : ∀ w, w ∈ dc.invW → ∀ x a, e.legal w x a = true → e.move w x a ∈ dc.invW
  bellman  : ∀ w, w ∈ dc.invW → ∀ f : O → A,
    (∀ x, e.legal w x (f (e.observe w x)) = true) →
    e.den * (dc.gStar + dc.pot w) ≤
      tot e.alphabet (fun x =>
        e.weight w x * (e.price w x (f (e.observe w x)) +
          dc.pot (e.move w x (f (e.observe w x)))))

/-- A policy `p` is reachable-legal if every state `(w, m)` reachable from `(e.init, p.init)`
    under `close e p` takes a legal action on every disturbance `x` (does NOT require legality
    on unreachable memory states!). -/
def PolicyLegal (e : Plant W X O A) (_invW : List W) (p : Policy M O A) : Prop :=
  ∀ (past : List X) (x : X),
    (close e p).safe (run (close e p) (e.init, p.init) past) x = true

private theorem dual_induct {e : Plant W X O A} {dc : DualCert W}
    (dv : DualChecked e dc) (p : Policy M O A) (hleg : PolicyLegal e dc.invW p)
    (past : List X) (n : Nat) :
    (run (close e p) (e.init, p.init) past).1 ∈ dc.invW →
    (n * dc.gStar + dc.pot (run (close e p) (e.init, p.init) past).1) * e.den ^ n ≤
      mass (close e p) (run (close e p) (e.init, p.init) past) n + dc.bound * e.den ^ n := by
  induction n generalizing past with
  | zero =>
    intro hw
    rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one, mass, Nat.zero_add, Nat.mul_one]
    exact dv.potBound _ hw
  | succ n ih =>
    intro hw
    let k := close e p
    let s := run k (e.init, p.init) past
    let f : O → A := fun o => p.output (p.update s.2 o)
    have hfleg : ∀ x, e.legal s.1 x (f (e.observe s.1 x)) = true := fun x => hleg past x
    have hbell := dv.bellman s.1 hw f hfleg
    have hrow : tot k.letters (k.weight s) = k.den := dv.rowSum s.1 hw
    rw [grow]
    have h1 :
        (e.den * (dc.gStar + dc.pot s.1) + e.den * (n * dc.gStar)) * e.den ^ n ≤
        (avg k s (fun x => k.cost s x + dc.pot (k.next s x).1) +
          e.den * (n * dc.gStar)) * e.den ^ n :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hbell _)
    apply Nat.le_trans h1
    change (avg k s (fun x => k.cost s x + dc.pot (k.next s x).1) +
        k.den * (n * dc.gStar)) * k.den ^ n ≤
      mass k s (n + 1) + dc.bound * k.den ^ (n + 1)
    rw [← accumulate k s n dc.gStar (fun st => dc.pot st.1) hrow]
    change avg k s (fun x =>
        k.cost s x * k.den ^ n + (n * dc.gStar + dc.pot (k.next s x).1) * k.den ^ n) ≤
      avg k s (fun x => k.cost s x * k.den ^ n + mass k (k.next s x) n) +
        dc.bound * k.den ^ (n + 1)
    rw [Nat.pow_succ, flip, assoc k.den dc.bound, ← addConst k s _ _ hrow]
    apply mono
    intro x
    rw [Nat.add_assoc]
    have hrun_snoc : run k (e.init, p.init) (past ++ [x]) = k.next s x := by
      have aux : ∀ (st : W × M) (xs : List X), run k st (xs ++ [x]) = k.next (run k st xs) x := by
        intro st xs
        induction xs generalizing st with
        | nil => rfl
        | cons y ys ihy => exact ihy (k.next st y)
      exact aux (e.init, p.init) past
    have hw' : (run k (e.init, p.init) (past ++ [x])).1 ∈ dc.invW := by
      rw [hrun_snoc]
      exact dv.closed s.1 hw x _ (hfleg x)
    have hnext := ih (past ++ [x]) hw'
    rw [hrun_snoc] at hnext
    exact Nat.add_le_add_left hnext _

/-- **Global Dual Lower Bound Theorem (Arbitrary Memory `M`, Reachable-Legal Only!)**:
    For EVERY reachable-legal policy `p : Policy M O A` (regardless of how many bits or states `M` has!),
    its finite-horizon expected nominal mass satisfies `n * gStar * den^n ≤ mass + bound * den^n`. -/
theorem dual_lower_bound {e : Plant W X O A} {dc : DualCert W}
    (dv : DualChecked e dc) (p : Policy M O A) (hleg : PolicyLegal e dc.invW p) (n : Nat) :
    n * dc.gStar * e.den ^ n ≤ mass (close e p) (e.init, p.init) n + dc.bound * e.den ^ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (dual_induct dv p hleg [] n dv.init)

/-- **Primal–Dual Optimality Gap Theorem**:
    Combines a primal certificate `v` for candidate policy `pCand` (achieving ≤ `c.high`) with a
    global dual certificate `dv` (proving NO policy of ANY memory size beats `dc.gStar`), bounding
    the exact suboptimality gap of `pCand` against EVERY competing legal policy `pAny`! -/
theorem primal_dual_gap {e : Plant W X O A} {M1 M2 : Type}
    {pCand : Policy M1 O A} {c : Cert (W × M1) X} {dc : DualCert W}
    (v : Checked (close e pCand) c) (dv : DualChecked e dc)
    (pAny : Policy M2 O A) (hleg : PolicyLegal e dc.invW pAny)
    (gap : Nat) (hgap : c.high ≤ dc.gStar + gap) (n : Nat) :
    mass (close e pCand) (e.init, pCand.init) n ≤
      mass (close e pAny) (e.init, pAny.init) n +
        (n * gap + c.bound + dc.bound) * e.den ^ n := by
  have hup : mass (close e pCand) (e.init, pCand.init) n ≤ (n * c.high + c.bound) * e.den ^ n :=
    (average v [] n).2
  have hlo : n * dc.gStar * e.den ^ n ≤
      mass (close e pAny) (e.init, pAny.init) n + dc.bound * e.den ^ n :=
    dual_lower_bound dv pAny hleg n
  have h1 : (n * c.high + c.bound) * e.den ^ n ≤
      (n * dc.gStar + n * gap + c.bound) * e.den ^ n := by
    have hm : n * c.high ≤ n * dc.gStar + n * gap := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left n hgap
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hm _)
  apply Nat.le_trans hup
  apply Nat.le_trans h1
  have hrw1 :
      (n * dc.gStar + n * gap + c.bound) * e.den ^ n =
      n * dc.gStar * e.den ^ n + (n * gap + c.bound) * e.den ^ n := by
    rw [Nat.add_assoc (n * dc.gStar), dist]
  rw [hrw1]
  have h2 := Nat.add_le_add_right hlo ((n * gap + c.bound) * e.den ^ n)
  apply Nat.le_trans h2
  have hrw2 :
      mass (close e pAny) (e.init, pAny.init) n + dc.bound * e.den ^ n +
        (n * gap + c.bound) * e.den ^ n =
      mass (close e pAny) (e.init, pAny.init) n +
        (n * gap + c.bound + dc.bound) * e.den ^ n := by
    rw [Nat.add_assoc, Nat.add_comm (dc.bound * e.den ^ n), ← dist]
  rw [hrw2]
  exact Nat.le_refl _

end T4v3
