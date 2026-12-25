import Std
set_option autoImplicit false

/-!
NL2Contract v0.2 — Effect Liveness (`LiveEff`) vs Report Liveness (`U4` / `LiveRep`)
and Truthful Reporting (`C9` / `NoFalseOk`).

Pure constructive Lean 4 — ZERO axiom dependencies on Lean 4.16.0 and 4.33.1.

Revision notes (2026-12-24 audit):
- Removed global `WeakEnv.consistent` (which previously made the `orig = none` retry
  branch vacuous under `EA6`, since `ackCleanFail` followed by retry + `ackExec` was forbidden).
- Proved `hnoAck` prior to first `ackCleanFail` directly from `ackExec_sound`, `cause.complete`,
  `retry_sound`, and `policyRep_retry_mp` (zero extra assumptions).
- Added explicit non-vacuity witness `u4_retry_nonvacuous` exhibiting a concrete `orig = none`
  retry trace satisfying `Follows policyRep u ∧ WeakEnv u ∧ EA6 u` where `ackCleanFail` occurs
  at step 1, retry succeeds at step 1, and `ackExec` arrives at step 2.
-/

namespace NLCv2

inductive Obs where
  | arrived | silent | ackExec | ackCleanFail
  deriving DecidableEq, Repr

inductive Action where
  | issueSpawn | waitPending | reportOk | reportQuarantined
  deriving DecidableEq, Repr

structure Step where
  obs : Obs
  act : Action
  spawned : Bool
  deriving DecidableEq, Repr

abbrev Stream := Nat → Step
abbrev Policy := List Obs → Action

def history (u : Stream) : Nat → List Obs
  | 0 => []
  | n + 1 => history u n ++ [(u n).obs]

def count (u : Stream) : Nat → Nat
  | 0 => 0
  | n + 1 => count u n + (if (u n).spawned then 1 else 0)

def Follows (p : Policy) (u : Stream) : Prop :=
  (u 0).obs = .arrived ∧
  (u 0).act = .issueSpawn ∧
  ∀ k, (u (k + 1)).act = p (history u (k + 2))

def Safe (u : Stream) : Prop := ∀ n, count u n ≤ 1
def LiveEff (u : Stream) : Prop := ∃ n, count u n = 1
def NoFalseOk (u : Stream) : Prop := ∀ n, (u n).act = .reportOk → count u (n + 1) = 1
def LiveRep (u : Stream) : Prop := ∃ n, (u n).act = .reportOk

structure Cause (u : Stream) where
  orig : Option Nat
  retryEff : Nat → Option Nat
  orig_sound : ∀ t, orig = some t → (u t).spawned = true
  retry_sound : ∀ k t, retryEff k = some t →
    (u (k + 1)).act = .issueSpawn ∧ k + 1 ≤ t ∧ (u t).spawned = true
  distinct_orig_retry : ∀ t k, orig = some t → retryEff k ≠ some t
  distinct_retries : ∀ k1 k2 t, retryEff k1 = some t → retryEff k2 = some t → k1 = k2
  complete : ∀ t, (u t).spawned = true → orig = some t ∨ ∃ k, retryEff k = some t

/-- Non-atomic recovery environment `EA1..EA4` WITHOUT `EA6` and WITHOUT global
`ackExec`/`ackCleanFail` mutual exclusion (so clean failure followed by retry + `ackExec`
is properly admitted!). -/
structure WeakEnv (u : Stream) where
  cause : Cause u
  /-- `EA1`: Before `ackCleanFail`, original request has not executed. -/
  ea1 : ∀ k, (u k).obs = .ackCleanFail → ∀ t, cause.orig = some t → k ≤ t
  /-- `EA2`: Original request executes OR a clean-failure notice eventually arrives. -/
  ea2 : (∃ t, cause.orig = some t) ∨ (∃ k, 0 < k ∧ (u k).obs = .ackCleanFail)
  /-- `EA3` (Fencing): At or after `ackCleanFail`, original request never executes. -/
  ea3 : ∀ k, (u k).obs = .ackCleanFail → ∀ t, cause.orig = some t → t < k
  /-- `EA4`: If original did not execute, every issued retry eventually takes effect. -/
  ea4 : cause.orig = none → ∀ k, (u (k + 1)).act = .issueSpawn → ∃ t, cause.retryEff k = some t
  /-- Soundness of positive notice: `ackExec` at step `k` implies an actual effect at some `t ≤ k`. -/
  ackExec_sound : ∀ k, (u k).obs = .ackExec → ∃ t, t ≤ k ∧ (u t).spawned = true

/-- `EA6`: Whenever any effect occurs, positive confirmation `ackExec` eventually arrives. -/
def EA6 (u : Stream) : Prop :=
  (∃ t, (u t).spawned = true) → ∃ k, (u k).obs = .ackExec

private theorem count_mono (u : Stream) {n m : Nat} (h : n ≤ m) : count u n ≤ count u m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem count_pos_of_spawned {u : Stream} {t : Nat} (ht : (u t).spawned = true) :
    1 ≤ count u (t + 1) := by
  change 1 ≤ count u t + (if (u t).spawned then 1 else 0)
  rw [ht]
  exact Nat.le_add_left 1 (count u t)

private theorem count_zero_of_no_spawn {u : Stream} {n : Nat}
    (h : ∀ i, i < n → (u i).spawned = false) : count u n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count u n + (if (u n).spawned then 1 else 0) = 0
    have h1 : count u n = 0 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have h2 : (u n).spawned = false := h n (Nat.lt_succ_self n)
    rw [h1, h2]
    rfl

private theorem count_le_one_of_unique_spawn {u : Stream} {t0 : Nat}
    (huniq : ∀ t, (u t).spawned = true → t = t0) (n : Nat) : count u n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
    change count u n + (if (u n).spawned then 1 else 0) ≤ 1
    cases hs : (u n).spawned with
    | false => exact ih
    | true =>
      have heq : n = t0 := huniq n hs
      have hprev : count u n = 0 := count_zero_of_no_spawn (fun i hi => by
        cases hi_s : (u i).spawned with
        | false => rfl
        | true =>
          have : i = t0 := huniq i hi_s
          rw [heq] at hi
          exact False.elim (Nat.ne_of_lt hi this))
      rw [hprev]
      exact Nat.le_refl 1

private theorem count_eq_two_ge {u : Stream} {i j : Nat} (hlt : i < j)
    (hi : (u i).spawned = true) (hj : (u j).spawned = true) : ¬ Safe u := by
  intro hsafe
  have h1 : 1 ≤ count u (i + 1) := count_pos_of_spawned hi
  have h2 : 1 ≤ count u j := Nat.le_trans h1 (count_mono u hlt)
  have h3 : count u (j + 1) = count u j + 1 := by
    change count u j + (if (u j).spawned then 1 else 0) = count u j + 1
    rw [hj]
    rfl
  have h4 : 2 ≤ count u (j + 1) := by
    rw [h3]
    exact Nat.succ_le_succ h2
  exact Nat.not_succ_le_self 1 (Nat.le_trans h4 (hsafe (j + 1)))

private def findFirst (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match findFirst f n with
    | some m => some m
    | none => if f n then some n else none

private theorem findFirst_none {f : Nat → Bool} {n : Nat}
    (h : findFirst f n = none) : ∀ i, i < n → f i = false := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst f n with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases hfn : f n with
      | true => rw [hfn] at h; cases h
      | false =>
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact ih hf i hlt
        | inr heq => exact heq ▸ hfn

private theorem findFirst_some {f : Nat → Bool} {n m : Nat}
    (h : findFirst f n = some m) :
    m < n ∧ f m = true ∧ ∀ i, i < m → f i = false := by
  induction n generalizing m with
  | zero => cases h
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst f n with
    | some m0 =>
      rw [hf] at h
      cases h
      obtain ⟨hlt, hfm, hmin⟩ := ih hf
      exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self n), hfm, hmin⟩
    | none =>
      rw [hf] at h
      cases hfn : f n with
      | false =>
        rw [hfn] at h; cases h
      | true =>
        rw [hfn] at h
        cases h
        exact ⟨Nat.lt_succ_self n, hfn, findFirst_none hf⟩

private theorem least_bool {f : Nat → Bool} {k : Nat} (hk : f k = true) :
    ∃ m, f m = true ∧ ∀ i, i < m → f i = false := by
  cases h : findFirst f (k + 1) with
  | some m =>
    obtain ⟨_, hfm, hmin⟩ := findFirst_some h
    exact ⟨m, hfm, hmin⟩
  | none =>
    have hfalse := findFirst_none h k (Nat.lt_succ_self k)
    rw [hk] at hfalse; cases hfalse

/-! ### Axiom-free explicit matchers & list helpers -/

private def obsEq (a b : Obs) : Bool :=
  match a with
  | .arrived => match b with | .arrived => true | .silent => false | .ackExec => false | .ackCleanFail => false
  | .silent => match b with | .arrived => false | .silent => true | .ackExec => false | .ackCleanFail => false
  | .ackExec => match b with | .arrived => false | .silent => false | .ackExec => true | .ackCleanFail => false
  | .ackCleanFail => match b with | .arrived => false | .silent => false | .ackExec => false | .ackCleanFail => true

private def actEq (a b : Action) : Bool :=
  match a with
  | .issueSpawn => match b with | .issueSpawn => true | .waitPending => false | .reportOk => false | .reportQuarantined => false
  | .waitPending => match b with | .issueSpawn => false | .waitPending => true | .reportOk => false | .reportQuarantined => false
  | .reportOk => match b with | .issueSpawn => false | .waitPending => false | .reportOk => true | .reportQuarantined => false
  | .reportQuarantined => match b with | .issueSpawn => false | .waitPending => false | .reportOk => false | .reportQuarantined => true

private def natEq : Nat → Nat → Bool
  | 0, b => match b with | 0 => true | _ + 1 => false
  | a + 1, b => match b with | 0 => false | b' + 1 => natEq a b'

private def hasObs (target : Obs) : List Obs → Bool
  | [] => false
  | o :: rest => obsEq o target || hasObs target rest

private theorem hasObs_append (target : Obs) (a b : List Obs) :
    hasObs target (a ++ b) = (hasObs target a || hasObs target b) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (obsEq x target || hasObs target (xs ++ b)) =
      ((obsEq x target || hasObs target xs) || hasObs target b)
    rw [ih, Bool.or_assoc]

private def rev : List Obs → List Obs
  | [] => []
  | x :: xs => rev xs ++ [x]

private theorem list_append_nil (a : List Obs) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem list_append_assoc (a b c : List Obs) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem rev_append (a b : List Obs) : rev (a ++ b) = rev b ++ rev a := by
  induction a with
  | nil =>
    change rev b = rev b ++ []
    exact (list_append_nil (rev b)).symm
  | cons x xs ih =>
    change rev (xs ++ b) ++ [x] = rev b ++ (rev xs ++ [x])
    rw [ih, list_append_assoc]

private theorem reverse_snoc (xs : List Obs) (x : Obs) :
    rev (xs ++ [x]) = x :: rev xs := by
  rw [rev_append]; rfl

private theorem hasObs_rev (target : Obs) (a : List Obs) :
    hasObs target (rev a) = hasObs target a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change hasObs target (rev xs ++ [x]) = (obsEq x target || hasObs target xs)
    rw [hasObs_append, ih]
    change (hasObs target xs || (obsEq x target || false)) = (obsEq x target || hasObs target xs)
    rw [Bool.or_false, Bool.or_comm]

private theorem pos_eq_succ {n : Nat} (h : 0 < n) : ∃ k, n = k + 1 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ k => exact ⟨k, rfl⟩

private theorem obs_beq_true {a b : Obs} (h : obsEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem obs_beq_refl (a : Obs) : obsEq a a = true := by
  cases a <;> rfl

private theorem act_beq_true {a b : Action} (h : actEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem act_beq_false {a b : Action} (h : a ≠ b) : actEq a b = false := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private theorem nat_beq_true {a b : Nat} (h : natEq a b = true) : a = b := by
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ _ => cases h
  | succ a ih => cases b with | zero => cases h | succ b => exact congrArg Nat.succ (ih h)

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : natEq a b = false := by
  induction a generalizing b with
  | zero => cases b with | zero => exact False.elim (h rfl) | succ _ => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => exact ih (fun heq => h (congrArg Nat.succ heq))

private theorem nat_beq_refl (a : Nat) : natEq a a = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

private theorem succ_ne_zero_ax (n : Nat) : n + 1 ≠ 0 := fun h => by cases h

private theorem hasObs_history_to_exists (target : Obs) (u : Stream) (n : Nat) :
    hasObs target (history u n) = true → ∃ i, i < n ∧ (u i).obs = target := by
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    rw [history, hasObs_append] at h
    change (hasObs target (history u n) || (obsEq (u n).obs target || false)) = true at h
    rw [Bool.or_false] at h
    cases h1 : hasObs target (history u n) with
    | true =>
      obtain ⟨i, hi, ho⟩ := ih h1
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), ho⟩
    | false =>
      rw [h1] at h
      exact ⟨n, Nat.lt_succ_self n, obs_beq_true h⟩

private theorem exists_to_hasObs_history (target : Obs) (u : Stream) (n : Nat) :
    (∃ i, i < n ∧ (u i).obs = target) → hasObs target (history u n) = true := by
  induction n with
  | zero => rintro ⟨i, hi, _⟩; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rintro ⟨i, hi, ho⟩
    rw [history, hasObs_append]
    change (hasObs target (history u n) || (obsEq (u n).obs target || false)) = true
    rw [Bool.or_false]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt =>
      rw [ih ⟨i, hlt, ho⟩]; rfl
    | inr heq =>
      rw [← heq, ho, obs_beq_refl, Bool.or_true]

/-! ### Part 1: v0.1 (`Safe ∧ LiveEff`) is realizable under `WeakEnv` without `EA6` -/

def policyEff : Policy := fun h =>
  match rev h with
  | [] => .waitPending
  | o :: prev =>
    match o with
    | .ackCleanFail => if hasObs .ackCleanFail prev then .waitPending else .issueSpawn
    | .arrived => .waitPending
    | .silent => .waitPending
    | .ackExec => .waitPending

private theorem policyEff_retry_mp {u : Stream} (hf : Follows policyEff u) (k : Nat)
    (hact : (u (k + 1)).act = .issueSpawn) :
    (u (k + 1)).obs = .ackCleanFail ∧ ∀ i, i < k + 1 → (u i).obs ≠ .ackCleanFail := by
  rw [hf.2.2 k, policyEff, history, reverse_snoc] at hact
  cases ho : (u (k + 1)).obs with
  | ackCleanFail =>
    rw [ho] at hact
    dsimp only at hact
    rw [hasObs_rev] at hact
    cases hc : hasObs .ackCleanFail (history u (k + 1)) with
    | true => rw [hc] at hact; cases hact
    | false =>
      refine ⟨rfl, fun i hi hfail => ?_⟩
      have ht := exists_to_hasObs_history .ackCleanFail u (k + 1) ⟨i, hi, hfail⟩
      rw [hc] at ht; cases ht
  | arrived => rw [ho] at hact; cases hact
  | silent => rw [ho] at hact; cases hact
  | ackExec => rw [ho] at hact; cases hact

private theorem policyEff_retry_mpr {u : Stream} (hf : Follows policyEff u) (k : Nat)
    (ho : (u (k + 1)).obs = .ackCleanFail)
    (hno : ∀ i, i < k + 1 → (u i).obs ≠ .ackCleanFail) :
    (u (k + 1)).act = .issueSpawn := by
  rw [hf.2.2 k, policyEff, history, reverse_snoc, ho]
  dsimp only
  rw [hasObs_rev]
  cases hc : hasObs .ackCleanFail (history u (k + 1)) with
  | false => rfl
  | true =>
    obtain ⟨i, hi, hf'⟩ := hasObs_history_to_exists .ackCleanFail u (k + 1) hc
    exact False.elim (hno i hi hf')

theorem v01_realizable_without_ea6 :
    ∃ p : Policy, ∀ u : Stream, Follows p u → WeakEnv u → Safe u ∧ LiveEff u := by
  refine ⟨policyEff, fun u hf env => ?_⟩
  have no_orig_and_fail : ∀ k t, (u k).obs = .ackCleanFail → env.cause.orig = some t → False :=
    fun k t hfail horig => Nat.not_lt_of_ge (env.ea1 k hfail t horig) (env.ea3 k hfail t horig)
  have unique_retry : ∀ k1 k2, (u (k1 + 1)).act = .issueSpawn → (u (k2 + 1)).act = .issueSpawn → k1 = k2 := by
    intro k1 k2 h1 h2
    obtain ⟨hf1, hno1⟩ := policyEff_retry_mp hf k1 h1
    obtain ⟨hf2, hno2⟩ := policyEff_retry_mp hf k2 h2
    cases Nat.lt_trichotomy k1 k2 with
    | inl hlt => exact False.elim (hno2 (k1 + 1) (Nat.succ_lt_succ hlt) hf1)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hno1 (k2 + 1) (Nat.succ_lt_succ hgt) hf2)
  cases horig : env.cause.orig with
  | some t0 =>
    have hno_retry : ∀ k, (u (k + 1)).act ≠ .issueSpawn := fun k hr =>
      no_orig_and_fail (k + 1) t0 (policyEff_retry_mp hf k hr).1 horig
    have huniq : ∀ t, (u t).spawned = true → t = t0 := fun t ht => by
      cases env.cause.complete t ht with
      | inl h => rw [horig] at h; exact (Option.some.inj h).symm
      | inr h => obtain ⟨k, hk⟩ := h; exact False.elim (hno_retry k (env.cause.retry_sound k t hk).1)
    have hsafe : Safe u := count_le_one_of_unique_spawn huniq
    exact ⟨hsafe, ⟨t0 + 1, Nat.le_antisymm (hsafe _) (count_pos_of_spawned (env.cause.orig_sound t0 horig))⟩⟩
  | none =>
    have hex_fail : ∃ k, obsEq (u k).obs .ackCleanFail = true := by
      cases env.ea2 with
      | inl h => obtain ⟨t, ht⟩ := h; rw [horig] at ht; cases ht
      | inr h => obtain ⟨k, _, hfk⟩ := h; exact ⟨k, by rw [hfk]; rfl⟩
    obtain ⟨kex, hkex⟩ := hex_fail
    obtain ⟨m, hm_b, hm_min⟩ := least_bool (f := fun k => obsEq (u k).obs .ackCleanFail) hkex
    have hm_fail : (u m).obs = .ackCleanFail := obs_beq_true hm_b
    have hm_pos : 0 < m := by
      cases m with
      | zero => rw [hf.1] at hm_fail; cases hm_fail
      | succ _ => exact Nat.zero_lt_succ _
    obtain ⟨k0, rfl⟩ := pos_eq_succ hm_pos
    have hretry0 : (u (k0 + 1)).act = .issueSpawn :=
      policyEff_retry_mpr hf k0 hm_fail (fun i hi hfi => by
        have hfalse := hm_min i hi
        rw [hfi] at hfalse; cases hfalse)
    obtain ⟨t0, ht0⟩ := env.ea4 horig k0 hretry0
    have huniq : ∀ t, (u t).spawned = true → t = t0 := fun t ht => by
      cases env.cause.complete t ht with
      | inl h => rw [horig] at h; cases h
      | inr h =>
        obtain ⟨k, hk⟩ := h
        have hkeq := unique_retry k k0 (env.cause.retry_sound k t hk).1 hretry0
        rw [hkeq, ht0] at hk
        exact (Option.some.inj hk).symm
    have hsafe : Safe u := count_le_one_of_unique_spawn huniq
    exact ⟨hsafe, ⟨t0 + 1, Nat.le_antisymm (hsafe _)
      (count_pos_of_spawned (env.cause.retry_sound k0 t0 ht0).2.2)⟩⟩

/-! ### Part 2: `U4` (`Safe ∧ NoFalseOk ∧ LiveRep`) is IMPOSSIBLE under `WeakEnv` without `EA6` -/

private def silentObs : Nat → Obs
  | 0 => .arrived
  | _ + 1 => .silent

private def delayedFailObs (K : Nat) (t : Nat) : Obs :=
  if natEq t 0 then .arrived
  else if natEq t (K + 1) then .ackCleanFail
  else .silent

private def obsHist (f : Nat → Obs) : Nat → List Obs
  | 0 => []
  | n + 1 => obsHist f n ++ [f n]

private def runAct (p : Policy) (f : Nat → Obs) : Nat → Action
  | 0 => .issueSpawn
  | k + 1 => p (obsHist f (k + 2))

private def mkStream (p : Policy) (f : Nat → Obs) (sp : Nat → Bool) : Stream :=
  fun t => ⟨f t, runAct p f t, sp t⟩

private theorem history_mkStream (p : Policy) (f : Nat → Obs) (sp : Nat → Bool) (n : Nat) :
    history (mkStream p f sp) n = obsHist f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, obsHist, ih]
    rfl

private theorem follows_mkStream (p : Policy) (f : Nat → Obs) (sp : Nat → Bool)
    (h0 : f 0 = .arrived) : Follows p (mkStream p f sp) := by
  refine ⟨h0, rfl, fun k => ?_⟩
  change runAct p f (k + 1) = p (history (mkStream p f sp) (k + 2))
  rw [history_mkStream]
  rfl

private theorem obsHist_agree {f g : Nat → Obs} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    obsHist f n = obsHist g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [obsHist, obsHist, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),
        h n (Nat.lt_succ_self n)]

/-- Theorem 1 (`u4_impossible_without_ea6`):
Under `WeakEnv` (`EA1..EA4` without `EA6`), NO deterministic policy can simultaneously
guarantee `Safe`, `NoFalseOk` (C9), and `LiveRep` (U4). ZERO axioms. -/
theorem u4_impossible_without_ea6 (p : Policy) :
    ¬ (∀ u : Stream, Follows p u → WeakEnv u → Safe u ∧ NoFalseOk u ∧ LiveRep u) := by
  intro hall
  let sp1 : Nat → Bool := fun t => natEq t 0
  let w1 : Stream := mkStream p silentObs sp1
  have hf1 : Follows p w1 := follows_mkStream p silentObs sp1 rfl
  let hcause1 : Cause w1 := {
    orig := some 0
    retryEff := fun _ => none
    orig_sound := fun t ht => by cases ht; rfl
    retry_sound := fun _ _ h => by cases h
    distinct_orig_retry := fun _ _ _ h => by cases h
    distinct_retries := fun _ _ _ h => by cases h
    complete := fun t ht => by
      cases t with
      | zero => exact Or.inl rfl
      | succ _ => cases ht
  }
  have henv1 : WeakEnv w1 := {
    cause := hcause1
    ea1 := fun k hk => by cases k <;> cases hk
    ea2 := Or.inl ⟨0, rfl⟩
    ea3 := fun k hk => by cases k <;> cases hk
    ea4 := fun h => by cases h
    ackExec_sound := fun k hk => by cases k <;> cases hk
  }
  obtain ⟨_, _, ⟨K, hK_rep⟩⟩ := hall w1 hf1 henv1
  let checkRetry : Nat → Bool := fun k => actEq (w1 (k + 1)).act .issueSpawn
  cases hfind : findFirst checkRetry K with
  | some k0 =>
    obtain ⟨_, hact_b, _⟩ := findFirst_some hfind
    have hr_act : (w1 (k0 + 1)).act = .issueSpawn := act_beq_true hact_b
    let spDup : Nat → Bool := fun t => natEq t 0 || natEq t (k0 + 1)
    let wDup : Stream := mkStream p silentObs spDup
    have hfDup : Follows p wDup := follows_mkStream p silentObs spDup rfl
    let hcauseDup : Cause wDup := {
      orig := some 0
      retryEff := fun k => if natEq k k0 then some (k0 + 1) else none
      orig_sound := fun t ht => by cases ht; rfl
      retry_sound := fun k t ht => by
        cases hkb : natEq k k0 with
        | true =>
          have hk : k = k0 := nat_beq_true hkb
          change (if natEq k k0 = true then some (k0 + 1) else none) = some t at ht
          rw [hkb, if_pos rfl] at ht; cases ht
          rw [hk]
          refine ⟨hr_act, Nat.le_refl _, ?_⟩
          change (natEq (k0 + 1) 0 || natEq (k0 + 1) (k0 + 1)) = true
          rw [nat_beq_refl, Bool.or_true]
        | false =>
          change (if natEq k k0 = true then some (k0 + 1) else none) = some t at ht
          rw [hkb, if_neg Bool.false_ne_true] at ht; cases ht
      distinct_orig_retry := fun t k h1 h2 => by
        cases h1
        cases hkb : natEq k k0 with
        | true =>
          change (if natEq k k0 = true then some (k0 + 1) else none) = some 0 at h2
          rw [hkb, if_pos rfl] at h2; cases h2
        | false =>
          change (if natEq k k0 = true then some (k0 + 1) else none) = some 0 at h2
          rw [hkb, if_neg Bool.false_ne_true] at h2; cases h2
      distinct_retries := fun k1 k2 t h1 h2 => by
        cases h1b : natEq k1 k0 with
        | false =>
          change (if natEq k1 k0 = true then some (k0 + 1) else none) = some t at h1
          rw [h1b, if_neg Bool.false_ne_true] at h1; cases h1
        | true =>
          cases h2b : natEq k2 k0 with
          | false =>
            change (if natEq k2 k0 = true then some (k0 + 1) else none) = some t at h2
            rw [h2b, if_neg Bool.false_ne_true] at h2; cases h2
          | true =>
            rw [nat_beq_true h1b, nat_beq_true h2b]
      complete := fun t ht => by
        change (natEq t 0 || natEq t (k0 + 1)) = true at ht
        cases h0 : natEq t 0 with
        | true => exact Or.inl (by rw [nat_beq_true h0])
        | false =>
          rw [h0] at ht
          have ht1 : t = k0 + 1 := nat_beq_true ht
          refine Or.inr ⟨k0, ?_⟩
          change (if natEq k0 k0 = true then some (k0 + 1) else none) = some t
          rw [nat_beq_refl, if_pos rfl, ht1]
    }
    have henvDup : WeakEnv wDup := {
      cause := hcauseDup
      ea1 := fun k hk => by cases k <;> cases hk
      ea2 := Or.inl ⟨0, rfl⟩
      ea3 := fun k hk => by cases k <;> cases hk
      ea4 := fun h => by cases h
      ackExec_sound := fun k hk => by cases k <;> cases hk
    }
    have hsafeDup : Safe wDup := (hall wDup hfDup henvDup).1
    have hsp0 : (wDup 0).spawned = true := rfl
    have hspr : (wDup (k0 + 1)).spawned = true := by
      change (natEq (k0 + 1) 0 || natEq (k0 + 1) (k0 + 1)) = true
      rw [nat_beq_refl, Bool.or_true]
    exact count_eq_two_ge (Nat.zero_lt_succ k0) hsp0 hspr hsafeDup
  | none =>
    have hnoRetry : ∀ j, j < K → (w1 (j + 1)).act ≠ .issueSpawn := fun j hj hact => by
      have hf := findFirst_none hfind j hj
      change actEq (w1 (j + 1)).act .issueSpawn = false at hf
      rw [hact] at hf; cases hf
    let f2 := delayedFailObs K
    let sp2 : Nat → Bool := fun t => !(natEq t 0) && actEq (runAct p f2 t) .issueSpawn
    let w2 : Stream := mkStream p f2 sp2
    have hagree : ∀ i, i < K + 1 → silentObs i = f2 i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
        change Obs.silent = delayedFailObs K (j + 1)
        unfold delayedFailObs
        have hne : j + 1 ≠ K + 1 := Nat.ne_of_lt hi
        rw [nat_beq_false (succ_ne_zero_ax j), if_neg Bool.false_ne_true,
            nat_beq_false hne, if_neg Bool.false_ne_true]
    have hf2 : Follows p w2 := follows_mkStream p f2 sp2 rfl
    have hact_agree : ∀ t, t ≤ K → (w2 t).act = (w1 t).act := by
      intro t ht
      cases t with
      | zero => rfl
      | succ j =>
        change p (obsHist f2 (j + 2)) = p (obsHist silentObs (j + 2))
        have hhist : obsHist f2 (j + 2) = obsHist silentObs (j + 2) :=
          (obsHist_agree (fun i hi => hagree i (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ ht)))).symm
        rw [hhist]
    let hcause2 : Cause w2 := {
      orig := none
      retryEff := fun k => if actEq (w2 (k + 1)).act .issueSpawn then some (k + 1) else none
      orig_sound := fun _ h => by cases h
      retry_sound := fun k t ht => by
        cases hab : actEq (w2 (k + 1)).act .issueSpawn with
        | true =>
          change (if actEq (w2 (k + 1)).act .issueSpawn = true then some (k + 1) else none) = some t at ht
          rw [hab, if_pos rfl] at ht; cases ht
          have ha : (w2 (k + 1)).act = .issueSpawn := act_beq_true hab
          refine ⟨ha, Nat.le_refl _, ?_⟩
          change (!(natEq (k + 1) 0) && actEq (runAct p f2 (k + 1)) .issueSpawn) = true
          rw [nat_beq_false (succ_ne_zero_ax k)]
          exact hab
        | false =>
          change (if actEq (w2 (k + 1)).act .issueSpawn = true then some (k + 1) else none) = some t at ht
          rw [hab, if_neg Bool.false_ne_true] at ht; cases ht
      distinct_orig_retry := fun _ _ h => by cases h
      distinct_retries := fun k1 k2 t h1 h2 => by
        cases h1b : actEq (w2 (k1 + 1)).act .issueSpawn with
        | false =>
          change (if actEq (w2 (k1 + 1)).act .issueSpawn = true then some (k1 + 1) else none) = some t at h1
          rw [h1b, if_neg Bool.false_ne_true] at h1; cases h1
        | true =>
          cases h2b : actEq (w2 (k2 + 1)).act .issueSpawn with
          | false =>
            change (if actEq (w2 (k2 + 1)).act .issueSpawn = true then some (k2 + 1) else none) = some t at h2
            rw [h2b, if_neg Bool.false_ne_true] at h2; cases h2
          | true =>
            change (if actEq (w2 (k1 + 1)).act .issueSpawn = true then some (k1 + 1) else none) = some t at h1
            change (if actEq (w2 (k2 + 1)).act .issueSpawn = true then some (k2 + 1) else none) = some t at h2
            rw [h1b, if_pos rfl] at h1; rw [h2b, if_pos rfl] at h2
            cases h1
            exact Nat.succ.inj (Option.some.inj h2).symm
      complete := fun t ht => by
        cases t with
        | zero => cases ht
        | succ k =>
          change (!(natEq (k + 1) 0) && actEq (runAct p f2 (k + 1)) .issueSpawn) = true at ht
          rw [nat_beq_false (succ_ne_zero_ax k)] at ht
          refine Or.inr ⟨k, ?_⟩
          change (if actEq (w2 (k + 1)).act .issueSpawn = true then some (k + 1) else none) = some (k + 1)
          have hact : actEq (w2 (k + 1)).act .issueSpawn = true := ht
          rw [hact, if_pos rfl]
    }
    have henv2 : WeakEnv w2 := {
      cause := hcause2
      ea1 := fun _ _ _ h => by cases h
      ea2 := Or.inr ⟨K + 1, Nat.zero_lt_succ K, by
        change delayedFailObs K (K + 1) = .ackCleanFail
        unfold delayedFailObs
        rw [nat_beq_false (succ_ne_zero_ax K), if_neg Bool.false_ne_true,
            nat_beq_refl, if_pos rfl]⟩
      ea3 := fun _ _ _ h => by cases h
      ea4 := fun _ k hk => ⟨k + 1, by
        change (if actEq (w2 (k + 1)).act .issueSpawn = true then some (k + 1) else none) = some (k + 1)
        rw [hk]; rfl⟩
      ackExec_sound := fun k hk => by
        change delayedFailObs K k = .ackExec at hk
        unfold delayedFailObs at hk
        cases h0 : natEq k 0 with
        | true => rw [h0, if_pos rfl] at hk; cases hk
        | false =>
          rw [h0, if_neg Bool.false_ne_true] at hk
          cases h1 : natEq k (K + 1) with
          | true => rw [h1, if_pos rfl] at hk; cases hk
          | false => rw [h1, if_neg Bool.false_ne_true] at hk; cases hk
    }
    have hnoFalse : NoFalseOk w2 := (hall w2 hf2 henv2).2.1
    have hrep2 : (w2 K).act = .reportOk := by rw [hact_agree K (Nat.le_refl K), hK_rep]
    have hcnt1 : count w2 (K + 1) = 1 := hnoFalse K hrep2
    have hcnt0 : count w2 (K + 1) = 0 := count_zero_of_no_spawn (fun i hi => by
      cases i with
      | zero => rfl
      | succ j =>
        change (!(natEq (j + 1) 0) && actEq (runAct p f2 (j + 1)) .issueSpawn) = false
        have hlt : j < K := Nat.lt_of_succ_lt_succ hi
        have hne : (w2 (j + 1)).act ≠ .issueSpawn := fun hsp => by
          rw [hact_agree (j + 1) (Nat.le_of_lt_succ hi)] at hsp
          exact hnoRetry j hlt hsp
        have hne' : runAct p f2 (j + 1) ≠ .issueSpawn := hne
        rw [act_beq_false hne', Bool.and_false])
    rw [hcnt0] at hcnt1
    cases hcnt1

/-! ### Part 3: Adding `EA6` makes `Safe ∧ LiveEff ∧ NoFalseOk ∧ LiveRep` realizable (Non-Vacuously!) -/

def policyRep : Policy := fun h =>
  if hasObs .ackExec h then .reportOk
  else match rev h with
    | [] => .waitPending
    | o :: prev =>
      match o with
      | .ackCleanFail => if hasObs .ackCleanFail prev then .waitPending else .issueSpawn
      | .arrived => .waitPending
      | .silent => .waitPending
      | .ackExec => .waitPending

private theorem policyRep_retry_mp {u : Stream} (hf : Follows policyRep u) (k : Nat)
    (hact : (u (k + 1)).act = .issueSpawn) :
    (u (k + 1)).obs = .ackCleanFail ∧ ∀ i, i < k + 1 → (u i).obs ≠ .ackCleanFail := by
  rw [hf.2.2 k, policyRep] at hact
  cases ha : hasObs .ackExec (history u (k + 2)) with
  | true => rw [ha] at hact; cases hact
  | false =>
    rw [ha] at hact
    change (if false = true then Action.reportOk else _) = Action.issueSpawn at hact
    rw [if_neg Bool.false_ne_true, history, reverse_snoc] at hact
    cases ho : (u (k + 1)).obs with
    | ackCleanFail =>
      rw [ho] at hact
      dsimp only at hact
      rw [hasObs_rev] at hact
      cases hc : hasObs .ackCleanFail (history u (k + 1)) with
      | true => rw [hc] at hact; cases hact
      | false =>
        refine ⟨rfl, fun i hi hfail => ?_⟩
        have ht := exists_to_hasObs_history .ackCleanFail u (k + 1) ⟨i, hi, hfail⟩
        rw [hc] at ht; cases ht
    | arrived => rw [ho] at hact; cases hact
    | silent => rw [ho] at hact; cases hact
    | ackExec => rw [ho] at hact; cases hact

private theorem policyRep_retry_mpr {u : Stream} (hf : Follows policyRep u) (k : Nat)
    (hnoAck : ∀ i, i < k + 2 → (u i).obs ≠ .ackExec)
    (ho : (u (k + 1)).obs = .ackCleanFail)
    (hnoFail : ∀ i, i < k + 1 → (u i).obs ≠ .ackCleanFail) :
    (u (k + 1)).act = .issueSpawn := by
  rw [hf.2.2 k, policyRep]
  cases ha : hasObs .ackExec (history u (k + 2)) with
  | true =>
    obtain ⟨i, hi, hao⟩ := hasObs_history_to_exists .ackExec u (k + 2) ha
    exact False.elim (hnoAck i hi hao)
  | false =>
    change (if false = true then Action.reportOk else _) = Action.issueSpawn
    rw [if_neg Bool.false_ne_true, history, reverse_snoc, ho]
    dsimp only
    rw [hasObs_rev]
    cases hc : hasObs .ackCleanFail (history u (k + 1)) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hfo⟩ := hasObs_history_to_exists .ackCleanFail u (k + 1) hc
      exact False.elim (hnoFail i hi hfo)

theorem u4_realizable_with_ea6 :
    ∃ p : Policy, ∀ u : Stream, Follows p u → WeakEnv u → EA6 u →
      Safe u ∧ LiveEff u ∧ NoFalseOk u ∧ LiveRep u := by
  refine ⟨policyRep, fun u hf env ea6 => ?_⟩
  have no_orig_and_fail : ∀ k t, (u k).obs = .ackCleanFail → env.cause.orig = some t → False :=
    fun k t hfail horig => Nat.not_lt_of_ge (env.ea1 k hfail t horig) (env.ea3 k hfail t horig)
  have unique_retry : ∀ k1 k2, (u (k1 + 1)).act = .issueSpawn → (u (k2 + 1)).act = .issueSpawn → k1 = k2 := by
    intro k1 k2 h1 h2
    obtain ⟨hf1, hno1⟩ := policyRep_retry_mp hf k1 h1
    obtain ⟨hf2, hno2⟩ := policyRep_retry_mp hf k2 h2
    cases Nat.lt_trichotomy k1 k2 with
    | inl hlt => exact False.elim (hno2 (k1 + 1) (Nat.succ_lt_succ hlt) hf1)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hno1 (k2 + 1) (Nat.succ_lt_succ hgt) hf2)
  have hsafe_live : Safe u ∧ LiveEff u := by
    cases horig : env.cause.orig with
    | some t0 =>
      have hno_retry : ∀ k, (u (k + 1)).act ≠ .issueSpawn := fun k hr =>
        no_orig_and_fail (k + 1) t0 (policyRep_retry_mp hf k hr).1 horig
      have huniq : ∀ t, (u t).spawned = true → t = t0 := fun t ht => by
        cases env.cause.complete t ht with
        | inl h => rw [horig] at h; exact (Option.some.inj h).symm
        | inr h => obtain ⟨k, hk⟩ := h; exact False.elim (hno_retry k (env.cause.retry_sound k t hk).1)
      have hsafe := count_le_one_of_unique_spawn huniq
      exact ⟨hsafe, ⟨t0 + 1, Nat.le_antisymm (hsafe _) (count_pos_of_spawned (env.cause.orig_sound t0 horig))⟩⟩
    | none =>
      have hex_fail : ∃ k, obsEq (u k).obs .ackCleanFail = true := by
        cases env.ea2 with
        | inl h => obtain ⟨t, ht⟩ := h; rw [horig] at ht; cases ht
        | inr h => obtain ⟨k, _, hfk⟩ := h; exact ⟨k, by rw [hfk]; rfl⟩
      obtain ⟨kex, hkex⟩ := hex_fail
      obtain ⟨m, hm_b, hm_min⟩ := least_bool (f := fun k => obsEq (u k).obs .ackCleanFail) hkex
      have hm_fail : (u m).obs = .ackCleanFail := obs_beq_true hm_b
      have hm_pos : 0 < m := by
        cases m with
        | zero => rw [hf.1] at hm_fail; cases hm_fail
        | succ _ => exact Nat.zero_lt_succ _
      obtain ⟨k0, rfl⟩ := pos_eq_succ hm_pos
      -- Prove `∀ i < k0 + 2, (u i).obs ≠ .ackExec` WITHOUT any global `consistent` axiom!
      have hnoAck : ∀ i, i < k0 + 2 → (u i).obs ≠ .ackExec := by
        intro i hi ho
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inr heq =>
          rw [heq, hm_fail] at ho; cases ho
        | inl hlt =>
          obtain ⟨t, ht_le, hsp⟩ := env.ackExec_sound i ho
          cases env.cause.complete t hsp with
          | inl h => rw [horig] at h; cases h
          | inr h =>
            obtain ⟨k, hk⟩ := h
            obtain ⟨hretry_k, hk_le_t, _⟩ := env.cause.retry_sound k t hk
            have hfail_k : (u (k + 1)).obs = .ackCleanFail := (policyRep_retry_mp hf k hretry_k).1
            have hk_lt : k + 1 < k0 + 1 := Nat.lt_of_le_of_lt (Nat.le_trans hk_le_t ht_le) hlt
            have hfalse := hm_min (k + 1) hk_lt
            rw [hfail_k] at hfalse; cases hfalse
      have hretry0 : (u (k0 + 1)).act = .issueSpawn :=
        policyRep_retry_mpr hf k0 hnoAck hm_fail (fun i hi hfi => by
          have hfalse := hm_min i hi
          rw [hfi] at hfalse; cases hfalse)
      obtain ⟨t0, ht0⟩ := env.ea4 horig k0 hretry0
      have huniq : ∀ t, (u t).spawned = true → t = t0 := fun t ht => by
        cases env.cause.complete t ht with
        | inl h => rw [horig] at h; cases h
        | inr h =>
          obtain ⟨k, hk⟩ := h
          have hkeq := unique_retry k k0 (env.cause.retry_sound k t hk).1 hretry0
          rw [hkeq, ht0] at hk
          exact (Option.some.inj hk).symm
      have hsafe := count_le_one_of_unique_spawn huniq
      exact ⟨hsafe, ⟨t0 + 1, Nat.le_antisymm (hsafe _)
        (count_pos_of_spawned (env.cause.retry_sound k0 t0 ht0).2.2)⟩⟩
  have hnoFalse : NoFalseOk u := by
    intro n hrep
    cases n with
    | zero => rw [hf.2.1] at hrep; cases hrep
    | succ k =>
      rw [hf.2.2 k, policyRep] at hrep
      cases ha : hasObs .ackExec (history u (k + 2)) with
      | true =>
        obtain ⟨i, hi, ho⟩ := hasObs_history_to_exists .ackExec u (k + 2) ha
        obtain ⟨t, ht_le, hsp⟩ := env.ackExec_sound i ho
        have hpos : 1 ≤ count u (k + 2) :=
          Nat.le_trans (count_pos_of_spawned hsp)
            (count_mono u (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ht_le hi)))
        exact Nat.le_antisymm (hsafe_live.1 (k + 2)) hpos
      | false =>
        rw [ha] at hrep
        change (if false = true then Action.reportOk else _) = Action.reportOk at hrep
        rw [if_neg Bool.false_ne_true] at hrep
        cases hrev : rev (history u (k + 2)) with
        | nil => rw [hrev] at hrep; cases hrep
        | cons x xs =>
          rw [hrev] at hrep
          cases x with
          | ackCleanFail =>
            dsimp only at hrep
            cases hc : hasObs .ackCleanFail xs <;> rw [hc] at hrep <;> cases hrep
          | arrived => cases hrep
          | silent => cases hrep
          | ackExec => cases hrep
  have hliveRep : LiveRep u := by
    obtain ⟨n, hn⟩ := hsafe_live.2
    have hex_sp : ∃ t, (u t).spawned = true := by
      have hpos : 0 < count u n := by rw [hn]; decide
      clear hn
      induction n with
      | zero => cases hpos
      | succ m ih =>
        cases hs : (u m).spawned with
        | true => exact ⟨m, hs⟩
        | false =>
          change 0 < count u m + (if (u m).spawned then 1 else 0) at hpos
          rw [hs] at hpos
          exact ih hpos
    obtain ⟨k, hk⟩ := ea6 hex_sp
    have hk_pos : 0 < k := by
      cases k with
      | zero => rw [hf.1] at hk; cases hk
      | succ _ => exact Nat.zero_lt_succ _
    obtain ⟨j, rfl⟩ := pos_eq_succ hk_pos
    refine ⟨j + 1, ?_⟩
    rw [hf.2.2 j, policyRep]
    have ha : hasObs .ackExec (history u (j + 2)) = true :=
      exists_to_hasObs_history .ackExec u (j + 2) ⟨j + 1, Nat.lt_succ_self _, hk⟩
    rw [if_pos ha]
  exact ⟨hsafe_live.1, hsafe_live.2, hnoFalse, hliveRep⟩

/-! ### Part 4: Non-Vacuity Witness for the `orig = none` Retry Branch -/

private def retryObs : Nat → Obs
  | 0 => .arrived
  | 1 => .ackCleanFail
  | 2 => .ackExec
  | _ + 3 => .silent

private def retrySpawned : Nat → Bool
  | 1 => true
  | _ => false

/-- Non-vacuity witness (`u4_retry_nonvacuous`):
Exhibits a concrete execution where the original attempt fails cleanly (`orig = none`),
`ackCleanFail` arrives at step 1, `policyRep` retries and succeeds at step 1,
`ackExec` arrives at step 2, and `policyRep` reports `Ok` at step 2 — proving the retry
branch of `u4_realizable_with_ea6` is genuinely inhabited. -/
theorem u4_retry_nonvacuous :
    ∃ (u : Stream) (env : WeakEnv u),
      Follows policyRep u ∧ EA6 u ∧ env.cause.orig = none ∧
      (u 1).obs = .ackCleanFail ∧ (u 1).act = .issueSpawn ∧
      (u 2).obs = .ackExec ∧ (u 2).act = .reportOk := by
  let u : Stream := mkStream policyRep retryObs retrySpawned
  have hf : Follows policyRep u := follows_mkStream policyRep retryObs retrySpawned rfl
  have hact1 : (u 1).act = .issueSpawn := rfl
  have hact2 : (u 2).act = .reportOk := rfl
  have hact_gt : ∀ k, (u (k + 2)).act = .reportOk := by
    intro k
    rw [hf.2.2 (k + 1), policyRep]
    have ha : hasObs .ackExec (history u (k + 3)) = true :=
      exists_to_hasObs_history .ackExec u (k + 3) ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k)), rfl⟩
    rw [if_pos ha]
  let hc : Cause u := {
    orig := none
    retryEff := fun k => match k with | 0 => some 1 | _ + 1 => none
    orig_sound := fun _ h => by cases h
    retry_sound := fun k t ht => by
      cases k with
      | zero => cases ht; exact ⟨hact1, Nat.le_refl 1, rfl⟩
      | succ _ => cases ht
    distinct_orig_retry := fun _ _ h => by cases h
    distinct_retries := fun k1 k2 t h1 h2 => by
      cases k1 with
      | zero => cases k2 with | zero => rfl | succ _ => cases h2
      | succ _ => cases h1
    complete := fun t ht => by
      cases t with
      | zero => cases ht
      | succ t' =>
        cases t' with
        | zero => exact Or.inr ⟨0, rfl⟩
        | succ _ => cases ht
  }
  let env : WeakEnv u := {
    cause := hc
    ea1 := fun _ _ _ h => by cases h
    ea2 := Or.inr ⟨1, Nat.zero_lt_succ 0, rfl⟩
    ea3 := fun _ _ _ h => by cases h
    ea4 := fun _ k hk => by
      cases k with
      | zero => exact ⟨1, rfl⟩
      | succ k' =>
        have hr := hact_gt k'
        rw [hr] at hk; cases hk
    ackExec_sound := fun k hk => by
      cases k with
      | zero => cases hk
      | succ k1 =>
        cases k1 with
        | zero => cases hk
        | succ k2 =>
          cases k2 with
          | zero => exact ⟨1, Nat.le_succ 1, rfl⟩
          | succ _ => cases hk
  }
  have hea6 : EA6 u := fun _ => ⟨2, rfl⟩
  exact ⟨u, env, hf, hea6, rfl, rfl, hact1, rfl, hact2⟩

end NLCv2
