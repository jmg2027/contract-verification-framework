import Std
set_option autoImplicit false

/-!
# SlidingWindowU3: Sharp Multi-Request Key Retention Theorem (`U3`)

Formalizes open design decision `U3` (bounded deduplication window size `K` on multi-request
streams) with ZERO axiom dependencies on Lean 4.16.0 and 4.33.1:

1. **`sliding_window_safe`**: Under `BoundedRetryAge K target stream` (every retry of `target`
   arrives after strictly fewer than `K` intervening arrivals since its previous occurrence), a
   bounded FIFO sliding window of capacity `K` provably executes `target` at most once
   (`execCount K target stream ≤ 1`, i.e., `C ≤ 1` across arbitrary finite prefixes of infinite streams).
2. **`sliding_window_age_K_unsafe`**: Sharpness / Impossibility at age `= K`! For EVERY window
   capacity `K : Nat`, the concrete stream `0 :: (rangeFrom 1 K ++ [0])` (length `K + 2`, with
   exactly `K` distinct intervening arrivals `1, 2, ..., K`) forces `execCount K 0 (evictStream K) = 2`
   (`C = 2`) under the capacity-`K` FIFO sliding window.
-/

namespace SlidingWindowU3

/-- Checks whether `id` appears in the finite retention window `win`. -/
def memNat (id : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if id = x then true else memNat id xs

/-- First 0-based index of `id` in `win`, if present. -/
def indexIn (id : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    if id = x then some 0
    else match indexIn id xs with
      | none => none
      | some k => some (k + 1)

/-- Bounded FIFO sliding window update (capacity `K`): retains the `K` most recent arrival keys. -/
def pushWindow (K id : Nat) (win : List Nat) : List Nat :=
  (id :: win).take K

/-- Multi-request stream executor using a capacity-`K` sliding deduplication window.
    Returns `(finalWindow, executionCountForTarget)`. -/
def runStream (K target : Nat) (win : List Nat) : List Nat → List Nat × Nat
  | [] => (win, 0)
  | id :: rest =>
    let hit := memNat id win
    let execNow := if hit then 0 else if id = target then 1 else 0
    let win' := pushWindow K id win
    let res := runStream K target win' rest
    (res.1, execNow + res.2)

/-- Total execution count for `target` on `stream` starting from an empty window. -/
def execCount (K target : Nat) (stream : List Nat) : Nat :=
  (runStream K target [] stream).2

/-- `ValidFrom K target age stream`: tracks distance `age` since the previous occurrence of `target`.
    Whenever `target` reappears, its distance `d` since the previous occurrence must satisfy `d < K`
    (strictly fewer than `K` intervening arrivals), and on its first occurrence `0 < K`. -/
def ValidFrom (K target : Nat) : Option Nat → List Nat → Prop
  | _, [] => True
  | none, id :: rest =>
    if id = target then (0 < K ∧ ValidFrom K target (some 0) rest)
    else ValidFrom K target none rest
  | some d, id :: rest =>
    if id = target then (d < K ∧ ValidFrom K target (some 0) rest)
    else ValidFrom K target (some (d + 1)) rest

/-- Every duplicate retry of `target` in `stream` arrives within age `< K` of its prior occurrence. -/
def BoundedRetryAge (K target : Nat) (stream : List Nat) : Prop :=
  ValidFrom K target none stream

private theorem memNat_of_indexIn {id d : Nat} {win : List Nat}
    (h : indexIn id win = some d) : memNat id win = true := by
  induction win generalizing d with
  | nil => cases h
  | cons x xs ih =>
    rw [indexIn] at h
    rw [memNat]
    by_cases heq : id = x
    · rw [if_pos heq]
    · rw [if_neg heq] at h
      rw [if_neg heq]
      cases hi : indexIn id xs with
      | none => rw [hi] at h; cases h
      | some k => exact ih hi

private theorem indexIn_take {id d K : Nat} {win : List Nat}
    (h : indexIn id win = some d) (hlt : d < K) :
    indexIn id (win.take K) = some d := by
  induction win generalizing d K with
  | nil => cases h
  | cons x xs ih =>
    cases K with
    | zero => cases hlt
    | succ k =>
      change indexIn id (x :: xs.take k) = some d
      rw [indexIn] at h
      rw [indexIn]
      by_cases heq : id = x
      · rw [if_pos heq] at h
        rw [if_pos heq]
        exact h
      · rw [if_neg heq] at h
        rw [if_neg heq]
        cases hi : indexIn id xs with
        | none => rw [hi] at h; cases h
        | some j =>
          rw [hi] at h
          cases h
          have hjlt : j < k := Nat.lt_of_succ_lt_succ hlt
          rw [ih hi hjlt]

private theorem indexIn_push_eq {K target : Nat} (win : List Nat) (hpos : 0 < K) :
    indexIn target (pushWindow K target win) = some 0 := by
  cases K with
  | zero => cases hpos
  | succ k =>
    change indexIn target (target :: win.take k) = some 0
    rw [indexIn, if_pos rfl]

private theorem indexIn_push_ne {K target id j : Nat} {win : List Nat}
    (hne : target ≠ id) (hin : indexIn target win = some j) (hlt : j + 1 < K) :
    indexIn target (pushWindow K id win) = some (j + 1) := by
  cases K with
  | zero => cases hlt
  | succ k =>
    change indexIn target (id :: win.take k) = some (j + 1)
    rw [indexIn, if_neg hne]
    have hjlt : j < k := Nat.lt_of_succ_lt_succ hlt
    rw [indexIn_take hin hjlt]

private def WindowTracks (K target : Nat) (win : List Nat) (d : Nat) : Prop :=
  d < K → ∃ j, j ≤ d ∧ indexIn target win = some j

private theorem runStream_zero_after_first {K target : Nat} (hpos : 0 < K)
    (stream : List Nat) (d : Nat) (win : List Nat)
    (hval : ValidFrom K target (some d) stream)
    (htrack : WindowTracks K target win d) :
    (runStream K target win stream).2 = 0 := by
  induction stream generalizing d win with
  | nil => rfl
  | cons id rest ih =>
    rw [ValidFrom] at hval
    change (if memNat id win then 0 else if id = target then 1 else 0) +
        (runStream K target (pushWindow K id win) rest).2 = 0
    by_cases heq : id = target
    · rw [if_pos heq] at hval
      obtain ⟨hdlt, hval'⟩ := hval
      obtain ⟨j, _, hj⟩ := htrack hdlt
      have hmem : memNat id win = true := by rw [heq]; exact memNat_of_indexIn hj
      have htrack' : WindowTracks K target (pushWindow K id win) 0 := by
        intro _
        refine ⟨0, Nat.le_refl 0, ?_⟩
        rw [heq]
        exact indexIn_push_eq win hpos
      rw [hmem]
      change 0 + (runStream K target (pushWindow K id win) rest).2 = 0
      rw [Nat.zero_add]
      exact ih 0 (pushWindow K id win) hval' htrack'
    · rw [if_neg heq] at hval
      have hne_sym : target ≠ id := fun h => heq h.symm
      have hnow : (if memNat id win then 0 else if id = target then 1 else 0) = 0 := by
        cases memNat id win with
        | true => rfl
        | false => change (if id = target then 1 else 0) = 0; rw [if_neg heq]
      have htrack' : WindowTracks K target (pushWindow K id win) (d + 1) := by
        intro hd1
        have hd : d < K := Nat.lt_trans (Nat.lt_succ_self d) hd1
        obtain ⟨j, hjle, hj⟩ := htrack hd
        have hj1lt : j + 1 < K := Nat.lt_of_le_of_lt (Nat.succ_le_succ hjle) hd1
        exact ⟨j + 1, Nat.succ_le_succ hjle, indexIn_push_ne hne_sym hj hj1lt⟩
      rw [hnow, Nat.zero_add]
      exact ih (d + 1) (pushWindow K id win) hval htrack'

private theorem runStream_le_one_from_none {K target : Nat}
    (stream : List Nat) (win : List Nat)
    (hval : ValidFrom K target none stream) :
    (runStream K target win stream).2 ≤ 1 := by
  induction stream generalizing win with
  | nil => exact Nat.zero_le 1
  | cons id rest ih =>
    rw [ValidFrom] at hval
    change (if memNat id win then 0 else if id = target then 1 else 0) +
        (runStream K target (pushWindow K id win) rest).2 ≤ 1
    by_cases heq : id = target
    · rw [if_pos heq] at hval
      obtain ⟨hpos, hval'⟩ := hval
      have htrack0 : WindowTracks K target (pushWindow K id win) 0 := by
        intro _
        refine ⟨0, Nat.le_refl 0, ?_⟩
        rw [heq]
        exact indexIn_push_eq win hpos
      have hrest0 := runStream_zero_after_first hpos rest 0 (pushWindow K id win) hval' htrack0
      rw [hrest0, Nat.add_zero]
      cases memNat id win with
      | true => exact Nat.zero_le 1
      | false =>
        change (if id = target then 1 else 0) ≤ 1
        rw [if_pos heq]
        exact Nat.le_refl 1
    · rw [if_neg heq] at hval
      have hnow : (if memNat id win then 0 else if id = target then 1 else 0) = 0 := by
        cases memNat id win with
        | true => rfl
        | false => change (if id = target then 1 else 0) = 0; rw [if_neg heq]
      rw [hnow, Nat.zero_add]
      exact ih (pushWindow K id win) hval

/-- Theorem 1 (`sliding_window_safe`):
    If every retry of `target` arrives within age `< K` (`BoundedRetryAge K target stream`),
    then the capacity-`K` FIFO sliding deduplication window guarantees `execCount ≤ 1` (`C ≤ 1`). -/
theorem sliding_window_safe (K target : Nat) (stream : List Nat)
    (hage : BoundedRetryAge K target stream) :
    execCount K target stream ≤ 1 :=
  runStream_le_one_from_none stream [] hage

/-! ### Part 2: Sharp Impossibility at Age `= K` (`C = 2` for EVERY `K : Nat`) -/

/-- Produces `[start, start + 1, ..., start + count - 1]`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

/-- Concrete age-`K` eviction stream for target `0`: `0, 1, 2, ..., K, 0`. -/
def evictStream (K : Nat) : List Nat :=
  0 :: (rangeFrom 1 K ++ [0])

private def prefixAllPos : Nat → List Nat → Prop
  | 0, _ => True
  | _ + 1, [] => True
  | m + 1, x :: xs => 0 < x ∧ prefixAllPos m xs

private theorem memNat_zero_of_prefixAllPos {K : Nat} {xs : List Nat}
    (hlen : xs.length ≤ K) (hpos : prefixAllPos K xs) : memNat 0 xs = false := by
  induction xs generalizing K with
  | nil => rfl
  | cons x tail ih =>
    cases K with
    | zero => cases hlen
    | succ k =>
      obtain ⟨hx, htail⟩ := hpos
      rw [memNat]
      have hne : 0 ≠ x := fun heq => by rw [← heq] at hx; cases hx
      rw [if_neg hne]
      exact ih (Nat.le_of_succ_le_succ hlen) htail

private theorem prefixAllPos_take {m k : Nat} {xs : List Nat}
    (hle : m ≤ k) (hpos : prefixAllPos m xs) : prefixAllPos m (xs.take k) := by
  induction m generalizing k xs with
  | zero => exact True.intro
  | succ m' ih =>
    cases k with
    | zero => cases hle
    | succ k' =>
      cases xs with
      | nil => exact True.intro
      | cons x tail =>
        obtain ⟨hx, htail⟩ := hpos
        exact ⟨hx, ih (Nat.le_of_succ_le_succ hle) htail⟩

private theorem length_take_le (K : Nat) (xs : List Nat) : (xs.take K).length ≤ K := by
  induction xs generalizing K with
  | nil => cases K <;> exact Nat.zero_le _
  | cons x tail ih =>
    cases K with
    | zero => exact Nat.le_refl 0
    | succ k => exact Nat.succ_le_succ (ih k)

private theorem runStream_append (K target : Nat) (win a b : List Nat) :
    runStream K target win (a ++ b) =
      let r1 := runStream K target win a
      let r2 := runStream K target r1.1 b
      (r2.1, r1.2 + r2.2) := by
  induction a generalizing win with
  | nil =>
    change runStream K target win b =
      ((runStream K target win b).1, 0 + (runStream K target win b).2)
    rw [Nat.zero_add]
  | cons id rest ih =>
    change ((runStream K target (pushWindow K id win) (rest ++ b)).1,
            (if memNat id win then 0 else if id = target then 1 else 0) +
              (runStream K target (pushWindow K id win) (rest ++ b)).2) =
           ((runStream K target (runStream K target (pushWindow K id win) rest).1 b).1,
            ((if memNat id win then 0 else if id = target then 1 else 0) +
              (runStream K target (pushWindow K id win) rest).2) +
              (runStream K target (runStream K target (pushWindow K id win) rest).1 b).2)
    rw [ih (pushWindow K id win), Nat.add_assoc]

private theorem runStream_rangeFrom_evicts (K start d m : Nat)
    (hstart : 0 < start) (hle : m + d ≤ K)
    (win : List Nat) (hwlen : win.length ≤ K) (hpos : prefixAllPos m win) :
    let res := runStream K 0 win (rangeFrom start d)
    res.2 = 0 ∧ res.1.length ≤ K ∧ prefixAllPos (m + d) res.1 := by
  induction d generalizing start m win with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨rfl, hwlen, hpos⟩
  | succ d' ih =>
    have hne : start ≠ 0 := fun h => by rw [h] at hstart; cases hstart
    have hnow : (if memNat start win then 0 else if start = 0 then 1 else 0) = 0 := by
      cases memNat start win with
      | true => rfl
      | false => change (if start = 0 then 1 else 0) = 0; rw [if_neg hne]
    have hm_lt : m < K :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d')) m)) hle
    have hwin'_len : (pushWindow K start win).length ≤ K := length_take_le K (start :: win)
    have hwin'_pos : prefixAllPos (m + 1) (pushWindow K start win) := by
      cases K with
      | zero => cases hm_lt
      | succ k =>
        change 0 < start ∧ prefixAllPos m (win.take k)
        exact ⟨hstart, prefixAllPos_take (Nat.le_of_lt_succ hm_lt) hpos⟩
    have hle' : (m + 1) + d' ≤ K := by
      rw [Nat.add_assoc, Nat.add_comm 1 d']
      exact hle
    have hrec := ih (start + 1) (m + 1) (Nat.succ_pos start) hle' (pushWindow K start win) hwin'_len hwin'_pos
    obtain ⟨hcnt, hlen', hpos'⟩ := hrec
    refine ⟨?_, hlen', ?_⟩
    · change (if memNat start win then 0 else if start = 0 then 1 else 0) +
          (runStream K 0 (pushWindow K start win) (rangeFrom (start + 1) d')).2 = 0
      rw [hnow, hcnt]
    · have hsum : (m + 1) + d' = m + (d' + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 d']
      rw [← hsum]
      exact hpos'

/-- Theorem 2 (`sliding_window_age_K_unsafe`):
    Sharpness / Impossibility at age `= K`! For EVERY window capacity `K : Nat`, the stream
    `evictStream K = 0 :: (rangeFrom 1 K ++ [0])` (exactly `K` distinct intervening requests)
    evicts `0` from the capacity-`K` FIFO window and forces `execCount K 0 (evictStream K) = 2` (`C = 2`). -/
theorem sliding_window_age_K_unsafe (K : Nat) :
    execCount K 0 (evictStream K) = 2 := by
  unfold execCount evictStream
  change (if memNat 0 [] then 0 else if (0 : Nat) = 0 then 1 else 0) +
      (runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K ++ [0])).2 = 2
  rw [runStream_append]
  have hfirst : (if memNat 0 [] then 0 else if (0 : Nat) = 0 then 1 else 0) = 1 := rfl
  have hmid := runStream_rangeFrom_evicts K 1 K 0 Nat.zero_lt_one (by rw [Nat.zero_add]; exact Nat.le_refl K)
    (pushWindow K 0 []) (length_take_le K [0]) True.intro
  obtain ⟨hmid0, hmidlen, hmidpos⟩ := hmid
  rw [Nat.zero_add] at hmidpos
  have hmiss : memNat 0 (runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K)).1 = false :=
    memNat_zero_of_prefixAllPos hmidlen hmidpos
  have hlast : (runStream K 0 (runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K)).1 [0]).2 = 1 := by
    change (if memNat 0 (runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K)).1
            then 0 else if (0 : Nat) = 0 then 1 else 0) + 0 = 1
    rw [hmiss]
    rfl
  change (if memNat 0 [] then 0 else if (0 : Nat) = 0 then 1 else 0) +
      ((runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K)).2 +
       (runStream K 0 (runStream K 0 (pushWindow K 0 []) (rangeFrom 1 K)).1 [0]).2) = 2
  rw [hfirst, hmid0, hlast]

end SlidingWindowU3
