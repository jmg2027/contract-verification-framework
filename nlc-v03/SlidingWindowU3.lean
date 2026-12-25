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
3. **Production Multi-Request Ledger (`ProdLedger`, Part 3)**:
   Separates non-evictable `pinned` rows (`Intent` / `Started` / `Quarantined`) from bounded
   monotonic-TTL `closed` receipt rows (`(req_id, closedAt)`) with **read-only (0-write) hits**
   and **fail-closed `EBUSY` backpressure** at capacity `Kmax`:
   - **`prod_ledger_readonly_ttl_safe`**: Monotonic timestamps + retry within `< ttl` of finish
     guarantees `C ≤ 1` with **0 write-on-hit refreshes**.
   - **`prod_ledger_pinned_active_never_reexecutes`**: Active / Quarantined (`pinned`) rows are
     never evicted and never re-executed under arbitrary traffic, TTL jumps, or `Kmax` overflow.
   - **`prod_ledger_backpressure_never_evicts_unexpired`**: Fail-closed `EBUSY` backpressure never
     evicts an unexpired closed receipt, and every hit leaves the ledger state bit-for-bit unchanged.
   - **`prod_ledger_force_evict_unsafe`**: Dropping fail-closed backpressure in favor of force-eviction
     on `Kmax` overflow produces a concrete `C = 2` counterexample for EVERY `Kmax : Nat` and `ttl > 0`
     even at zero retry delay (`0 < ttl`).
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

/-! ### Part 3: Production Multi-Request Ledger (Pinned Active/Quarantined + Read-Only TTL + Fail-Closed `EBUSY`) -/

/-- Production SQLite multi-request ledger state:
    - `pinned`: non-evictable `Intent` / `Started` / `Quarantined` keys (NEVER evicted).
    - `closed`: bounded `Terminal` receipt rows `(req_id, closedAt)` subject to monotonic-TTL
      pruning (`ts ≥ closedAt + ttl`) and fail-closed `EBUSY` backpressure at capacity `Kmax`. -/
structure ProdLedger where
  pinned : List Nat
  closed : List (Nat × Nat)

/-- Events on the production multi-request ledger. -/
inductive LedgerEvent where
  | arrive     (id ts : Nat)
  | finish     (id ts : Nat)
  | quarantine (id : Nat)

/-- Empty initial production ledger. -/
def emptyProdLedger : ProdLedger := { pinned := [], closed := [] }

/-- Checks whether `id` has an unexpired (`now < closedAt + ttl`) receipt in `closed`. -/
def memFreshClosed (ttl now id : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, tF) :: rest =>
    if id = k then
      if now < tF + ttl then true else memFreshClosed ttl now id rest
    else
      memFreshClosed ttl now id rest

/-- Checks whether `(id, tF)` is present in `closed`. -/
def inClosed (id tF : Nat) : List (Nat × Nat) → Prop
  | [] => False
  | (k, t) :: rest => (id = k ∧ tF = t) ∨ inClosed id tF rest

/-- Removes only expired entries (`tF + ttl ≤ now`); NEVER evicts an unexpired entry. -/
def pruneExpired (ttl now : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, tF) :: rest =>
    if now < tF + ttl then (k, tF) :: pruneExpired ttl now rest
    else pruneExpired ttl now rest

/-- Removes `id` from `pinned` upon clean `finish`. -/
def removeKey (id : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if id = x then removeKey id xs else x :: removeKey id xs

/-- Safe production ledger step with:
    1. **Read-only hits** (`st` returned literally unchanged on `pinned` or fresh `closed` hit — 0 WAL writes),
    2. **Fail-closed `EBUSY` backpressure** when unexpired `closed.length ≥ Kmax` (0 executions, 0 evictions),
    3. **Permanent pinning** for `Active` and `Quarantined` keys. -/
def stepProd (Kmax ttl target : Nat) (st : ProdLedger) (ev : LedgerEvent) : ProdLedger × Nat :=
  match ev with
  | .arrive id ts =>
    if memNat id st.pinned then
      (st, 0)
    else if memFreshClosed ttl ts id st.closed then
      (st, 0)
    else if Kmax ≤ (pruneExpired ttl ts st.closed).length then
      (ProdLedger.mk st.pinned (pruneExpired ttl ts st.closed), 0)
    else
      (ProdLedger.mk (id :: st.pinned) (pruneExpired ttl ts st.closed),
        if id = target then 1 else 0)
  | .finish id ts =>
    if memNat id st.pinned then
      (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed), 0)
    else
      (st, 0)
  | .quarantine _ =>
    (st, 0)

/-- Runs a trace of `LedgerEvent`s on the production ledger and returns `(finalState, targetExecCount)`. -/
def runProd (Kmax ttl target : Nat) (st : ProdLedger) : List LedgerEvent → ProdLedger × Nat
  | [] => (st, 0)
  | ev :: rest =>
    let stepRes := stepProd Kmax ttl target st ev
    let tailRes := runProd Kmax ttl target stepRes.1 rest
    (tailRes.1, stepRes.2 + tailRes.2)

/-- Total execution count of `target` from `emptyProdLedger`. -/
def execCountProd (Kmax ttl target : Nat) (evs : List LedgerEvent) : Nat :=
  (runProd Kmax ttl target emptyProdLedger evs).2

/-- Tracks target lifecycle phase for trace validity:
    - `unseen`: target not yet closed,
    - `closedAt tF`: target finished at timestamp `tF` (all subsequent retries of `target` must arrive at `ts < tF + ttl`). -/
inductive TargetPhase where
  | unseen
  | closedAt (tF : Nat)

/-- Trace precondition for `prod_ledger_readonly_ttl_safe`:
    1. Timestamps on `arrive` and `finish` are monotonically non-decreasing (`now ≤ ts`).
    2. Once `target` finishes at `tF`, every subsequent `.arrive target ts` arrives strictly within
       `< ttl` of `tF` (`ts < tF + ttl`).
    3. `finish target ts` does not happen a second time after `target` is already closed (well-formed lifecycle). -/
def ProdValidFrom (ttl target : Nat) (now : Nat) (phase : TargetPhase) : List LedgerEvent → Prop
  | [] => True
  | ev :: rest =>
    match ev with
    | .arrive id ts =>
      now ≤ ts ∧
      match phase with
      | .unseen => ProdValidFrom ttl target ts .unseen rest
      | .closedAt tF =>
        if id = target then
          ts < tF + ttl ∧ ProdValidFrom ttl target ts (.closedAt tF) rest
        else
          ProdValidFrom ttl target ts (.closedAt tF) rest
    | .finish id ts =>
      now ≤ ts ∧
      match phase with
      | .unseen =>
        if id = target then
          ProdValidFrom ttl target ts (.closedAt ts) rest
        else
          ProdValidFrom ttl target ts .unseen rest
      | .closedAt tF =>
        id ≠ target ∧ ProdValidFrom ttl target ts (.closedAt tF) rest
    | .quarantine _ =>
      ProdValidFrom ttl target now phase rest

/-- Every retry of `target` after completion arrives within `< ttl` under monotonic timestamps. -/
def ValidProdTrace (ttl target : Nat) (evs : List LedgerEvent) : Prop :=
  ProdValidFrom ttl target 0 .unseen evs

private theorem memFreshClosed_of_inClosed {ttl now id tF : Nat} {xs : List (Nat × Nat)}
    (hin : inClosed id tF xs) (hfresh : now < tF + ttl) :
    memFreshClosed ttl now id xs = true := by
  induction xs with
  | nil => cases hin
  | cons p rest ih =>
    obtain ⟨k, t⟩ := p
    rw [memFreshClosed]
    rw [inClosed] at hin
    by_cases heq : id = k
    · rw [if_pos heq]
      cases hin with
      | inl hp =>
        obtain ⟨_, ht⟩ := hp
        rw [← ht]
        rw [if_pos hfresh]
      | inr htail =>
        by_cases hnow : now < t + ttl
        · rw [if_pos hnow]
        · rw [if_neg hnow]
          exact ih htail
    · rw [if_neg heq]
      cases hin with
      | inl hp => exact False.elim (heq hp.1)
      | inr htail => exact ih htail

private theorem inClosed_pruneExpired {ttl now id tF : Nat} {xs : List (Nat × Nat)}
    (hin : inClosed id tF xs) (hfresh : now < tF + ttl) :
    inClosed id tF (pruneExpired ttl now xs) := by
  induction xs with
  | nil => cases hin
  | cons p rest ih =>
    obtain ⟨k, t⟩ := p
    rw [pruneExpired]
    rw [inClosed] at hin
    cases hin with
    | inl hp =>
      obtain ⟨hk, ht⟩ := hp
      rw [← ht]
      rw [if_pos hfresh]
      exact Or.inl ⟨hk, rfl⟩
    | inr htail =>
      by_cases hcur : now < t + ttl
      · rw [if_pos hcur]
        exact Or.inr (ih htail)
      · rw [if_neg hcur]
        exact ih htail

private theorem memNat_removeKey_ne {target id : Nat} (hne : target ≠ id) (xs : List Nat)
    (hmem : memNat target xs = true) :
    memNat target (removeKey id xs) = true := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rw [memNat] at hmem
    rw [removeKey]
    by_cases hix : id = x
    · rw [if_pos hix]
      have htx : target ≠ x := fun h => hne (h.trans hix.symm)
      rw [if_neg htx] at hmem
      exact ih hmem
    · rw [if_neg hix]
      rw [memNat]
      by_cases htx : target = x
      · rw [if_pos htx]
      · rw [if_neg htx] at hmem
        rw [if_neg htx]
        exact ih hmem

private theorem memNat_cons_other {target id : Nat} (xs : List Nat)
    (hmem : memNat target xs = true) :
    memNat target (id :: xs) = true := by
  rw [memNat]
  by_cases h : target = id
  · rw [if_pos h]
  · rw [if_neg h]
    exact hmem


private theorem stepProd_arrive_ne_snd {Kmax ttl target id ts : Nat} {st : ProdLedger}
    (hne : id ≠ target) :
    (stepProd Kmax ttl target st (.arrive id ts)).2 = 0 := by
  rw [stepProd]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

private theorem stepProd_arrive_closed_preserves {Kmax ttl target id ts k tF : Nat} {st : ProdLedger}
    (hin : inClosed k tF st.closed) (hfresh : ts < tF + ttl) :
    inClosed k tF (stepProd Kmax ttl target st (.arrive id ts)).1.closed := by
  rw [stepProd]
  split
  · exact hin
  · split
    · exact hin
    · split
      · exact inClosed_pruneExpired hin hfresh
      · exact inClosed_pruneExpired hin hfresh

private theorem stepProd_arrive_pinned_preserves {Kmax ttl target id ts : Nat} {st : ProdLedger}
    (hpin : memNat target st.pinned = true) :
    memNat target (stepProd Kmax ttl target st (.arrive id ts)).1.pinned = true := by
  rw [stepProd]
  split
  · exact hpin
  · split
    · exact hpin
    · split
      · exact hpin
      · exact memNat_cons_other st.pinned hpin

private theorem stepProd_arrive_hit {Kmax ttl target id ts : Nat} {st : ProdLedger}
    (hhit : memNat id st.pinned = true ∨ memFreshClosed ttl ts id st.closed = true) :
    stepProd Kmax ttl target st (.arrive id ts) = (st, 0) := by
  rw [stepProd]
  cases hhit with
  | inl hpin =>
    rw [if_pos hpin]
  | inr hcl =>
    by_cases hpin : memNat id st.pinned = true
    · rw [if_pos hpin]
    · rw [if_neg hpin, if_pos hcl]

private theorem stepProd_finish_snd (Kmax ttl target id ts : Nat) (st : ProdLedger) :
    (stepProd Kmax ttl target st (.finish id ts)).2 = 0 := by
  rw [stepProd]
  split
  · rfl
  · rfl

private theorem stepProd_finish_closed_preserves {Kmax ttl target id ts k tF : Nat} {st : ProdLedger}
    (hin : inClosed k tF st.closed) (hfresh : ts < tF + ttl) :
    inClosed k tF (stepProd Kmax ttl target st (.finish id ts)).1.closed := by
  rw [stepProd]
  split
  · exact Or.inr (inClosed_pruneExpired hin hfresh)
  · exact hin

private theorem stepProd_finish_pinned_preserves {Kmax ttl target id ts : Nat} {st : ProdLedger}
    (hne : target ≠ id) (hpin : memNat target st.pinned = true) :
    memNat target (stepProd Kmax ttl target st (.finish id ts)).1.pinned = true := by
  rw [stepProd]
  split
  · exact memNat_removeKey_ne hne st.pinned hpin
  · exact hpin

private theorem runProd_zero_when_closed {Kmax ttl target : Nat}
    (evs : List LedgerEvent) (now tF : Nat) (st : ProdLedger)
    (hval : ProdValidFrom ttl target now (.closedAt tF) evs)
    (htrack : now < tF + ttl → inClosed target tF st.closed) :
    (runProd Kmax ttl target st evs).2 = 0 := by
  induction evs generalizing now st with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨hmono, hcase⟩ := hval
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 = 0
      by_cases heq : id = target
      · rw [if_pos heq] at hcase
        obtain ⟨hfresh, hrest⟩ := hcase
        have hin : inClosed target tF st.closed := htrack (Nat.lt_of_le_of_lt hmono hfresh)
        have hcl : memFreshClosed ttl ts id st.closed = true := by
          rw [heq]; exact memFreshClosed_of_inClosed hin hfresh
        rw [stepProd_arrive_hit (Or.inr hcl)]
        change 0 + (runProd Kmax ttl target st rest).2 = 0
        rw [Nat.zero_add]
        exact ih ts st hrest (fun _ => hin)
      · rw [if_neg heq] at hcase
        rw [stepProd_arrive_ne_snd heq, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.arrive id ts)).1 hcase (fun hts =>
          stepProd_arrive_closed_preserves (htrack (Nat.lt_of_le_of_lt hmono hts)) hts)
    | finish id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨hmono, _, hrest⟩ := hval
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 = 0
      rw [stepProd_finish_snd, Nat.zero_add]
      exact ih ts (stepProd Kmax ttl target st (.finish id ts)).1 hrest (fun hts =>
        stepProd_finish_closed_preserves (htrack (Nat.lt_of_le_of_lt hmono hts)) hts)
    | quarantine _ =>
      rw [ProdValidFrom] at hval
      change 0 + (runProd Kmax ttl target st rest).2 = 0
      rw [Nat.zero_add]
      exact ih now st hval htrack

private theorem runProd_zero_when_pinned {Kmax ttl target : Nat}
    (evs : List LedgerEvent) (now : Nat) (st : ProdLedger)
    (hval : ProdValidFrom ttl target now .unseen evs)
    (hpin : memNat target st.pinned = true) :
    (runProd Kmax ttl target st evs).2 = 0 := by
  induction evs generalizing now st with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hrest⟩ := hval
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 = 0
      by_cases heq : id = target
      · have hmem_id : memNat id st.pinned = true := by rw [heq]; exact hpin
        rw [stepProd_arrive_hit (Or.inl hmem_id)]
        change 0 + (runProd Kmax ttl target st rest).2 = 0
        rw [Nat.zero_add]
        exact ih ts st hrest hpin
      · rw [stepProd_arrive_ne_snd heq, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.arrive id ts)).1 hrest
          (stepProd_arrive_pinned_preserves hpin)
    | finish id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hcase⟩ := hval
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 = 0
      by_cases heq : id = target
      · rw [if_pos heq] at hcase
        have hmem_id : memNat id st.pinned = true := by rw [heq]; exact hpin
        have hstep : stepProd Kmax ttl target st (.finish id ts) =
            (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed), 0) := by
          rw [stepProd, if_pos hmem_id]
        rw [hstep]
        change 0 + (runProd Kmax ttl target
            (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed)) rest).2 = 0
        rw [Nat.zero_add]
        exact runProd_zero_when_closed rest ts ts
          (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed))
          hcase (fun _ => Or.inl ⟨heq.symm, rfl⟩)
      · rw [if_neg heq] at hcase
        rw [stepProd_finish_snd, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.finish id ts)).1 hcase
          (stepProd_finish_pinned_preserves (fun h => heq h.symm) hpin)
    | quarantine _ =>
      rw [ProdValidFrom] at hval
      change 0 + (runProd Kmax ttl target st rest).2 = 0
      rw [Nat.zero_add]
      exact ih now st hval hpin

private theorem runProd_zero_when_pinned_closed {Kmax ttl target : Nat}
    (evs : List LedgerEvent) (now tF : Nat) (st : ProdLedger)
    (hval : ProdValidFrom ttl target now (.closedAt tF) evs)
    (hpin : memNat target st.pinned = true) :
    (runProd Kmax ttl target st evs).2 = 0 := by
  induction evs generalizing now st with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hcase⟩ := hval
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 = 0
      by_cases heq : id = target
      · rw [if_pos heq] at hcase
        have hmem_id : memNat id st.pinned = true := by rw [heq]; exact hpin
        rw [stepProd_arrive_hit (Or.inl hmem_id)]
        change 0 + (runProd Kmax ttl target st rest).2 = 0
        rw [Nat.zero_add]
        exact ih ts st hcase.2 hpin
      · rw [if_neg heq] at hcase
        rw [stepProd_arrive_ne_snd heq, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.arrive id ts)).1 hcase
          (stepProd_arrive_pinned_preserves hpin)
    | finish id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hne, hrest⟩ := hval
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 = 0
      rw [stepProd_finish_snd, Nat.zero_add]
      exact ih ts (stepProd Kmax ttl target st (.finish id ts)).1 hrest
        (stepProd_finish_pinned_preserves (fun h => hne h.symm) hpin)
    | quarantine _ =>
      rw [ProdValidFrom] at hval
      change 0 + (runProd Kmax ttl target st rest).2 = 0
      rw [Nat.zero_add]
      exact ih now st hval hpin

private theorem runProd_le_one_from_closed_any {Kmax ttl target : Nat}
    (evs : List LedgerEvent) (now tF : Nat) (st : ProdLedger)
    (hval : ProdValidFrom ttl target now (.closedAt tF) evs) :
    (runProd Kmax ttl target st evs).2 ≤ 1 := by
  induction evs generalizing now st with
  | nil => exact Nat.zero_le 1
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hcase⟩ := hval
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 ≤ 1
      by_cases heq : id = target
      · rw [if_pos heq] at hcase
        rw [stepProd]
        split
        · change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
          rw [Nat.zero_add]; exact ih ts st hcase.2
        · split
          · change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
            rw [Nat.zero_add]; exact ih ts st hcase.2
          · split
            · change 0 + (runProd Kmax ttl target
                (ProdLedger.mk st.pinned (pruneExpired ttl ts st.closed)) rest).2 ≤ 1
              rw [Nat.zero_add]
              exact ih ts (ProdLedger.mk st.pinned (pruneExpired ttl ts st.closed)) hcase.2
            · have hpin_new : memNat target (id :: st.pinned) = true := by
                rw [memNat, if_pos heq.symm]
              have hrest0 := runProd_zero_when_pinned_closed (Kmax := Kmax) rest ts tF
                (ProdLedger.mk (id :: st.pinned) (pruneExpired ttl ts st.closed)) hcase.2 hpin_new
              change 1 +
                (runProd Kmax ttl target
                  (ProdLedger.mk (id :: st.pinned) (pruneExpired ttl ts st.closed)) rest).2 ≤ 1
              rw [hrest0]
              exact Nat.le_refl 1
      · rw [if_neg heq] at hcase
        rw [stepProd_arrive_ne_snd heq, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.arrive id ts)).1 hcase
    | finish id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, _, hrest⟩ := hval
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 ≤ 1
      rw [stepProd_finish_snd, Nat.zero_add]
      exact ih ts (stepProd Kmax ttl target st (.finish id ts)).1 hrest
    | quarantine _ =>
      rw [ProdValidFrom] at hval
      change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
      rw [Nat.zero_add]
      exact ih now st hval

private theorem runProd_le_one_unseen {Kmax ttl target : Nat}
    (evs : List LedgerEvent) (now : Nat) (st : ProdLedger)
    (hval : ProdValidFrom ttl target now .unseen evs) :
    (runProd Kmax ttl target st evs).2 ≤ 1 := by
  induction evs generalizing now st with
  | nil => exact Nat.zero_le 1
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hrest⟩ := hval
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 ≤ 1
      by_cases heq : id = target
      · rw [stepProd]
        split
        · change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
          rw [Nat.zero_add]; exact ih ts st hrest
        · split
          · change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
            rw [Nat.zero_add]; exact ih ts st hrest
          · split
            · change 0 + (runProd Kmax ttl target
                (ProdLedger.mk st.pinned (pruneExpired ttl ts st.closed)) rest).2 ≤ 1
              rw [Nat.zero_add]
              exact ih ts (ProdLedger.mk st.pinned (pruneExpired ttl ts st.closed)) hrest
            · have hpin_new : memNat target (id :: st.pinned) = true := by
                rw [memNat, if_pos heq.symm]
              have hrest0 := runProd_zero_when_pinned (Kmax := Kmax) rest ts
                (ProdLedger.mk (id :: st.pinned) (pruneExpired ttl ts st.closed)) hrest hpin_new
              change 1 +
                (runProd Kmax ttl target
                  (ProdLedger.mk (id :: st.pinned) (pruneExpired ttl ts st.closed)) rest).2 ≤ 1
              rw [hrest0]
              exact Nat.le_refl 1
      · rw [stepProd_arrive_ne_snd heq, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.arrive id ts)).1 hrest
    | finish id ts =>
      rw [ProdValidFrom] at hval
      obtain ⟨_, hcase⟩ := hval
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 ≤ 1
      by_cases heq : id = target
      · rw [if_pos heq] at hcase
        rw [stepProd]
        split
        · change 0 + (runProd Kmax ttl target
            (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed)) rest).2 ≤ 1
          rw [Nat.zero_add]
          have h0 := runProd_zero_when_closed (Kmax := Kmax) rest ts ts
            (ProdLedger.mk (removeKey id st.pinned) ((id, ts) :: pruneExpired ttl ts st.closed))
            hcase (fun _ => Or.inl ⟨heq.symm, rfl⟩)
          rw [h0]
          exact Nat.zero_le 1
        · change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
          rw [Nat.zero_add]
          exact runProd_le_one_from_closed_any rest ts ts st hcase
      · rw [if_neg heq] at hcase
        rw [stepProd_finish_snd, Nat.zero_add]
        exact ih ts (stepProd Kmax ttl target st (.finish id ts)).1 hcase
    | quarantine _ =>
      rw [ProdValidFrom] at hval
      change 0 + (runProd Kmax ttl target st rest).2 ≤ 1
      rw [Nat.zero_add]
      exact ih now st hval

/-- Theorem 3 (`prod_ledger_readonly_ttl_safe`):
    Under monotonic timestamps and retry delay strictly `< ttl` after `finish`, the production
    multi-request ledger (pinned Active/Quarantined + read-only 0-write hits + fail-closed `EBUSY`
    backpressure) guarantees `execCountProd Kmax ttl target evs ≤ 1` (`C ≤ 1`) for EVERY capacity
    `Kmax : Nat` and EVERY `ttl : Nat`. -/
theorem prod_ledger_readonly_ttl_safe (Kmax ttl target : Nat) (evs : List LedgerEvent)
    (hval : ValidProdTrace ttl target evs) :
    execCountProd Kmax ttl target evs ≤ 1 :=
  runProd_le_one_unseen evs 0 emptyProdLedger hval

/-- Predicate stating that `evs` contains no `.finish target _` event (i.e. `target` stays
    in-flight `Active` or permanently `Quarantined`). -/
def NoFinishFor (target : Nat) : List LedgerEvent → Prop
  | [] => True
  | .finish id _ :: rest => id ≠ target ∧ NoFinishFor target rest
  | .arrive _ _ :: rest => NoFinishFor target rest
  | .quarantine _ :: rest => NoFinishFor target rest

/-- Theorem 4 (`prod_ledger_pinned_active_never_reexecutes`):
    While `target` is in `pinned` (Active `Intent`/`Started` or permanently `Quarantined`),
    arbitrary intervening arrivals, quarantines, timestamp jumps, or `Kmax` overflow NEVER evict
    `target` from `pinned` and NEVER cause a second execution (`execCount = 0`). -/
theorem prod_ledger_pinned_active_never_reexecutes (Kmax ttl target : Nat)
    (st : ProdLedger) (evs : List LedgerEvent)
    (hpin : memNat target st.pinned = true)
    (hnofin : NoFinishFor target evs) :
    (runProd Kmax ttl target st evs).2 = 0 ∧
    memNat target (runProd Kmax ttl target st evs).1.pinned = true := by
  induction evs generalizing st with
  | nil => exact ⟨rfl, hpin⟩
  | cons ev rest ih =>
    cases ev with
    | arrive id ts =>
      rw [NoFinishFor] at hnofin
      change (stepProd Kmax ttl target st (.arrive id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).2 = 0 ∧
        memNat target (runProd Kmax ttl target (stepProd Kmax ttl target st (.arrive id ts)).1 rest).1.pinned = true
      by_cases heq : id = target
      · have hmem_id : memNat id st.pinned = true := by rw [heq]; exact hpin
        rw [stepProd_arrive_hit (Or.inl hmem_id)]
        obtain ⟨h0, hp⟩ := ih st hpin hnofin
        exact ⟨by change 0 + (runProd Kmax ttl target st rest).2 = 0; rw [Nat.zero_add]; exact h0, hp⟩
      · obtain ⟨h0, hp⟩ := ih (stepProd Kmax ttl target st (.arrive id ts)).1
          (stepProd_arrive_pinned_preserves hpin) hnofin
        exact ⟨by rw [stepProd_arrive_ne_snd heq, Nat.zero_add]; exact h0, hp⟩
    | finish id ts =>
      rw [NoFinishFor] at hnofin
      obtain ⟨hne, hrest⟩ := hnofin
      change (stepProd Kmax ttl target st (.finish id ts)).2 +
          (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).2 = 0 ∧
        memNat target (runProd Kmax ttl target (stepProd Kmax ttl target st (.finish id ts)).1 rest).1.pinned = true
      obtain ⟨h0, hp⟩ := ih (stepProd Kmax ttl target st (.finish id ts)).1
        (stepProd_finish_pinned_preserves (fun h => hne h.symm) hpin) hrest
      exact ⟨by rw [stepProd_finish_snd, Nat.zero_add]; exact h0, hp⟩
    | quarantine _ =>
      rw [NoFinishFor] at hnofin
      obtain ⟨h0, hp⟩ := ih st hpin hnofin
      exact ⟨by change 0 + (runProd Kmax ttl target st rest).2 = 0; rw [Nat.zero_add]; exact h0, hp⟩

/-- Theorem 5 (`prod_ledger_backpressure_never_evicts_unexpired`):
    On EVERY `.arrive id ts` step (even when `closed` has reached capacity `Kmax`):
    1. Every unexpired receipt `(k, tF)` (`ts < tF + ttl`) is preserved in `closed` (NEVER evicted).
    2. Whenever `id` hits `pinned` or fresh `closed`, the step is strictly **read-only** (`st' = st`, `0` writes). -/
theorem prod_ledger_backpressure_never_evicts_unexpired (Kmax ttl target id ts : Nat)
    (st : ProdLedger) :
    (∀ k tF, inClosed k tF st.closed → ts < tF + ttl →
      inClosed k tF (stepProd Kmax ttl target st (.arrive id ts)).1.closed) ∧
    ((memNat id st.pinned = true ∨ memFreshClosed ttl ts id st.closed = true) →
      stepProd Kmax ttl target st (.arrive id ts) = (st, 0)) :=
  ⟨fun _ _ hin hfresh => stepProd_arrive_closed_preserves hin hfresh,
   fun hhit => stepProd_arrive_hit hhit⟩

/-! ### Part 4: Unsafe Force-Eviction Counterexample (`C = 2` even at Zero Retry Delay `0 < ttl`) -/

/-- Anti-pattern ledger step: drops fail-closed `EBUSY` backpressure and instead force-evicts
    unexpired closed rows via `.take Kmax` to stay within capacity `Kmax`. -/
def stepUnsafeForceEvict (Kmax ttl target : Nat) (st : ProdLedger) (ev : LedgerEvent) :
    ProdLedger × Nat :=
  match ev with
  | .arrive id ts =>
    if memNat id st.pinned then
      (st, 0)
    else if memFreshClosed ttl ts id st.closed then
      (st, 0)
    else
      let closed1 := pruneExpired ttl ts st.closed
      let execNow := if id = target then 1 else 0
      (ProdLedger.mk (id :: st.pinned) closed1, execNow)
  | .finish id ts =>
    if memNat id st.pinned then
      let pinned1 := removeKey id st.pinned
      let closed1 := pruneExpired ttl ts st.closed
      (ProdLedger.mk pinned1 (((id, ts) :: closed1).take Kmax), 0)
    else
      (st, 0)
  | .quarantine _ =>
    (st, 0)

def runUnsafeForceEvict (Kmax ttl target : Nat) (st : ProdLedger) : List LedgerEvent → ProdLedger × Nat
  | [] => (st, 0)
  | ev :: rest =>
    let stepRes := stepUnsafeForceEvict Kmax ttl target st ev
    let tailRes := runUnsafeForceEvict Kmax ttl target stepRes.1 rest
    (tailRes.1, stepRes.2 + tailRes.2)

def execCountUnsafe (Kmax ttl target : Nat) (evs : List LedgerEvent) : Nat :=
  (runUnsafeForceEvict Kmax ttl target emptyProdLedger evs).2

/-- Generates `[arrive start 0, finish start 0, ..., arrive (start+count-1) 0, finish (start+count-1) 0]`. -/
def arriveFinishRange (start : Nat) : Nat → List LedgerEvent
  | 0 => []
  | n + 1 => .arrive start 0 :: .finish start 0 :: arriveFinishRange (start + 1) n

/-- Concrete zero-delay overflow trace for target `0`:
    `arrive 0 0, finish 0 0`, followed by `Kmax` distinct completed requests `1..Kmax` at `ts = 0`,
    followed by a zero-delay retry `arrive 0 0` (delay `0 < ttl`). -/
def overflowTrace (Kmax : Nat) : List LedgerEvent :=
  .arrive 0 0 :: .finish 0 0 :: (arriveFinishRange 1 Kmax ++ [.arrive 0 0])

private def closedPrefixAllPos : Nat → List (Nat × Nat) → Prop
  | 0, _ => True
  | _ + 1, [] => True
  | m + 1, (k, _) :: rest => 0 < k ∧ closedPrefixAllPos m rest

private theorem memFreshClosed_zero_of_allPos {ttl K : Nat} {xs : List (Nat × Nat)}
    (hlen : xs.length ≤ K) (hpos : closedPrefixAllPos K xs) :
    memFreshClosed ttl 0 0 xs = false := by
  induction xs generalizing K with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨k, _⟩ := p
    cases K with
    | zero => cases hlen
    | succ k' =>
      obtain ⟨hk, htail⟩ := hpos
      rw [memFreshClosed]
      have hne : 0 ≠ k := fun heq => by rw [← heq] at hk; cases hk
      rw [if_neg hne]
      exact ih (Nat.le_of_succ_le_succ hlen) htail

private theorem closedPrefixAllPos_take {m k : Nat} {xs : List (Nat × Nat)}
    (hle : m ≤ k) (hpos : closedPrefixAllPos m xs) :
    closedPrefixAllPos m (xs.take k) := by
  induction m generalizing k xs with
  | zero => exact True.intro
  | succ m' ih =>
    cases k with
    | zero => cases hle
    | succ k' =>
      cases xs with
      | nil => exact True.intro
      | cons p tail =>
        obtain ⟨_, _⟩ := p
        obtain ⟨hx, htail⟩ := hpos
        exact ⟨hx, ih (Nat.le_of_succ_le_succ hle) htail⟩

private theorem length_take_closed_le (K : Nat) (xs : List (Nat × Nat)) :
    (xs.take K).length ≤ K := by
  induction xs generalizing K with
  | nil => cases K <;> exact Nat.zero_le _
  | cons _ tail ih =>
    cases K with
    | zero => exact Nat.le_refl 0
    | succ k => exact Nat.succ_le_succ (ih k)

private theorem pruneExpired_zero_of_allZero {ttl : Nat} (httl : 0 < ttl) (xs : List (Nat × Nat))
    (hall : ∀ p, p ∈ xs → p.2 = 0) :
    pruneExpired ttl 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, t⟩ := p
    have ht0 : t = 0 := hall (k, t) (List.Mem.head _)
    rw [pruneExpired, ht0, Nat.zero_add, if_pos httl]
    exact congrArg (List.cons (k, 0)) (ih (fun q hq => hall q (List.Mem.tail _ hq)))

private theorem mem_take_subset {α : Type} (k : Nat) {xs : List α} {p : α}
    (hp : p ∈ xs.take k) : p ∈ xs := by
  induction xs generalizing k with
  | nil => cases k <;> cases hp
  | cons _ rest ih =>
    cases k with
    | zero => cases hp
    | succ k' =>
      cases hp with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (ih k' h)

private theorem runUnsafe_append (Kmax ttl target : Nat) (st : ProdLedger)
    (a b : List LedgerEvent) :
    runUnsafeForceEvict Kmax ttl target st (a ++ b) =
      let r1 := runUnsafeForceEvict Kmax ttl target st a
      let r2 := runUnsafeForceEvict Kmax ttl target r1.1 b
      (r2.1, r1.2 + r2.2) := by
  induction a generalizing st with
  | nil =>
    change runUnsafeForceEvict Kmax ttl target st b =
      ((runUnsafeForceEvict Kmax ttl target st b).1, 0 + (runUnsafeForceEvict Kmax ttl target st b).2)
    rw [Nat.zero_add]
  | cons ev rest ih =>
    change ((runUnsafeForceEvict Kmax ttl target (stepUnsafeForceEvict Kmax ttl target st ev).1 (rest ++ b)).1,
            (stepUnsafeForceEvict Kmax ttl target st ev).2 +
              (runUnsafeForceEvict Kmax ttl target (stepUnsafeForceEvict Kmax ttl target st ev).1 (rest ++ b)).2) =
           ((runUnsafeForceEvict Kmax ttl target
              (runUnsafeForceEvict Kmax ttl target (stepUnsafeForceEvict Kmax ttl target st ev).1 rest).1 b).1,
            ((stepUnsafeForceEvict Kmax ttl target st ev).2 +
              (runUnsafeForceEvict Kmax ttl target (stepUnsafeForceEvict Kmax ttl target st ev).1 rest).2) +
              (runUnsafeForceEvict Kmax ttl target
                (runUnsafeForceEvict Kmax ttl target (stepUnsafeForceEvict Kmax ttl target st ev).1 rest).1 b).2)
    rw [ih (stepUnsafeForceEvict Kmax ttl target st ev).1, Nat.add_assoc]

private def allKeysLt (bound : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (k, _) :: rest => k < bound ∧ allKeysLt bound rest

private theorem memFreshClosed_false_of_allKeysLt {ttl now id : Nat} {xs : List (Nat × Nat)}
    (hlt : allKeysLt id xs) : memFreshClosed ttl now id xs = false := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, _⟩ := p
    obtain ⟨hk, hrest⟩ := hlt
    rw [memFreshClosed]
    have hne : id ≠ k := fun h => by rw [h] at hk; exact Nat.lt_irrefl k hk
    rw [if_neg hne]
    exact ih hrest

private theorem allKeysLt_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {xs : List (Nat × Nat)}
    (h : allKeysLt b1 xs) : allKeysLt b2 xs := by
  induction xs with
  | nil => exact True.intro
  | cons p rest ih =>
    obtain ⟨_, _⟩ := p
    obtain ⟨hk, hrest⟩ := h
    exact ⟨Nat.lt_of_lt_of_le hk hle, ih hrest⟩

private theorem allKeysLt_take {b k : Nat} {xs : List (Nat × Nat)}
    (h : allKeysLt b xs) : allKeysLt b (xs.take k) := by
  induction xs generalizing k with
  | nil => cases k <;> exact True.intro
  | cons p rest ih =>
    obtain ⟨_, _⟩ := p
    cases k with
    | zero => exact True.intro
    | succ k' =>
      obtain ⟨hx, hrest⟩ := h
      exact ⟨hx, ih hrest⟩

private theorem runUnsafe_range_evicts (Kmax ttl start d m : Nat)
    (httl : 0 < ttl) (hstart : 0 < start) (hle : m + d ≤ Kmax)
    (cl : List (Nat × Nat))
    (hcllen : cl.length ≤ Kmax)
    (hpos : closedPrefixAllPos m cl)
    (hlt : allKeysLt start cl)
    (ht0 : ∀ p, p ∈ cl → p.2 = 0) :
    let res := runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (arriveFinishRange start d)
    res.2 = 0 ∧ res.1.pinned = [] ∧ res.1.closed.length ≤ Kmax ∧
    closedPrefixAllPos (m + d) res.1.closed := by
  induction d generalizing start m cl with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨rfl, rfl, hcllen, hpos⟩
  | succ d' ih =>
    have hne : start ≠ 0 := fun h => by rw [h] at hstart; cases hstart
    have hfresh_f : memFreshClosed ttl 0 start cl = false := memFreshClosed_false_of_allKeysLt hlt
    have hprune : pruneExpired ttl 0 cl = cl := pruneExpired_zero_of_allZero httl cl ht0
    have hstep1 : stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0) =
        (ProdLedger.mk [start] cl, 0) := by
      rw [stepUnsafeForceEvict]
      change (if memNat start [] = true then (ProdLedger.mk [] cl, 0) else
              if memFreshClosed ttl 0 start cl = true then (ProdLedger.mk [] cl, 0) else
              (ProdLedger.mk (start :: []) (pruneExpired ttl 0 cl),
                if start = 0 then 1 else 0)) = _
      rw [hfresh_f, hprune, if_neg hne]
      rfl
    have hstep2 : stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [start] cl) (.finish start 0) =
        (ProdLedger.mk [] (((start, 0) :: cl).take Kmax), 0) := by
      rw [stepUnsafeForceEvict]
      have hpin_s : memNat start [start] = true := by rw [memNat, if_pos rfl]
      have hrem_s : removeKey start [start] = [] := by rw [removeKey, if_pos rfl]; rfl
      change (if memNat start [start] = true then
                (ProdLedger.mk (removeKey start [start])
                   (((start, 0) :: pruneExpired ttl 0 cl).take Kmax), 0)
              else (ProdLedger.mk [start] cl, 0)) = _
      rw [hpin_s, hrem_s, hprune]
      rfl
    have hm_lt : m < Kmax :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d')) m)) hle
    have hcl'_len : (((start, 0) :: cl).take Kmax).length ≤ Kmax :=
      length_take_closed_le Kmax ((start, 0) :: cl)
    have hcl'_pos : closedPrefixAllPos (m + 1) (((start, 0) :: cl).take Kmax) := by
      cases Kmax with
      | zero => cases hm_lt
      | succ k =>
        change 0 < start ∧ closedPrefixAllPos m (cl.take k)
        exact ⟨hstart, closedPrefixAllPos_take (Nat.le_of_lt_succ hm_lt) hpos⟩
    have hcl'_lt : allKeysLt (start + 1) (((start, 0) :: cl).take Kmax) :=
      allKeysLt_take ⟨Nat.lt_succ_self start, allKeysLt_mono (Nat.le_succ start) hlt⟩
    have hcl'_t0 : ∀ p, p ∈ ((start, 0) :: cl).take Kmax → p.2 = 0 := by
      intro p hp
      have hmem := mem_take_subset Kmax hp
      cases hmem with
      | head => rfl
      | tail _ htail => exact ht0 p htail
    have hle' : (m + 1) + d' ≤ Kmax := by
      rw [Nat.add_assoc, Nat.add_comm 1 d']; exact hle
    have hrec := ih (start + 1) (m + 1) (Nat.succ_pos start) hle'
      (((start, 0) :: cl).take Kmax) hcl'_len hcl'_pos hcl'_lt hcl'_t0
    obtain ⟨hcnt, hpin_end, hlen_end, hpos_end⟩ := hrec
    have hsum : (m + 1) + d' = m + (d' + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 d']
    change (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).2 +
        ((stepUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).1
            (.finish start 0)).2 +
         (runUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0
              (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).1
              (.finish start 0)).1
            (arriveFinishRange (start + 1) d')).2) = 0 ∧
      (runUnsafeForceEvict Kmax ttl 0
          (stepUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).1
            (.finish start 0)).1
          (arriveFinishRange (start + 1) d')).1.pinned = [] ∧
      (runUnsafeForceEvict Kmax ttl 0
          (stepUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).1
            (.finish start 0)).1
          (arriveFinishRange (start + 1) d')).1.closed.length ≤ Kmax ∧
      closedPrefixAllPos (m + (d' + 1))
        (runUnsafeForceEvict Kmax ttl 0
          (stepUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] cl) (.arrive start 0)).1
            (.finish start 0)).1
          (arriveFinishRange (start + 1) d')).1.closed
    rw [hstep1, hstep2]
    rw [← hsum]
    exact ⟨by rw [Nat.zero_add, Nat.zero_add]; exact hcnt, hpin_end, hlen_end, hpos_end⟩

/-- Theorem 6 (`prod_ledger_force_evict_unsafe`):
    Dropping fail-closed `EBUSY` backpressure in favor of force-eviction on `Kmax` overflow
    breaks `C ≤ 1` immediately: for EVERY `Kmax : Nat` and EVERY `ttl > 0`, `overflowTrace Kmax`
    (all events at timestamp `0`, retry delay `0 < ttl`) forces `execCountUnsafe Kmax ttl 0 = 2` (`C = 2`). -/
theorem prod_ledger_force_evict_unsafe (Kmax ttl : Nat) (httl : 0 < ttl) :
    execCountUnsafe Kmax ttl 0 (overflowTrace Kmax) = 2 := by
  unfold execCountUnsafe overflowTrace
  have h1 : stepUnsafeForceEvict Kmax ttl 0 emptyProdLedger (.arrive 0 0) =
      (ProdLedger.mk [0] [], 1) := rfl
  have h2 : stepUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [0] []) (.finish 0 0) =
      (ProdLedger.mk [] ([(0, 0)].take Kmax), 0) := rfl
  change (stepUnsafeForceEvict Kmax ttl 0 emptyProdLedger (.arrive 0 0)).2 +
      ((stepUnsafeForceEvict Kmax ttl 0
          (stepUnsafeForceEvict Kmax ttl 0 emptyProdLedger (.arrive 0 0)).1 (.finish 0 0)).2 +
       (runUnsafeForceEvict Kmax ttl 0
          (stepUnsafeForceEvict Kmax ttl 0
            (stepUnsafeForceEvict Kmax ttl 0 emptyProdLedger (.arrive 0 0)).1 (.finish 0 0)).1
          (arriveFinishRange 1 Kmax ++ [.arrive 0 0])).2) = 2
  rw [h1, h2]
  change 1 + (0 + (runUnsafeForceEvict Kmax ttl 0
      (ProdLedger.mk [] ([(0, 0)].take Kmax))
      (arriveFinishRange 1 Kmax ++ [.arrive 0 0])).2) = 2
  rw [runUnsafe_append]
  have hcl_lt : allKeysLt 1 ([(0, 0)].take Kmax) :=
    allKeysLt_take ⟨Nat.zero_lt_one, True.intro⟩
  have hcl_t0 : ∀ p, p ∈ [(0, 0)].take Kmax → p.2 = 0 := by
    intro p hp
    cases mem_take_subset Kmax hp with
    | head => rfl
    | tail _ h => cases h
  have hmid := runUnsafe_range_evicts Kmax ttl 1 Kmax 0 httl Nat.zero_lt_one
    (by rw [Nat.zero_add]; exact Nat.le_refl Kmax)
    ([(0, 0)].take Kmax) (length_take_closed_le Kmax [(0, 0)]) True.intro hcl_lt hcl_t0
  obtain ⟨hmid0, hmidpin, hmidlen, hmidpos⟩ := hmid
  rw [Nat.zero_add] at hmidpos
  have hmiss : memFreshClosed ttl 0 0
      (runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] ([(0, 0)].take Kmax))
        (arriveFinishRange 1 Kmax)).1.closed = false :=
    memFreshClosed_zero_of_allPos hmidlen hmidpos
  have hlast : (runUnsafeForceEvict Kmax ttl 0
      (runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] ([(0, 0)].take Kmax))
        (arriveFinishRange 1 Kmax)).1 [.arrive 0 0]).2 = 1 := by
    change (stepUnsafeForceEvict Kmax ttl 0
        (runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] ([(0, 0)].take Kmax))
          (arriveFinishRange 1 Kmax)).1 (.arrive 0 0)).2 + 0 = 1
    rw [stepUnsafeForceEvict]
    rw [hmidpin, hmiss]
    rfl
  change 1 + (0 + ((runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] ([(0, 0)].take Kmax))
      (arriveFinishRange 1 Kmax)).2 +
    (runUnsafeForceEvict Kmax ttl 0
      (runUnsafeForceEvict Kmax ttl 0 (ProdLedger.mk [] ([(0, 0)].take Kmax))
        (arriveFinishRange 1 Kmax)).1 [.arrive 0 0]).2)) = 2
  rw [hmid0, hlast]

end SlidingWindowU3
