import Std
set_option autoImplicit false

/-!
# MailboxFencing: Network Asynchronous Worker Axiom System (`G_mailbox`)

Formalizes the structural asymmetry between local macOS kernel recovery (`G_macOS`, where `flock`
provides synchronous liveness + fencing) and network asynchronous workers (`G_mailbox`: remote
file-based mailboxes, overlay-network workers, and sleeping VMs — where independent failure
domains, VM cold sleep, and arbitrarily delayed packets make synchronous liveness probes impossible).

Addresses BOTH **multi-write mutable state (stale overwrite)** AND **single-shot idempotency**:
1. **`without_fencing_stale_overwrite_unsafe`**: Without acceptor-side monotonic epoch fencing,
   a delayed packet from epoch 1 overwrites epoch 2's newer state (`staleOverwrite = true`).
2. **`with_monotonic_fencing_no_stale_overwrite`**: On a **multi-write** mutable resource (allowing
   arbitrary successive writes from newer epochs without a one-shot latch!), acceptor-side
   monotonic epoch check (`w.acceptorMaxEpoch ≤ msg.epoch`) alone prevents ANY stale overwrite
   (`w.staleOverwrite = false`) across arbitrary packet delays, reordering, duplication, and drops!
3. **`with_monotonic_fencing_safe`**: When additionally paired with a per-request idempotent
   `acceptorApplied` latch for single-shot effects, guarantees `effectCount ≤ 1 ∧ NoFalseOk`.
4. **`fencing_blocks_stale_epoch_apply`**: Once the acceptor fences in epoch `F` before apply,
   NO future execution trace can EVER apply a packet from any stale epoch `< F`.
-/

namespace MailboxFencing

structure NetMsg where
  epoch : Nat
  deriving DecidableEq, Repr

/-! ### Part 1: Without Acceptor Fencing — Delayed Packet Causes Stale Overwrite (`epoch 1` clobbers `epoch 2`) -/

structure UnfencedWorld where
  currentLeaseEpoch : Nat
  lastWrittenEpoch  : Nat
  staleOverwrite    : Bool
  inFlight          : List NetMsg
  effectCount       : Nat
  deriving DecidableEq, Repr

inductive UnfencedStep : UnfencedWorld → UnfencedWorld → Prop where
  | grantNewLease (w : UnfencedWorld) :
      UnfencedStep w { w with currentLeaseEpoch := w.currentLeaseEpoch + 1 }
  | workerSend (w : UnfencedWorld) :
      1 ≤ w.currentLeaseEpoch →
      UnfencedStep w { w with inFlight := ⟨w.currentLeaseEpoch⟩ :: w.inFlight }
  | deliverAny (w : UnfencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      UnfencedStep w { w with
        inFlight         := pre ++ post
        lastWrittenEpoch := msg.epoch
        staleOverwrite   := if msg.epoch < w.lastWrittenEpoch then true else w.staleOverwrite
        effectCount      := w.effectCount + 1 }

inductive UnfencedReach : UnfencedWorld → Prop where
  | init : UnfencedReach ⟨0, 0, false, [], 0⟩
  | step {a b : UnfencedWorld} : UnfencedReach a → UnfencedStep a b → UnfencedReach b

/-- Theorem 1 (`without_fencing_stale_overwrite_unsafe`):
    Without acceptor-side monotonic epoch fencing, a delayed epoch-1 packet arriving after
    epoch 2 has already written both executes twice (`effectCount = 2`) AND clobbers epoch 2's
    newer state (`staleOverwrite = true`). -/
theorem without_fencing_stale_overwrite_unsafe :
    ∃ w : UnfencedWorld, UnfencedReach w ∧ w.effectCount = 2 ∧ w.staleOverwrite = true := by
  let w0 : UnfencedWorld := ⟨0, 0, false, [], 0⟩
  let w1 : UnfencedWorld := ⟨1, 0, false, [], 0⟩
  let w2 : UnfencedWorld := ⟨1, 0, false, [⟨1⟩], 0⟩
  let w3 : UnfencedWorld := ⟨2, 0, false, [⟨1⟩], 0⟩
  let w4 : UnfencedWorld := ⟨2, 0, false, [⟨2⟩, ⟨1⟩], 0⟩
  let w5 : UnfencedWorld := ⟨2, 2, false, [⟨1⟩], 1⟩
  let w6 : UnfencedWorld := ⟨2, 1, true, [], 2⟩
  have r1 : UnfencedReach w1 := UnfencedReach.step UnfencedReach.init (UnfencedStep.grantNewLease w0)
  have r2 : UnfencedReach w2 := UnfencedReach.step r1 (UnfencedStep.workerSend w1 (Nat.le_refl 1))
  have r3 : UnfencedReach w3 := UnfencedReach.step r2 (UnfencedStep.grantNewLease w2)
  have r4 : UnfencedReach w4 := UnfencedReach.step r3 (UnfencedStep.workerSend w3 (by decide))
  have r5 : UnfencedReach w5 := UnfencedReach.step r4 (UnfencedStep.deliverAny w4 ⟨2⟩ [] [⟨1⟩] rfl)
  have r6 : UnfencedReach w6 := UnfencedReach.step r5 (UnfencedStep.deliverAny w5 ⟨1⟩ [] [] rfl)
  exact ⟨w6, r6, rfl, rfl⟩

/-! ### Part 2: Multi-Write Mutable Resource with Monotonic Acceptor Fencing (NO One-Shot Latch!) -/

structure MultiWriteWorld where
  coordinatorEpoch : Nat
  acceptorMaxEpoch : Nat
  lastWrittenEpoch : Nat
  staleOverwrite   : Bool
  inFlight         : List NetMsg
  deriving DecidableEq, Repr

def initMultiWrite : MultiWriteWorld := ⟨0, 0, 0, false, []⟩

inductive MultiWriteStep : MultiWriteWorld → MultiWriteWorld → Prop where
  | issueEpoch (w : MultiWriteWorld) :
      MultiWriteStep w { w with coordinatorEpoch := w.coordinatorEpoch + 1 }
  | delayedWorkerSend (w : MultiWriteWorld) (e : Nat) :
      1 ≤ e →
      e ≤ w.coordinatorEpoch →
      MultiWriteStep w { w with inFlight := ⟨e⟩ :: w.inFlight }
  | duplicatePacket (w : MultiWriteWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      MultiWriteStep w { w with inFlight := msg :: w.inFlight }
  | dropPacket (w : MultiWriteWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      MultiWriteStep w { w with inFlight := pre ++ post }
  | acceptorRejectStale (w : MultiWriteWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      msg.epoch < w.acceptorMaxEpoch →
      MultiWriteStep w { w with inFlight := pre ++ post }
  /-- Multi-write mutable resource update: NO one-shot boolean latch; relies PURELY on
      monotonic `w.acceptorMaxEpoch ≤ msg.epoch` to prevent stale overwrites! -/
  | acceptorWrite (w : MultiWriteWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      w.acceptorMaxEpoch ≤ msg.epoch →
      MultiWriteStep w { w with
        inFlight         := pre ++ post
        acceptorMaxEpoch := msg.epoch
        lastWrittenEpoch := msg.epoch
        staleOverwrite   := if msg.epoch < w.lastWrittenEpoch then true else w.staleOverwrite }

inductive MultiWriteReach : MultiWriteWorld → Prop where
  | init : MultiWriteReach initMultiWrite
  | step {a b : MultiWriteWorld} : MultiWriteReach a → MultiWriteStep a b → MultiWriteReach b

private structure MultiWriteInv (w : MultiWriteWorld) : Prop where
  written_le_max : w.lastWrittenEpoch ≤ w.acceptorMaxEpoch
  no_stale       : w.staleOverwrite = false

private theorem multiWriteInv_step {a b : MultiWriteWorld}
    (inv : MultiWriteInv a) (hs : MultiWriteStep a b) : MultiWriteInv b := by
  cases hs with
  | issueEpoch => exact ⟨inv.written_le_max, inv.no_stale⟩
  | delayedWorkerSend _ _ _ => exact ⟨inv.written_le_max, inv.no_stale⟩
  | duplicatePacket _ _ _ _ => exact ⟨inv.written_le_max, inv.no_stale⟩
  | dropPacket _ _ _ _ => exact ⟨inv.written_le_max, inv.no_stale⟩
  | acceptorRejectStale _ _ _ _ _ => exact ⟨inv.written_le_max, inv.no_stale⟩
  | acceptorWrite msg _ _ _ hge =>
    have hnotlt : ¬ (msg.epoch < a.lastWrittenEpoch) :=
      Nat.not_lt_of_ge (Nat.le_trans inv.written_le_max hge)
    refine ⟨Nat.le_refl msg.epoch, ?_⟩
    change (if msg.epoch < a.lastWrittenEpoch then true else a.staleOverwrite) = false
    rw [if_neg hnotlt]
    exact inv.no_stale

/-- Theorem 2 (`with_monotonic_fencing_no_stale_overwrite`):
    On a multi-write mutable resource (with NO one-shot latch), acceptor-side monotonic epoch
    checking alone guarantees ZERO stale overwrites (`w.staleOverwrite = false`) across arbitrary
    packet delays, reordering, duplication, and lease failovers! -/
theorem with_monotonic_fencing_no_stale_overwrite {w : MultiWriteWorld} (hr : MultiWriteReach w) :
    w.staleOverwrite = false := by
  have hinv : MultiWriteInv w := by
    induction hr with
    | init => exact ⟨Nat.le_refl 0, rfl⟩
    | step _ hs ih => exact multiWriteInv_step ih hs
  exact hinv.no_stale

/-! ### Part 3: Single-Shot Idempotent Effect with Monotonic Fencing + Applied Latch -/

structure FencedWorld where
  coordinatorEpoch : Nat
  acceptorMaxEpoch : Nat
  acceptorApplied  : Bool
  appliedEpoch     : Option Nat
  inFlight         : List NetMsg
  effectCount      : Nat
  reportedOk       : Bool
  deriving DecidableEq, Repr

def initFenced : FencedWorld := ⟨0, 0, false, none, [], 0, false⟩

inductive FencedStep : FencedWorld → FencedWorld → Prop where
  | issueEpoch (w : FencedWorld) :
      FencedStep w { w with coordinatorEpoch := w.coordinatorEpoch + 1 }
  | acceptorAdvanceFence (w : FencedWorld) (e : Nat) :
      w.acceptorMaxEpoch ≤ e →
      e ≤ w.coordinatorEpoch →
      FencedStep w { w with acceptorMaxEpoch := e }
  | delayedWorkerSend (w : FencedWorld) (e : Nat) :
      1 ≤ e →
      e ≤ w.coordinatorEpoch →
      FencedStep w { w with inFlight := ⟨e⟩ :: w.inFlight }
  | duplicatePacket (w : FencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      FencedStep w { w with inFlight := msg :: w.inFlight }
  | dropPacket (w : FencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      FencedStep w { w with inFlight := pre ++ post }
  | acceptorRejectStale (w : FencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      msg.epoch < w.acceptorMaxEpoch →
      FencedStep w { w with inFlight := pre ++ post }
  | acceptorRejectAlreadyApplied (w : FencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      w.acceptorApplied = true →
      FencedStep w { w with inFlight := pre ++ post }
  | acceptorApply (w : FencedWorld) (msg : NetMsg) (pre post : List NetMsg) :
      w.inFlight = pre ++ (msg :: post) →
      w.acceptorMaxEpoch ≤ msg.epoch →
      w.acceptorApplied = false →
      FencedStep w { w with
        inFlight         := pre ++ post
        acceptorMaxEpoch := msg.epoch
        acceptorApplied  := true
        appliedEpoch     := some msg.epoch
        effectCount      := w.effectCount + 1 }
  | reportOk (w : FencedWorld) :
      w.acceptorApplied = true →
      FencedStep w { w with reportedOk := true }

inductive FencedReach : FencedWorld → Prop where
  | init : FencedReach initFenced
  | step {a b : FencedWorld} : FencedReach a → FencedStep a b → FencedReach b

inductive FencedStar : FencedWorld → FencedWorld → Prop where
  | refl (w : FencedWorld) : FencedStar w w
  | step {a b c : FencedWorld} : FencedStar a b → FencedStep b c → FencedStar a c

private structure FencedInv (w : FencedWorld) : Prop where
  applied_iff_one :
    (w.acceptorApplied = false → w.effectCount = 0) ∧
    (w.acceptorApplied = true → w.effectCount = 1)
  reported_implies_applied : w.reportedOk = true → w.acceptorApplied = true

private theorem fencedInv_init : FencedInv initFenced :=
  ⟨⟨(fun _ => rfl), (fun h => by cases h)⟩, (fun h => by cases h)⟩

private theorem fencedInv_step {a b : FencedWorld} (inv : FencedInv a) (hs : FencedStep a b) :
    FencedInv b := by
  cases hs with
  | issueEpoch => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | acceptorAdvanceFence _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | delayedWorkerSend _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | duplicatePacket _ _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | dropPacket _ _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | acceptorRejectStale _ _ _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | acceptorRejectAlreadyApplied _ _ _ _ _ => exact ⟨inv.applied_iff_one, inv.reported_implies_applied⟩
  | acceptorApply _ _ _ _ _ hnot =>
    have h0 : a.effectCount = 0 := inv.applied_iff_one.1 hnot
    exact ⟨⟨(fun h => by cases h), (fun _ => by rw [h0])⟩, (fun _ => rfl)⟩
  | reportOk happ =>
    exact ⟨inv.applied_iff_one, (fun _ => happ)⟩

private theorem fencedReach_inv {w : FencedWorld} (hr : FencedReach w) : FencedInv w := by
  induction hr with
  | init => exact fencedInv_init
  | step _ hs ih => exact fencedInv_step ih hs

theorem with_monotonic_fencing_safe {w : FencedWorld} (hr : FencedReach w) :
    w.effectCount ≤ 1 ∧ (w.reportedOk = true → w.effectCount = 1) := by
  have inv := fencedReach_inv hr
  refine ⟨?_, ?_⟩
  · cases ha : w.acceptorApplied with
    | false => rw [inv.applied_iff_one.1 ha]; exact Nat.zero_le 1
    | true => rw [inv.applied_iff_one.2 ha]; exact Nat.le_refl 1
  · intro hrep
    exact inv.applied_iff_one.2 (inv.reported_implies_applied hrep)

private structure FenceFloorInv (F : Nat) (w : FencedWorld) : Prop where
  max_ge_floor : F ≤ w.acceptorMaxEpoch
  applied_ge_floor : ∀ e, w.appliedEpoch = some e → F ≤ e

private theorem fenceFloorInv_step {F : Nat} {a b : FencedWorld}
    (inv : FenceFloorInv F a) (hs : FencedStep a b) : FenceFloorInv F b := by
  cases hs with
  | issueEpoch => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | acceptorAdvanceFence e hle _ =>
    exact ⟨Nat.le_trans inv.max_ge_floor hle, inv.applied_ge_floor⟩
  | delayedWorkerSend _ _ _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | duplicatePacket _ _ _ _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | dropPacket _ _ _ _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | acceptorRejectStale _ _ _ _ _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | acceptorRejectAlreadyApplied _ _ _ _ _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩
  | acceptorApply msg _ _ _ hge _ =>
    refine ⟨Nat.le_trans inv.max_ge_floor hge, ?_⟩
    intro e heq
    cases heq
    exact Nat.le_trans inv.max_ge_floor hge
  | reportOk _ => exact ⟨inv.max_ge_floor, inv.applied_ge_floor⟩

theorem fencing_blocks_stale_epoch_apply {F : Nat} {w w' : FencedWorld}
    (hfloor : F ≤ w.acceptorMaxEpoch) (hnone : w.appliedEpoch = none)
    (hstar : FencedStar w w') :
    ∀ e, w'.appliedEpoch = some e → F ≤ e := by
  have hinv0 : FenceFloorInv F w :=
    ⟨hfloor, fun _ heq => by rw [hnone] at heq; cases heq⟩
  have hinv : FenceFloorInv F w' := by
    induction hstar with
    | refl => exact hinv0
    | step _ hs ih => exact fenceFloorInv_step ih hs
  exact hinv.applied_ge_floor

/-! ### Part 4: Serverless Filebox Atomic Fencing — POSIX `link()` Tombstone Protocol -/

/-- State of per-epoch file slot `receipts/<task_id>.e<epoch>.yaml` on POSIX filesystem.
    POSIX `link(tmp, target)` succeeds ONLY on `.empty` and returns `EEXIST` otherwise (never overwrites!). -/
inductive SlotState where
  | empty
  | receipt
  | tombstone
  deriving DecidableEq, Repr

structure LinkWorld where
  issuedUpTo   : Nat
  slots        : Nat → SlotState
  adoptedEpoch : Option Nat

def initLinkWorld : LinkWorld :=
  ⟨0, fun _ => .empty, none⟩

def setSlot (slots : Nat → SlotState) (target : Nat) (val : SlotState) : Nat → SlotState :=
  fun e => if e = target then val else slots e

/-- Fully asynchronous 2-party competition (Worker Commit vs Controller Tombstone Fence)
    with ZERO always-on fence server — relies solely on POSIX `link()` atomic `EEXIST`! -/
inductive LinkStep : LinkWorld → LinkWorld → Prop where
  | issueFirst (w : LinkWorld) :
      w.issuedUpTo = 0 →
      LinkStep w { w with issuedUpTo := 1 }
  /-- Any delayed or active worker from epoch `1 ≤ e ≤ issuedUpTo` attempts `link(tmp, slot e)`.
      Succeeds ONLY if `slot e = .empty` (if `.tombstone` or `.receipt`, POSIX `link()` returns `EEXIST`). -/
  | workerLinkCommit (w : LinkWorld) (e : Nat) :
      1 ≤ e →
      e ≤ w.issuedUpTo →
      w.slots e = .empty →
      LinkStep w { w with slots := setSlot w.slots e .receipt }
  /-- Before issuing epoch `e + 1` (retiring `e = issuedUpTo`), controller executes
      `link(tombstone_tmp, slot e)`. Succeeds ONLY if `slot e = .empty`, sealing `e` forever! -/
  | controllerTombstoneAndAdvance (w : LinkWorld) :
      1 ≤ w.issuedUpTo →
      w.adoptedEpoch = none →
      w.slots w.issuedUpTo = .empty →
      LinkStep w { w with
        issuedUpTo := w.issuedUpTo + 1
        slots      := setSlot w.slots w.issuedUpTo .tombstone }
  /-- If controller's `link(tombstone_tmp, slot e)` fails with `EEXIST` because `slot e = .receipt`,
      controller MUST abort issuing `e + 1` and adopt epoch `e`'s committed receipt! -/
  | controllerAdoptOnEexist (w : LinkWorld) (e : Nat) :
      1 ≤ e →
      e ≤ w.issuedUpTo →
      w.adoptedEpoch = none →
      w.slots e = .receipt →
      LinkStep w { w with adoptedEpoch := some e }

inductive LinkReach : LinkWorld → Prop where
  | init : LinkReach initLinkWorld
  | step {a b : LinkWorld} : LinkReach a → LinkStep a b → LinkReach b

private structure LinkInv (w : LinkWorld) : Prop where
  future_empty : ∀ e, w.issuedUpTo < e → w.slots e = .empty
  past_tombstoned : ∀ e, 1 ≤ e → e < w.issuedUpTo → w.slots e = .tombstone

private theorem linkInv_step {a b : LinkWorld} (inv : LinkInv a) (hs : LinkStep a b) :
    LinkInv b := by
  cases hs with
  | issueFirst h0 =>
    refine ⟨?_, ?_⟩
    · intro e hgt
      exact inv.future_empty e (Nat.lt_trans (by rw [h0]; exact Nat.zero_lt_one) hgt)
    · intro e h1 hlt
      exact False.elim (Nat.not_lt_of_ge h1 hlt)
  | workerLinkCommit e h1 hle hempty =>
    have heq_top : e = a.issuedUpTo := by
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        have ht := inv.past_tombstoned e h1 hlt
        rw [hempty] at ht
        cases ht
      | inr heq => exact heq
    refine ⟨?_, ?_⟩
    · intro k hgt
      change (if k = e then SlotState.receipt else a.slots k) = .empty
      have hne : k ≠ e := fun h => by rw [h, heq_top] at hgt; exact Nat.lt_irrefl _ hgt
      rw [if_neg hne]
      exact inv.future_empty k hgt
    · intro k hk1 hklt
      change (if k = e then SlotState.receipt else a.slots k) = .tombstone
      have hne : k ≠ e := fun h => by rw [h, heq_top] at hklt; exact Nat.lt_irrefl _ hklt
      rw [if_neg hne]
      exact inv.past_tombstoned k hk1 hklt
  | controllerTombstoneAndAdvance h1 _ _ =>
    refine ⟨?_, ?_⟩
    · intro k hgt
      change (if k = a.issuedUpTo then SlotState.tombstone else a.slots k) = .empty
      have hgt0 : a.issuedUpTo < k := Nat.lt_trans (Nat.lt_succ_self a.issuedUpTo) hgt
      have hne : k ≠ a.issuedUpTo := fun h => by rw [h] at hgt0; exact Nat.lt_irrefl _ hgt0
      rw [if_neg hne]
      exact inv.future_empty k hgt0
    · intro k hk1 hklt
      change (if k = a.issuedUpTo then SlotState.tombstone else a.slots k) = .tombstone
      by_cases heq : k = a.issuedUpTo
      · rw [if_pos heq]
      · rw [if_neg heq]
        have hle : k ≤ a.issuedUpTo := Nat.le_of_lt_succ hklt
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact inv.past_tombstoned k hk1 hlt
        | inr he => exact False.elim (heq he)
  | controllerAdoptOnEexist _ _ _ _ _ => exact ⟨inv.future_empty, inv.past_tombstoned⟩

private theorem linkReach_inv {w : LinkWorld} (hr : LinkReach w) : LinkInv w := by
  induction hr with
  | init =>
    exact ⟨fun _ _ => rfl, fun _ _ hlt => by cases hlt⟩
  | step _ hs ih => exact linkInv_step ih hs

/-- Theorem 5 (`link_tombstone_single_winner`):
    In the serverless POSIX `link()` tombstone protocol for file-based async mailboxes, across ALL
    asynchronous worker/controller interleavings, **at most ONE epoch can EVER commit a winning receipt**:
    no two distinct epochs `1 ≤ e1 < e2` can both hold `.receipt`! -/
theorem link_tombstone_single_winner {w : LinkWorld} (hr : LinkReach w)
    {e1 e2 : Nat} (h1 : 1 ≤ e1) (hlt : e1 < e2) :
    ¬ (w.slots e1 = .receipt ∧ w.slots e2 = .receipt) := by
  have inv := linkReach_inv hr
  rintro ⟨hr1, hr2⟩
  by_cases hle : e2 ≤ w.issuedUpTo
  · have ht := inv.past_tombstoned e1 h1 (Nat.lt_of_lt_of_le hlt hle)
    rw [hr1] at ht; cases ht
  · have hemp := inv.future_empty e2 (Nat.lt_of_not_ge hle)
    rw [hr2] at hemp; cases hemp

inductive LinkStar : LinkWorld → LinkWorld → Prop where
  | refl (w : LinkWorld) : LinkStar w w
  | step {a b c : LinkWorld} : LinkStar a b → LinkStep b c → LinkStar a c

/-- Theorem 6 (`link_receipt_never_overwritten`):
    POSIX `link()` (`EEXIST` on non-empty slot) guarantees that once epoch `e` commits a
    `.receipt`, NO future worker or controller tombstone can EVER overwrite `slots e`! -/
theorem link_receipt_never_overwritten {w w' : LinkWorld} {e : Nat}
    (hrec : w.slots e = .receipt) (hstar : LinkStar w w') :
    w'.slots e = .receipt := by
  induction hstar with
  | refl => exact hrec
  | @step cur _ _ hs ih =>
    cases hs with
    | issueFirst _ => exact ih
    | workerLinkCommit k _ _ _ =>
      change (if e = k then SlotState.receipt else cur.slots e) = .receipt
      by_cases heq : e = k
      · rw [if_pos heq]
      · rw [if_neg heq]; exact ih
    | controllerTombstoneAndAdvance _ _ hempty =>
      change (if e = cur.issuedUpTo then SlotState.tombstone else cur.slots e) = .receipt
      by_cases heq : e = cur.issuedUpTo
      · rw [heq] at ih
        rw [hempty] at ih
        cases ih
      · rw [if_neg heq]
        exact ih
    | controllerAdoptOnEexist _ _ _ _ _ => exact ih

end MailboxFencing
