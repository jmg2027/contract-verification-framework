import Std
set_option autoImplicit false

/-!
macOS Crash-Recovery Operational Semantics (`G1-proc`, `G1-boot`, `G2 + I-G2a~c`, `G3`, D1/D2).
Pure constructive Lean 4 — ZERO axiom dependencies on Lean 4.16.0 and 4.33.1.

Theorems proved (11 public theorems, 0 axioms):
1. `asymmetric_fsync_safe`: Under `⟨false, true, receiptFsync⟩` (any `receiptFsync`),
   every reachable state satisfies `C ≤ 1` and `NoFalseOk`.
2. `no_split_brain_with_receipt_fsync`: Under `⟨false, true, true⟩`, NO reachable state can
   have both `reportedOk = true` and `quarantined = true`.
3. `receipt_without_fsync_split_brain`: Under `⟨false, true, false⟩`, D2 `osReboot` after
   `hostReportOk` reaches split-brain `reportedOk = true ∧ quarantined = true`!
4. `started_without_fsync_unsafe`: Under `startedFsync = false`, D2 `osReboot` reaches `C = 2`.
5. `pre_started_recovers_cleanly` (UNIVERSAL): From EVERY reachable state `w` of
   `⟨false, true, true⟩` with `w.walCache.rank ≤ 1`, a crash-free trace (`CrashFreeStar`)
   reaches `effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`.
6. `receipt_fsync_survives_any_reboot` (UNIVERSAL): From EVERY reachable state `w` of
   `⟨false, true, true⟩` with `w.walCache = .terminal`, immediately after `osReboot`,
   a crash-free trace reaches `effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`.
7. `global_deadlock_free` (UNIVERSAL): From EVERY reachable state `w` of `⟨false, true, true⟩`,
   a crash-free trace reaches `reportedOk = true ∨ quarantined = true`.
8. `host_only_crash_never_quarantines` (UNIVERSAL): From EVERY reachable state `w` of
   `⟨false, true, true⟩` where the child holds `flock` (`w.lockOwner = .child`), D1 host-only
   crash (`hostCrashOf w`) admits a crash-free trace to `effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`.
9. `read_before_lock_toctou_unsafe`: Reading WAL before acquiring `flock` reaches `C = 2` (TOCTOU).
10. `schemaA_unsafe`: 2-state WAL (`unissued | terminal`) reaches `C = 2` even in D1.
11. `schemaB_prespawn_alias`: 3-state WAL (`unissued | issued | terminal`) aliases pre-spawn
    crash (`C = 0`) with mid-effect crash (`C = 1`).
-/

namespace MacOSRecovery

/-- 4-state persistent WAL schema (Schema C). -/
inductive WalState where
  | unissued
  | intent
  | started
  | terminal
  deriving DecidableEq, Repr

def WalState.rank : WalState → Nat
  | .unissued => 0
  | .intent   => 1
  | .started  => 2
  | .terminal => 3

/-- Explicit `flock` ownership (`G2 + I-G2a~c`): host acquires `.host` FIRST, then inspects WAL,
then transfers FD to `.child` on `posix_spawn` and immediately closes host FD (`I-G2a`). -/
inductive LockOwner where
  | free
  | host
  | child
  deriving DecidableEq, Repr

inductive ChildPhase where
  | none
  | beforeStarted
  | afterStartedBeforeEffect
  | afterEffectBeforeReceipt
  | done
  deriving DecidableEq, Repr

structure Config where
  intentFsync  : Bool
  startedFsync : Bool
  receiptFsync : Bool
  deriving DecidableEq, Repr

structure World where
  walCache    : WalState
  walDisk     : WalState
  lockOwner   : LockOwner
  childPhase  : ChildPhase
  effectCount : Nat
  reportedOk  : Bool
  quarantined : Bool
  deriving DecidableEq, Repr

def initWorld : World :=
  ⟨.unissued, .unissued, .free, .none, 0, false, false⟩

def rebootOf (w : World) : World :=
  { w with walCache := w.walDisk, lockOwner := .free, childPhase := .none }

def hostCrashOf (w : World) : World :=
  { w with
    lockOwner := match w.lockOwner with
      | .host => .free
      | .free => .free
      | .child => .child }

/-- Normal (crash-free, reboot-free) transitions enforcing 2-step Lock-Before-Read. -/
inductive NormalStep (cfg : Config) : World → World → Prop where
  | hostAcquireLock (w : World) :
      w.lockOwner = .free →
      NormalStep cfg w { w with lockOwner := .host }
  | hostReleaseLock (w : World) :
      w.lockOwner = .host →
      NormalStep cfg w { w with lockOwner := .free }
  | hostWriteIntent (w : World) :
      w.lockOwner = .host →
      w.walCache = .unissued →
      NormalStep cfg w { w with
        walCache := .intent
        walDisk  := if cfg.intentFsync then .intent else w.walDisk }
  | hostSpawn (w : World) :
      w.lockOwner = .host →
      w.walCache = .intent →
      w.childPhase = .none →
      NormalStep cfg w { w with
        lockOwner  := .child
        childPhase := .beforeStarted }
  | childWriteStarted (w : World) :
      w.lockOwner = .child →
      w.childPhase = .beforeStarted →
      NormalStep cfg w { w with
        walCache   := .started
        walDisk    := if cfg.startedFsync then .started else w.walDisk
        childPhase := .afterStartedBeforeEffect }
  | childExternalEffect (w : World) :
      w.lockOwner = .child →
      w.childPhase = .afterStartedBeforeEffect →
      NormalStep cfg w { w with
        effectCount := w.effectCount + 1
        childPhase  := .afterEffectBeforeReceipt }
  | childWriteReceipt (w : World) :
      w.lockOwner = .child →
      w.childPhase = .afterEffectBeforeReceipt →
      NormalStep cfg w { w with
        walCache   := .terminal
        walDisk    := if cfg.receiptFsync then .terminal else w.walDisk
        childPhase := .done }
  | childCleanExit (w : World) :
      w.lockOwner = .child →
      w.childPhase = .done →
      NormalStep cfg w { w with
        lockOwner  := .free
        childPhase := .none }
  | hostReportOk (w : World) :
      w.walCache = .terminal →
      NormalStep cfg w { w with reportedOk := true }
  | hostQuarantine (w : World) :
      w.lockOwner = .host →
      w.walCache = .started →
      NormalStep cfg w { w with
        quarantined := true
        lockOwner   := .free }

/-- Full transitions: normal steps + D1 crashes + opportunistic XNU background page flush + D2 OS reboot. -/
inductive Step (cfg : Config) : World → World → Prop where
  | normal {w1 w2 : World} : NormalStep cfg w1 w2 → Step cfg w1 w2
  | childCrash (w : World) :
      w.lockOwner = .child →
      Step cfg w { w with
        lockOwner  := .free
        childPhase := .none }
  | hostProcessCrash (w : World) :
      Step cfg w (hostCrashOf w)
  | opportunisticDiskFlush (w : World) :
      Step cfg w { w with walDisk := w.walCache }
  | osReboot (w : World) :
      Step cfg w (rebootOf w)

inductive Reach (cfg : Config) : World → Prop where
  | init : Reach cfg initWorld
  | step {w1 w2 : World} : Reach cfg w1 → Step cfg w1 w2 → Reach cfg w2

/-- Reflexive-transitive closure of crash-free, reboot-free transitions only. -/
inductive CrashFreeStar (cfg : Config) : World → World → Prop where
  | refl (w : World) : CrashFreeStar cfg w w
  | step {w1 w2 w3 : World} : NormalStep cfg w1 w2 → CrashFreeStar cfg w2 w3 → CrashFreeStar cfg w1 w3

private theorem crashFreeStar_one {cfg : Config} {a b : World} (h : NormalStep cfg a b) :
    CrashFreeStar cfg a b :=
  CrashFreeStar.step h (CrashFreeStar.refl b)

/-- Inductive invariant proving safety, no-split-brain (when `receiptFsync = true`),
and universal crash-free recovery. -/
structure SafeInv (receiptFsync : Bool) (w : World) : Prop where
  disk_le_cache : w.walDisk.rank ≤ w.walCache.rank
  child_iff_lock : (w.lockOwner = .child ↔ w.childPhase ≠ .none)
  beforeStarted_cache : w.childPhase = .beforeStarted → w.walCache = .intent
  done_implies_terminal : w.childPhase = .done → w.walCache = .terminal
  cache_ge2_implies_disk_ge2 : 2 ≤ w.walCache.rank → 2 ≤ w.walDisk.rank
  phase_started :
    (w.childPhase = .afterStartedBeforeEffect ∨
     w.childPhase = .afterEffectBeforeReceipt ∨
     w.childPhase = .done) → 2 ≤ w.walDisk.rank
  phase_before_effect :
    (w.childPhase = .beforeStarted ∨ w.childPhase = .afterStartedBeforeEffect) →
    w.effectCount = 0
  phase_after_effect :
    (w.childPhase = .afterEffectBeforeReceipt ∨ w.childPhase = .done) →
    w.effectCount = 1
  effect_implies_disk : 0 < w.effectCount → 2 ≤ w.walDisk.rank
  terminal_implies_effect : w.walCache = .terminal → w.effectCount = 1
  disk_terminal_implies_effect : w.walDisk = .terminal → w.effectCount = 1
  terminal_implies_disk_if_fsync :
    receiptFsync = true → w.walCache = .terminal → w.walDisk = .terminal
  reported_implies_disk_if_fsync :
    receiptFsync = true → w.reportedOk = true → w.walDisk = .terminal
  quarantined_inv :
    w.quarantined = true →
      w.walCache = .started ∧ w.walDisk = .started ∧ w.childPhase = .none
  effect_le_one : w.effectCount ≤ 1
  reported_sound : w.reportedOk = true → w.effectCount = 1

private theorem safeInv_init (rf : Bool) : SafeInv rf initWorld := {
  disk_le_cache := Nat.le_refl 0
  child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h rfl))⟩
  beforeStarted_cache := fun h => by cases h
  done_implies_terminal := fun h => by cases h
  cache_ge2_implies_disk_ge2 := fun h => by cases h
  phase_started := by rintro (h | h | h) <;> cases h
  phase_before_effect := by rintro (h | h) <;> cases h
  phase_after_effect := by rintro (h | h) <;> cases h
  effect_implies_disk := fun h => False.elim (Nat.not_lt_zero 0 h)
  terminal_implies_effect := fun h => by cases h
  disk_terminal_implies_effect := fun h => by cases h
  terminal_implies_disk_if_fsync := fun _ h => by cases h
  reported_implies_disk_if_fsync := fun _ h => by cases h
  quarantined_inv := fun h => by cases h
  effect_le_one := Nat.zero_le 1
  reported_sound := fun h => by cases h
}

private theorem child_none_of_not_child {rf : Bool} {w : World} (inv : SafeInv rf w)
    (h : w.lockOwner ≠ .child) : w.childPhase = .none := by
  cases hp : w.childPhase with
  | none => rfl
  | beforeStarted => exact False.elim (h (inv.child_iff_lock.2 (by rw [hp]; intro hx; cases hx)))
  | afterStartedBeforeEffect => exact False.elim (h (inv.child_iff_lock.2 (by rw [hp]; intro hx; cases hx)))
  | afterEffectBeforeReceipt => exact False.elim (h (inv.child_iff_lock.2 (by rw [hp]; intro hx; cases hx)))
  | done => exact False.elim (h (inv.child_iff_lock.2 (by rw [hp]; intro hx; cases hx)))

private theorem safeInv_normal {cfg : Config} (hstarted : cfg.startedFsync = true)
    {w1 w2 : World} (inv : SafeInv cfg.receiptFsync w1) (hs : NormalStep cfg w1 w2) :
    SafeInv cfg.receiptFsync w2 := by
  cases hs with
  | hostAcquireLock hfree =>
    have hnone := child_none_of_not_child inv (by rw [hfree]; intro h; cases h)
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h hnone))⟩
      beforeStarted_cache := inv.beforeStarted_cache
      done_implies_terminal := inv.done_implies_terminal
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := inv.phase_started
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := inv.quarantined_inv
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | hostReleaseLock hhost =>
    have hnone := child_none_of_not_child inv (by rw [hhost]; intro h; cases h)
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h hnone))⟩
      beforeStarted_cache := inv.beforeStarted_cache
      done_implies_terminal := inv.done_implies_terminal
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := inv.phase_started
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := inv.quarantined_inv
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | hostWriteIntent hhost hcache =>
    have hdisk0 : w1.walDisk.rank = 0 := by
      have hle := inv.disk_le_cache
      rw [hcache] at hle; exact Nat.le_zero.1 hle
    have hdisk_un : w1.walDisk = .unissued := by
      cases hd : w1.walDisk <;> rw [hd] at hdisk0 <;> first | rfl | cases hdisk0
    have hnone := child_none_of_not_child inv (by rw [hhost]; intro h; cases h)
    refine {
      disk_le_cache := by
        cases hif : cfg.intentFsync
        · change (if false = true then WalState.intent else w1.walDisk).rank ≤ 1
          rw [if_neg Bool.false_ne_true, hdisk_un]; exact Nat.zero_le 1
        · change (if true = true then WalState.intent else w1.walDisk).rank ≤ 1
          rw [if_pos rfl]; exact Nat.le_refl 1
      child_iff_lock := ⟨(fun h => by rw [hhost] at h; cases h), (fun h => False.elim (h hnone))⟩
      beforeStarted_cache := fun _ => rfl
      done_implies_terminal := fun hp => by rw [hnone] at hp; cases hp
      cache_ge2_implies_disk_ge2 := fun h => False.elim (Nat.not_succ_le_self 1 h)
      phase_started := fun hp => by have h2 := inv.phase_started hp; rw [hdisk_un] at h2; cases h2
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := fun hpos => by have h2 := inv.effect_implies_disk hpos; rw [hdisk_un] at h2; cases h2
      terminal_implies_effect := fun h => by cases h
      disk_terminal_implies_effect := fun h => by
        cases hif : cfg.intentFsync
        · change (if cfg.intentFsync = true then WalState.intent else w1.walDisk) = .terminal at h
          rw [hif, if_neg Bool.false_ne_true, hdisk_un] at h; cases h
        · change (if cfg.intentFsync = true then WalState.intent else w1.walDisk) = .terminal at h
          rw [hif, if_pos rfl] at h; cases h
      terminal_implies_disk_if_fsync := fun _ h => by cases h
      reported_implies_disk_if_fsync := fun hrf hrep => by
        have ht := inv.reported_implies_disk_if_fsync hrf hrep
        rw [hdisk_un] at ht; cases ht
      quarantined_inv := fun hq => by
        have hqs := (inv.quarantined_inv hq).1
        rw [hcache] at hqs; cases hqs
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | hostSpawn hhost hcache hchild =>
    have hdisk_le1 : w1.walDisk.rank ≤ 1 := by
      have hle := inv.disk_le_cache
      rw [hcache] at hle; exact hle
    have heff0 : w1.effectCount = 0 := by
      cases he : w1.effectCount with
      | zero => rfl
      | succ m =>
        have h2 := inv.effect_implies_disk (by rw [he]; exact Nat.zero_lt_succ m)
        exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hdisk_le1 (by decide)) h2)
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun _ h => by cases h), (fun _ => rfl)⟩
      beforeStarted_cache := fun _ => hcache
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := by rintro (h | h | h) <;> cases h
      phase_before_effect := fun _ => heff0
      phase_after_effect := by rintro (h | h) <;> cases h
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun hq => by
        have hqs := (inv.quarantined_inv hq).1
        rw [hcache] at hqs; cases hqs
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | childWriteStarted hlock hphase =>
    have heff0 : w1.effectCount = 0 := inv.phase_before_effect (Or.inl hphase)
    refine {
      disk_le_cache := by
        change (if cfg.startedFsync = true then WalState.started else w1.walDisk).rank ≤ 2
        rw [hstarted, if_pos rfl]; exact Nat.le_refl 2
      child_iff_lock := ⟨(fun _ h => by cases h), (fun _ => hlock)⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := fun _ => by
        change 2 ≤ (if cfg.startedFsync = true then WalState.started else w1.walDisk).rank
        rw [hstarted, if_pos rfl]; exact Nat.le_refl 2
      phase_started := fun _ => by
        change 2 ≤ (if cfg.startedFsync = true then WalState.started else w1.walDisk).rank
        rw [hstarted, if_pos rfl]; exact Nat.le_refl 2
      phase_before_effect := fun _ => heff0
      phase_after_effect := by rintro (h | h) <;> cases h
      effect_implies_disk := fun _ => by
        change 2 ≤ (if cfg.startedFsync = true then WalState.started else w1.walDisk).rank
        rw [hstarted, if_pos rfl]; exact Nat.le_refl 2
      terminal_implies_effect := fun h => by cases h
      disk_terminal_implies_effect := fun h => by
        change (if cfg.startedFsync = true then WalState.started else w1.walDisk) = .terminal at h
        rw [hstarted, if_pos rfl] at h; cases h
      terminal_implies_disk_if_fsync := fun _ h => by cases h
      reported_implies_disk_if_fsync := fun _ hrep => by
        have h1 := inv.reported_sound hrep
        rw [heff0] at h1; cases h1
      quarantined_inv := fun hq => by
        have hnone := (inv.quarantined_inv hq).2.2
        rw [hphase] at hnone; cases hnone
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | childExternalEffect hlock hphase =>
    have heff0 : w1.effectCount = 0 := inv.phase_before_effect (Or.inr hphase)
    have hdisk2 : 2 ≤ w1.walDisk.rank := inv.phase_started (Or.inl hphase)
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun _ h => by cases h), (fun _ => hlock)⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := fun _ => hdisk2
      phase_before_effect := by rintro (h | h) <;> cases h
      phase_after_effect := fun _ => by rw [heff0]
      effect_implies_disk := fun _ => hdisk2
      terminal_implies_effect := fun _ => by rw [heff0]
      disk_terminal_implies_effect := fun _ => by rw [heff0]
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun hq => by
        have hnone := (inv.quarantined_inv hq).2.2
        rw [hphase] at hnone; cases hnone
      effect_le_one := by rw [heff0]; exact Nat.le_refl 1
      reported_sound := fun _ => by rw [heff0]
    }
  | childWriteReceipt hlock hphase =>
    have heff1 : w1.effectCount = 1 := inv.phase_after_effect (Or.inl hphase)
    have hdisk2 : 2 ≤ w1.walDisk.rank := inv.phase_started (Or.inr (Or.inl hphase))
    refine {
      disk_le_cache := by
        cases hrf : cfg.receiptFsync
        · change (if false = true then WalState.terminal else w1.walDisk).rank ≤ 3
          rw [if_neg Bool.false_ne_true]
          cases w1.walDisk <;> decide
        · change (if true = true then WalState.terminal else w1.walDisk).rank ≤ 3
          rw [if_pos rfl]; exact Nat.le_refl 3
      child_iff_lock := ⟨(fun _ h => by cases h), (fun _ => hlock)⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun _ => rfl
      cache_ge2_implies_disk_ge2 := fun _ => by
        cases hrf : cfg.receiptFsync
        · change 2 ≤ (if false = true then WalState.terminal else w1.walDisk).rank
          rw [if_neg Bool.false_ne_true]; exact hdisk2
        · change 2 ≤ (if true = true then WalState.terminal else w1.walDisk).rank
          rw [if_pos rfl]; decide
      phase_started := fun _ => by
        cases hrf : cfg.receiptFsync
        · change 2 ≤ (if false = true then WalState.terminal else w1.walDisk).rank
          rw [if_neg Bool.false_ne_true]; exact hdisk2
        · change 2 ≤ (if true = true then WalState.terminal else w1.walDisk).rank
          rw [if_pos rfl]; decide
      phase_before_effect := by rintro (h | h) <;> cases h
      phase_after_effect := fun _ => heff1
      effect_implies_disk := fun _ => by
        cases hrf : cfg.receiptFsync
        · change 2 ≤ (if false = true then WalState.terminal else w1.walDisk).rank
          rw [if_neg Bool.false_ne_true]; exact hdisk2
        · change 2 ≤ (if true = true then WalState.terminal else w1.walDisk).rank
          rw [if_pos rfl]; decide
      terminal_implies_effect := fun _ => heff1
      disk_terminal_implies_effect := fun _ => heff1
      terminal_implies_disk_if_fsync := fun hrf _ => by
        change (if cfg.receiptFsync = true then WalState.terminal else w1.walDisk) = .terminal
        rw [hrf, if_pos rfl]
      reported_implies_disk_if_fsync := fun hrf _ => by
        change (if cfg.receiptFsync = true then WalState.terminal else w1.walDisk) = .terminal
        rw [hrf, if_pos rfl]
      quarantined_inv := fun hq => by
        have hnone := (inv.quarantined_inv hq).2.2
        rw [hphase] at hnone; cases hnone
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | childCleanExit hlock hdone =>
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h rfl))⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := by rintro (h | h | h) <;> cases h
      phase_before_effect := by rintro (h | h) <;> cases h
      phase_after_effect := by rintro (h | h) <;> cases h
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun hq => by
        have hnone := (inv.quarantined_inv hq).2.2
        rw [hdone] at hnone; cases hnone
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | hostReportOk hcache =>
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := inv.child_iff_lock
      beforeStarted_cache := inv.beforeStarted_cache
      done_implies_terminal := inv.done_implies_terminal
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := inv.phase_started
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := fun hrf _ =>
        inv.terminal_implies_disk_if_fsync hrf hcache
      quarantined_inv := inv.quarantined_inv
      effect_le_one := inv.effect_le_one
      reported_sound := fun _ => inv.terminal_implies_effect hcache
    }
  | hostQuarantine hhost hcache =>
    have hnone := child_none_of_not_child inv (by rw [hhost]; intro h; cases h)
    have hdisk_le2 : w1.walDisk.rank ≤ 2 := by
      have hle := inv.disk_le_cache; rw [hcache] at hle; exact hle
    have hdisk_ge2 : 2 ≤ w1.walDisk.rank :=
      inv.cache_ge2_implies_disk_ge2 (by rw [hcache]; exact Nat.le_refl 2)
    have hdisk_st : w1.walDisk = .started := by
      cases hd : w1.walDisk with
      | unissued => rw [hd] at hdisk_ge2; cases hdisk_ge2
      | intent => rw [hd] at hdisk_ge2; exact False.elim (Nat.not_succ_le_self 1 hdisk_ge2)
      | started => rfl
      | terminal => rw [hd] at hdisk_le2; exact False.elim (Nat.not_succ_le_self 2 hdisk_le2)
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h hnone))⟩
      beforeStarted_cache := inv.beforeStarted_cache
      done_implies_terminal := inv.done_implies_terminal
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := inv.phase_started
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun _ => ⟨hcache, hdisk_st, hnone⟩
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }

private theorem safeInv_step {cfg : Config} (hstarted : cfg.startedFsync = true)
    {w1 w2 : World} (inv : SafeInv cfg.receiptFsync w1) (hs : Step cfg w1 w2) :
    SafeInv cfg.receiptFsync w2 := by
  cases hs with
  | normal hn => exact safeInv_normal hstarted inv hn
  | childCrash hlock =>
    refine {
      disk_le_cache := inv.disk_le_cache
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h rfl))⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
      phase_started := by rintro (h | h | h) <;> cases h
      phase_before_effect := by rintro (h | h) <;> cases h
      phase_after_effect := by rintro (h | h) <;> cases h
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun hq => by
        have hnone := (inv.quarantined_inv hq).2.2
        have hne := inv.child_iff_lock.1 hlock
        exact False.elim (hne hnone)
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | hostProcessCrash =>
    change SafeInv cfg.receiptFsync { w1 with
      lockOwner := match w1.lockOwner with
        | .host => .free
        | .free => .free
        | .child => .child }
    cases hlo : w1.lockOwner with
    | host =>
      have hnone := child_none_of_not_child inv (by rw [hlo]; intro h; cases h)
      refine {
        disk_le_cache := inv.disk_le_cache
        child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h hnone))⟩
        beforeStarted_cache := inv.beforeStarted_cache
        done_implies_terminal := inv.done_implies_terminal
        cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
        phase_started := inv.phase_started
        phase_before_effect := inv.phase_before_effect
        phase_after_effect := inv.phase_after_effect
        effect_implies_disk := inv.effect_implies_disk
        terminal_implies_effect := inv.terminal_implies_effect
        disk_terminal_implies_effect := inv.disk_terminal_implies_effect
        terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
        reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
        quarantined_inv := inv.quarantined_inv
        effect_le_one := inv.effect_le_one
        reported_sound := inv.reported_sound
      }
    | free =>
      have hnone := child_none_of_not_child inv (by rw [hlo]; intro h; cases h)
      refine {
        disk_le_cache := inv.disk_le_cache
        child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h hnone))⟩
        beforeStarted_cache := inv.beforeStarted_cache
        done_implies_terminal := inv.done_implies_terminal
        cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
        phase_started := inv.phase_started
        phase_before_effect := inv.phase_before_effect
        phase_after_effect := inv.phase_after_effect
        effect_implies_disk := inv.effect_implies_disk
        terminal_implies_effect := inv.terminal_implies_effect
        disk_terminal_implies_effect := inv.disk_terminal_implies_effect
        terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
        reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
        quarantined_inv := inv.quarantined_inv
        effect_le_one := inv.effect_le_one
        reported_sound := inv.reported_sound
      }
    | child =>
      have hne := inv.child_iff_lock.1 hlo
      refine {
        disk_le_cache := inv.disk_le_cache
        child_iff_lock := ⟨(fun _ => hne), (fun _ => rfl)⟩
        beforeStarted_cache := inv.beforeStarted_cache
        done_implies_terminal := inv.done_implies_terminal
        cache_ge2_implies_disk_ge2 := inv.cache_ge2_implies_disk_ge2
        phase_started := inv.phase_started
        phase_before_effect := inv.phase_before_effect
        phase_after_effect := inv.phase_after_effect
        effect_implies_disk := inv.effect_implies_disk
        terminal_implies_effect := inv.terminal_implies_effect
        disk_terminal_implies_effect := inv.disk_terminal_implies_effect
        terminal_implies_disk_if_fsync := inv.terminal_implies_disk_if_fsync
        reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
        quarantined_inv := inv.quarantined_inv
        effect_le_one := inv.effect_le_one
        reported_sound := inv.reported_sound
      }
  | opportunisticDiskFlush =>
    refine {
      disk_le_cache := Nat.le_refl _
      child_iff_lock := inv.child_iff_lock
      beforeStarted_cache := inv.beforeStarted_cache
      done_implies_terminal := inv.done_implies_terminal
      cache_ge2_implies_disk_ge2 := fun h => h
      phase_started := fun hp => Nat.le_trans (inv.phase_started hp) inv.disk_le_cache
      phase_before_effect := inv.phase_before_effect
      phase_after_effect := inv.phase_after_effect
      effect_implies_disk := fun h => Nat.le_trans (inv.effect_implies_disk h) inv.disk_le_cache
      terminal_implies_effect := inv.terminal_implies_effect
      disk_terminal_implies_effect := inv.terminal_implies_effect
      terminal_implies_disk_if_fsync := fun _ h => h
      reported_implies_disk_if_fsync := fun hrf hrep => by
        have hd : w1.walDisk = .terminal := inv.reported_implies_disk_if_fsync hrf hrep
        have hle := inv.disk_le_cache
        rw [hd] at hle
        cases hc : w1.walCache with
        | unissued => rw [hc] at hle; cases hle
        | intent => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 1 (Nat.le_of_succ_le hle))
        | started => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 2 hle)
        | terminal => rfl
      quarantined_inv := fun hq => by
        obtain ⟨hc, _, hnone⟩ := inv.quarantined_inv hq
        exact ⟨hc, hc, hnone⟩
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }
  | osReboot =>
    refine {
      disk_le_cache := Nat.le_refl _
      child_iff_lock := ⟨(fun h => by cases h), (fun h => False.elim (h rfl))⟩
      beforeStarted_cache := fun h => by cases h
      done_implies_terminal := fun h => by cases h
      cache_ge2_implies_disk_ge2 := fun h => h
      phase_started := by rintro (h | h | h) <;> cases h
      phase_before_effect := by rintro (h | h) <;> cases h
      phase_after_effect := by rintro (h | h) <;> cases h
      effect_implies_disk := inv.effect_implies_disk
      terminal_implies_effect := inv.disk_terminal_implies_effect
      disk_terminal_implies_effect := inv.disk_terminal_implies_effect
      terminal_implies_disk_if_fsync := fun _ h => h
      reported_implies_disk_if_fsync := inv.reported_implies_disk_if_fsync
      quarantined_inv := fun hq => by
        obtain ⟨_, hd, _⟩ := inv.quarantined_inv hq
        exact ⟨hd, hd, rfl⟩
      effect_le_one := inv.effect_le_one
      reported_sound := inv.reported_sound
    }

private theorem reach_safeInv {cfg : Config} (hstarted : cfg.startedFsync = true)
    {w : World} (hr : Reach cfg w) : SafeInv cfg.receiptFsync w := by
  induction hr with
  | init => exact safeInv_init cfg.receiptFsync
  | step _ hs ih => exact safeInv_step hstarted ih hs

/-- Theorem 1 (`asymmetric_fsync_safe`):
With `intentFsync = false`, `startedFsync = true`, and ANY `receiptFsync : Bool`,
every reachable state satisfies `effectCount ≤ 1` (`C ≤ 1`) and `reportedOk → effectCount = 1`. -/
theorem asymmetric_fsync_safe (receiptFsync : Bool) {w : World}
    (hr : Reach ⟨false, true, receiptFsync⟩ w) :
    w.effectCount ≤ 1 ∧ (w.reportedOk = true → w.effectCount = 1) := by
  have hinv := reach_safeInv rfl hr
  exact ⟨hinv.effect_le_one, hinv.reported_sound⟩

/-- Theorem 2 (`no_split_brain_with_receipt_fsync`):
When `receiptFsync = true` (`⟨false, true, true⟩`), NO reachable state across arbitrary
D1 crashes and D2 reboots can have both `reportedOk = true` and `quarantined = true`. -/
theorem no_split_brain_with_receipt_fsync {w : World}
    (hr : Reach ⟨false, true, true⟩ w) :
    ¬ (w.reportedOk = true ∧ w.quarantined = true) := by
  have hinv := reach_safeInv rfl hr
  rintro ⟨hrep, hquar⟩
  have hterm : w.walDisk = .terminal := hinv.reported_implies_disk_if_fsync rfl hrep
  have hst : w.walDisk = .started := (hinv.quarantined_inv hquar).2.1
  rw [hterm] at hst; cases hst

/-- Theorem 3 (`receipt_without_fsync_split_brain`):
When `receiptFsync = false` (`⟨false, true, false⟩`), `hostReportOk` followed by D2 `osReboot`
reaches split-brain: `reportedOk = true ∧ quarantined = true`!
This proves `receiptFsync = true` is a HARD consistency requirement whenever external `U4`
reporting is enabled (not merely a cost optimization). -/
theorem receipt_without_fsync_split_brain :
    ∃ w : World, Reach ⟨false, true, false⟩ w ∧
      w.effectCount = 1 ∧ w.reportedOk = true ∧ w.quarantined = true := by
  let cfg : Config := ⟨false, true, false⟩
  let w1 : World := ⟨.unissued, .unissued, .host, .none, 0, false, false⟩
  let w2 : World := ⟨.intent, .unissued, .host, .none, 0, false, false⟩
  let w3 : World := ⟨.intent, .unissued, .child, .beforeStarted, 0, false, false⟩
  let w4 : World := ⟨.started, .started, .child, .afterStartedBeforeEffect, 0, false, false⟩
  let w5 : World := ⟨.started, .started, .child, .afterEffectBeforeReceipt, 1, false, false⟩
  let w6 : World := ⟨.terminal, .started, .child, .done, 1, false, false⟩
  let w7 : World := ⟨.terminal, .started, .free, .none, 1, false, false⟩
  let w8 : World := ⟨.terminal, .started, .free, .none, 1, true, false⟩
  -- D2 OS reboot reverts `walCache` to `walDisk = .started` while external caller already saw `Ok`!
  let w9 : World := ⟨.started, .started, .free, .none, 1, true, false⟩
  let w10 : World := ⟨.started, .started, .host, .none, 1, true, false⟩
  let w11 : World := ⟨.started, .started, .free, .none, 1, true, true⟩
  have r1 : Reach cfg w1 := Reach.step Reach.init (Step.normal (NormalStep.hostAcquireLock initWorld rfl))
  have r2 : Reach cfg w2 := Reach.step r1 (Step.normal (NormalStep.hostWriteIntent w1 rfl rfl))
  have r3 : Reach cfg w3 := Reach.step r2 (Step.normal (NormalStep.hostSpawn w2 rfl rfl rfl))
  have r4 : Reach cfg w4 := Reach.step r3 (Step.normal (NormalStep.childWriteStarted w3 rfl rfl))
  have r5 : Reach cfg w5 := Reach.step r4 (Step.normal (NormalStep.childExternalEffect w4 rfl rfl))
  have r6 : Reach cfg w6 := Reach.step r5 (Step.normal (NormalStep.childWriteReceipt w5 rfl rfl))
  have r7 : Reach cfg w7 := Reach.step r6 (Step.normal (NormalStep.childCleanExit w6 rfl rfl))
  have r8 : Reach cfg w8 := Reach.step r7 (Step.normal (NormalStep.hostReportOk w7 rfl))
  have r9 : Reach cfg w9 := Reach.step r8 (Step.osReboot w8)
  have r10 : Reach cfg w10 := Reach.step r9 (Step.normal (NormalStep.hostAcquireLock w9 rfl))
  have r11 : Reach cfg w11 := Reach.step r10 (Step.normal (NormalStep.hostQuarantine w10 rfl rfl))
  exact ⟨w11, r11, rfl, rfl, rfl⟩

/-- Theorem 4 (`started_without_fsync_unsafe`):
If `startedFsync = false`, D2 `osReboot` reaches `effectCount = 2`. -/
theorem started_without_fsync_unsafe :
    ∃ w : World, Reach ⟨false, false, false⟩ w ∧ w.effectCount = 2 := by
  let cfg : Config := ⟨false, false, false⟩
  let w1 : World := ⟨.unissued, .unissued, .host, .none, 0, false, false⟩
  let w2 : World := ⟨.intent, .unissued, .host, .none, 0, false, false⟩
  let w3 : World := ⟨.intent, .unissued, .child, .beforeStarted, 0, false, false⟩
  let w4 : World := ⟨.started, .unissued, .child, .afterStartedBeforeEffect, 0, false, false⟩
  let w5 : World := ⟨.started, .unissued, .child, .afterEffectBeforeReceipt, 1, false, false⟩
  let w6 : World := ⟨.unissued, .unissued, .free, .none, 1, false, false⟩
  let w7 : World := ⟨.unissued, .unissued, .host, .none, 1, false, false⟩
  let w8 : World := ⟨.intent, .unissued, .host, .none, 1, false, false⟩
  let w9 : World := ⟨.intent, .unissued, .child, .beforeStarted, 1, false, false⟩
  let w10 : World := ⟨.started, .unissued, .child, .afterStartedBeforeEffect, 1, false, false⟩
  let w11 : World := ⟨.started, .unissued, .child, .afterEffectBeforeReceipt, 2, false, false⟩
  have r1 : Reach cfg w1 := Reach.step Reach.init (Step.normal (NormalStep.hostAcquireLock initWorld rfl))
  have r2 : Reach cfg w2 := Reach.step r1 (Step.normal (NormalStep.hostWriteIntent w1 rfl rfl))
  have r3 : Reach cfg w3 := Reach.step r2 (Step.normal (NormalStep.hostSpawn w2 rfl rfl rfl))
  have r4 : Reach cfg w4 := Reach.step r3 (Step.normal (NormalStep.childWriteStarted w3 rfl rfl))
  have r5 : Reach cfg w5 := Reach.step r4 (Step.normal (NormalStep.childExternalEffect w4 rfl rfl))
  have r6 : Reach cfg w6 := Reach.step r5 (Step.osReboot w5)
  have r7 : Reach cfg w7 := Reach.step r6 (Step.normal (NormalStep.hostAcquireLock w6 rfl))
  have r8 : Reach cfg w8 := Reach.step r7 (Step.normal (NormalStep.hostWriteIntent w7 rfl rfl))
  have r9 : Reach cfg w9 := Reach.step r8 (Step.normal (NormalStep.hostSpawn w8 rfl rfl rfl))
  have r10 : Reach cfg w10 := Reach.step r9 (Step.normal (NormalStep.childWriteStarted w9 rfl rfl))
  have r11 : Reach cfg w11 := Reach.step r10 (Step.normal (NormalStep.childExternalEffect w10 rfl rfl))
  exact ⟨w11, r11, rfl⟩

/-! ### Universal Crash-Free Recovery Theorems (`∀ w, Reach ... → ∃ w', CrashFreeStar ...`) -/

private theorem finish_from_beforeStarted {w : World}
    (hlock : w.lockOwner = .child) (hp : w.childPhase = .beforeStarted)
    (heff : w.effectCount = 0) (hq : w.quarantined = false) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  let cfg : Config := ⟨false, true, true⟩
  let w1 := { w with walCache := .started, walDisk := .started, childPhase := .afterStartedBeforeEffect }
  let w2 := { w1 with effectCount := w1.effectCount + 1, childPhase := .afterEffectBeforeReceipt }
  let w3 := { w2 with walCache := .terminal, walDisk := .terminal, childPhase := .done }
  let w4 := { w3 with lockOwner := .free, childPhase := .none }
  let w5 := { w4 with reportedOk := true }
  have s1 : NormalStep cfg w w1 := NormalStep.childWriteStarted w hlock hp
  have s2 : NormalStep cfg w1 w2 := NormalStep.childExternalEffect w1 hlock rfl
  have s3 : NormalStep cfg w2 w3 := NormalStep.childWriteReceipt w2 hlock rfl
  have s4 : NormalStep cfg w3 w4 := NormalStep.childCleanExit w3 hlock rfl
  have s5 : NormalStep cfg w4 w5 := NormalStep.hostReportOk w4 rfl
  refine ⟨w5, CrashFreeStar.step s1 (CrashFreeStar.step s2 (CrashFreeStar.step s3
    (CrashFreeStar.step s4 (crashFreeStar_one s5)))), ?_, rfl, hq⟩
  change w.effectCount + 1 = 1
  rw [heff]

private theorem finish_from_afterStarted {w : World}
    (hlock : w.lockOwner = .child) (hp : w.childPhase = .afterStartedBeforeEffect)
    (heff : w.effectCount = 0) (hq : w.quarantined = false) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  let cfg : Config := ⟨false, true, true⟩
  let w2 := { w with effectCount := w.effectCount + 1, childPhase := .afterEffectBeforeReceipt }
  let w3 := { w2 with walCache := .terminal, walDisk := .terminal, childPhase := .done }
  let w4 := { w3 with lockOwner := .free, childPhase := .none }
  let w5 := { w4 with reportedOk := true }
  have s2 : NormalStep cfg w w2 := NormalStep.childExternalEffect w hlock hp
  have s3 : NormalStep cfg w2 w3 := NormalStep.childWriteReceipt w2 hlock rfl
  have s4 : NormalStep cfg w3 w4 := NormalStep.childCleanExit w3 hlock rfl
  have s5 : NormalStep cfg w4 w5 := NormalStep.hostReportOk w4 rfl
  refine ⟨w5, CrashFreeStar.step s2 (CrashFreeStar.step s3
    (CrashFreeStar.step s4 (crashFreeStar_one s5))), ?_, rfl, hq⟩
  change w.effectCount + 1 = 1
  rw [heff]

private theorem finish_from_afterEffect {w : World}
    (hlock : w.lockOwner = .child) (hp : w.childPhase = .afterEffectBeforeReceipt)
    (heff : w.effectCount = 1) (hq : w.quarantined = false) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  let cfg : Config := ⟨false, true, true⟩
  let w3 := { w with walCache := .terminal, walDisk := .terminal, childPhase := .done }
  let w4 := { w3 with lockOwner := .free, childPhase := .none }
  let w5 := { w4 with reportedOk := true }
  have s3 : NormalStep cfg w w3 := NormalStep.childWriteReceipt w hlock hp
  have s4 : NormalStep cfg w3 w4 := NormalStep.childCleanExit w3 hlock rfl
  have s5 : NormalStep cfg w4 w5 := NormalStep.hostReportOk w4 rfl
  exact ⟨w5, CrashFreeStar.step s3 (CrashFreeStar.step s4 (crashFreeStar_one s5)), heff, rfl, hq⟩

private theorem finish_from_intent_host {w : World}
    (hlock : w.lockOwner = .host) (hcache : w.walCache = .intent)
    (hnone : w.childPhase = .none) (heff : w.effectCount = 0) (hq : w.quarantined = false) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  let cfg : Config := ⟨false, true, true⟩
  let ws := { w with lockOwner := .child, childPhase := .beforeStarted }
  have s0 : NormalStep cfg w ws := NormalStep.hostSpawn w hlock hcache hnone
  obtain ⟨w', hstar, he, hr, hq'⟩ := finish_from_beforeStarted (w := ws) rfl rfl heff hq
  exact ⟨w', CrashFreeStar.step s0 hstar, he, hr, hq'⟩

/-- Theorem 5 (`pre_started_recovers_cleanly` — UNIVERSAL):
From EVERY reachable state `w` of `⟨false, true, true⟩` whose `walCache` has not yet reached
`.started` (`w.walCache.rank ≤ 1` — including after ANY number of D1 host/child crashes and
D2 OS reboots), there exists a crash-free execution (`CrashFreeStar`) reaching
`effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`. -/
theorem pre_started_recovers_cleanly {w : World}
    (hr : Reach ⟨false, true, true⟩ w) (hle : w.walCache.rank ≤ 1) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  have inv := reach_safeInv rfl hr
  have hdisk_le1 : w.walDisk.rank ≤ 1 := Nat.le_trans inv.disk_le_cache hle
  have heff0 : w.effectCount = 0 := by
    cases he : w.effectCount with
    | zero => rfl
    | succ m =>
      have h2 := inv.effect_implies_disk (by rw [he]; exact Nat.zero_lt_succ m)
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hdisk_le1 (by decide)) h2)
  have hq : w.quarantined = false := by
    cases hqb : w.quarantined with
    | false => rfl
    | true =>
      have hst := (inv.quarantined_inv hqb).1
      rw [hst] at hle
      exact False.elim (Nat.not_succ_le_self 1 hle)
  cases hlo : w.lockOwner with
  | child =>
    have hne := inv.child_iff_lock.1 hlo
    cases hp : w.childPhase with
    | none => exact False.elim (hne hp)
    | beforeStarted => exact finish_from_beforeStarted hlo hp heff0 hq
    | afterStartedBeforeEffect =>
      have h2 := inv.phase_started (Or.inl hp)
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hdisk_le1 (by decide)) h2)
    | afterEffectBeforeReceipt =>
      have h2 := inv.phase_started (Or.inr (Or.inl hp))
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hdisk_le1 (by decide)) h2)
    | done =>
      have h2 := inv.phase_started (Or.inr (Or.inr hp))
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hdisk_le1 (by decide)) h2)
  | host =>
    have hnone := child_none_of_not_child inv (by rw [hlo]; intro h; cases h)
    cases hc : w.walCache with
    | unissued =>
      let wi := { w with walCache := .intent, walDisk := w.walDisk }
      have s1 : NormalStep ⟨false, true, true⟩ w wi := NormalStep.hostWriteIntent w hlo hc
      obtain ⟨w', hstar, he, hrep, hq'⟩ := finish_from_intent_host (w := wi) hlo rfl hnone heff0 hq
      exact ⟨w', CrashFreeStar.step s1 hstar, he, hrep, hq'⟩
    | intent => exact finish_from_intent_host hlo hc hnone heff0 hq
    | started => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 1 hle)
    | terminal => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 1 (Nat.le_of_succ_le hle))
  | free =>
    have hnone := child_none_of_not_child inv (by rw [hlo]; intro h; cases h)
    let wa := { w with lockOwner := .host }
    have s0 : NormalStep ⟨false, true, true⟩ w wa := NormalStep.hostAcquireLock w hlo
    cases hc : w.walCache with
    | unissued =>
      let wi := { wa with walCache := .intent, walDisk := wa.walDisk }
      have s1 : NormalStep ⟨false, true, true⟩ wa wi := NormalStep.hostWriteIntent wa rfl hc
      obtain ⟨w', hstar, he, hrep, hq'⟩ := finish_from_intent_host (w := wi) rfl rfl hnone heff0 hq
      exact ⟨w', CrashFreeStar.step s0 (CrashFreeStar.step s1 hstar), he, hrep, hq'⟩
    | intent =>
      obtain ⟨w', hstar, he, hrep, hq'⟩ := finish_from_intent_host (w := wa) rfl hc hnone heff0 hq
      exact ⟨w', CrashFreeStar.step s0 hstar, he, hrep, hq'⟩
    | started => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 1 hle)
    | terminal => rw [hc] at hle; exact False.elim (Nat.not_succ_le_self 1 (Nat.le_of_succ_le hle))

/-- Theorem 6 (`receipt_fsync_survives_any_reboot` — UNIVERSAL):
From EVERY reachable state `w` of `⟨false, true, true⟩` where `Receipt` has been committed
(`w.walCache = .terminal`), immediately after D2 `osReboot` (`rebootOf w`), a crash-free
execution recovers directly to `effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`.
(Notice: this theorem is FALSE if `receiptFsync = false` — verified by negative mutation M5!) -/
theorem receipt_fsync_survives_any_reboot {w : World}
    (hr : Reach ⟨false, true, true⟩ w) (hterm : w.walCache = .terminal) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ (rebootOf w) w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  have inv := reach_safeInv rfl hr
  have hdisk : w.walDisk = .terminal := inv.terminal_implies_disk_if_fsync rfl hterm
  have heff : w.effectCount = 1 := inv.terminal_implies_effect hterm
  have hq : w.quarantined = false := by
    cases hqb : w.quarantined with
    | false => rfl
    | true =>
      have hst := (inv.quarantined_inv hqb).1
      rw [hterm] at hst; cases hst
  let wreb := rebootOf w
  let wfin := { wreb with reportedOk := true }
  have hcache_reb : wreb.walCache = .terminal := hdisk
  have s1 : NormalStep ⟨false, true, true⟩ wreb wfin := NormalStep.hostReportOk wreb hcache_reb
  exact ⟨wfin, crashFreeStar_one s1, heff, rfl, hq⟩

/-- Theorem 7 (`global_deadlock_free` — UNIVERSAL):
From EVERY reachable state `w` of `⟨false, true, true⟩`, there exists a crash-free execution
reaching a terminal resolution (`reportedOk = true ∨ quarantined = true`). -/
theorem global_deadlock_free {w : World} (hr : Reach ⟨false, true, true⟩ w) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ w w' ∧
      (w'.reportedOk = true ∨ w'.quarantined = true) := by
  have inv := reach_safeInv rfl hr
  cases hqb : w.quarantined with
  | true => exact ⟨w, CrashFreeStar.refl w, Or.inr hqb⟩
  | false =>
    cases hc : w.walCache with
    | unissued =>
      obtain ⟨w', hstar, _, hrep, _⟩ :=
        pre_started_recovers_cleanly hr (by rw [hc]; decide)
      exact ⟨w', hstar, Or.inl hrep⟩
    | intent =>
      obtain ⟨w', hstar, _, hrep, _⟩ :=
        pre_started_recovers_cleanly hr (by rw [hc]; decide)
      exact ⟨w', hstar, Or.inl hrep⟩
    | terminal =>
      let wfin := { w with reportedOk := true }
      exact ⟨wfin, crashFreeStar_one (NormalStep.hostReportOk w hc), Or.inl rfl⟩
    | started =>
      cases hlo : w.lockOwner with
      | child =>
        have hne := inv.child_iff_lock.1 hlo
        cases hp : w.childPhase with
        | none => exact False.elim (hne hp)
        | beforeStarted =>
          have hi := inv.beforeStarted_cache hp
          rw [hc] at hi; cases hi
        | afterStartedBeforeEffect =>
          have heff0 := inv.phase_before_effect (Or.inr hp)
          obtain ⟨w', hstar, _, hrep, _⟩ := finish_from_afterStarted hlo hp heff0 hqb
          exact ⟨w', hstar, Or.inl hrep⟩
        | afterEffectBeforeReceipt =>
          have heff1 := inv.phase_after_effect (Or.inl hp)
          obtain ⟨w', hstar, _, hrep, _⟩ := finish_from_afterEffect hlo hp heff1 hqb
          exact ⟨w', hstar, Or.inl hrep⟩
        | done =>
          have ht := inv.done_implies_terminal hp
          rw [hc] at ht; cases ht
      | host =>
        let wq := { w with quarantined := true, lockOwner := .free }
        exact ⟨wq, crashFreeStar_one (NormalStep.hostQuarantine w hlo hc), Or.inr rfl⟩
      | free =>
        let wa := { w with lockOwner := .host }
        let wq := { wa with quarantined := true, lockOwner := .free }
        have s1 : NormalStep ⟨false, true, true⟩ w wa := NormalStep.hostAcquireLock w hlo
        have s2 : NormalStep ⟨false, true, true⟩ wa wq := NormalStep.hostQuarantine wa rfl hc
        exact ⟨wq, CrashFreeStar.step s1 (crashFreeStar_one s2), Or.inr rfl⟩

private theorem hostCrashOf_child {w : World} (h : w.lockOwner = .child) :
    hostCrashOf w = w := by
  cases w with
  | mk wc wd lo cp ec ro q =>
    cases h
    rfl

/-- Theorem 8 (`host_only_crash_never_quarantines` — UNIVERSAL):
From EVERY reachable state `w` of `⟨false, true, true⟩` where the child holds `flock`
(`w.lockOwner = .child`), a D1 host-only process crash (`hostCrashOf w`) leaves the child alive
and ALWAYS admits a crash-free execution reaching `effectCount = 1 ∧ reportedOk = true ∧ quarantined = false`
(zero false quarantine!). -/
theorem host_only_crash_never_quarantines {w : World}
    (hr : Reach ⟨false, true, true⟩ w) (hchild : w.lockOwner = .child) :
    ∃ w', CrashFreeStar ⟨false, true, true⟩ (hostCrashOf w) w' ∧
      w'.effectCount = 1 ∧ w'.reportedOk = true ∧ w'.quarantined = false := by
  rw [hostCrashOf_child hchild]
  have inv := reach_safeInv rfl hr
  have hne := inv.child_iff_lock.1 hchild
  have hq : w.quarantined = false := by
    cases hqb : w.quarantined with
    | false => rfl
    | true => exact False.elim (hne (inv.quarantined_inv hqb).2.2)
  cases hp : w.childPhase with
  | none => exact False.elim (hne hp)
  | beforeStarted =>
    exact finish_from_beforeStarted hchild hp (inv.phase_before_effect (Or.inl hp)) hq
  | afterStartedBeforeEffect =>
    exact finish_from_afterStarted hchild hp (inv.phase_before_effect (Or.inr hp)) hq
  | afterEffectBeforeReceipt =>
    exact finish_from_afterEffect hchild hp (inv.phase_after_effect (Or.inl hp)) hq
  | done =>
    have hterm : w.walCache = .terminal := inv.done_implies_terminal hp
    have heff1 : w.effectCount = 1 := inv.phase_after_effect (Or.inr hp)
    let w1 := { w with lockOwner := .free, childPhase := .none }
    let w2 := { w1 with reportedOk := true }
    have s1 : NormalStep ⟨false, true, true⟩ w w1 := NormalStep.childCleanExit w hchild hp
    have s2 : NormalStep ⟨false, true, true⟩ w1 w2 := NormalStep.hostReportOk w1 hterm
    exact ⟨w2, CrashFreeStar.step s1 (crashFreeStar_one s2), heff1, rfl, hq⟩

/-! ### TOCTOU Counterexample: Reading WAL BEFORE Acquiring `flock` Reaches `C = 2` -/

structure ToctouWorld where
  walCache    : WalState
  lockOwner   : LockOwner
  childPhase  : ChildPhase
  staleWalObs : Option WalState
  effectCount : Nat
  deriving DecidableEq, Repr

inductive ToctouStep : ToctouWorld → ToctouWorld → Prop where
  /-- Buggy host reads WAL (`walCache`) BEFORE calling `flock`! -/
  | hostReadWalFirst (w : ToctouWorld) :
      ToctouStep w { w with staleWalObs := some w.walCache }
  /-- Live child writes `Started`, executes external effect (`C = 1`), writes `Receipt`, and exits. -/
  | childRunAndExit (w : ToctouWorld) :
      w.lockOwner = .child →
      w.childPhase = .beforeStarted →
      ToctouStep w { w with
        walCache    := .terminal
        lockOwner   := .free
        childPhase  := .none
        effectCount := w.effectCount + 1 }
  /-- Buggy host now acquires `flock` (succeeds because child just exited!) and spawns
      based on its STALE `staleWalObs = some .intent`! -/
  | hostLockAndSpawnFromStale (w : ToctouWorld) :
      w.lockOwner = .free →
      w.staleWalObs = some .intent →
      ToctouStep w { w with
        lockOwner   := .child
        childPhase  := .beforeStarted
        staleWalObs := none }

inductive ToctouReach : ToctouWorld → Prop where
  /-- Starts from a valid D1 host-crash recovery state: `Intent` in WAL, first child alive (`beforeStarted`). -/
  | init : ToctouReach ⟨.intent, .child, .beforeStarted, none, 0⟩
  | step {a b : ToctouWorld} : ToctouReach a → ToctouStep a b → ToctouReach b

/-- Theorem 8 (`read_before_lock_toctou_unsafe`):
If a restarting host reads WAL BEFORE calling `flock(LOCK_EX | LOCK_NB)`, a live child can
finish (`C = 1`) and exit between the WAL read and the `flock` call; the host then acquires
the freed lock and re-spawns from its stale `Intent` reading, reaching `effectCount = 2`! -/
theorem read_before_lock_toctou_unsafe :
    ∃ w : ToctouWorld, ToctouReach w ∧ w.effectCount = 2 := by
  let w0 : ToctouWorld := ⟨.intent, .child, .beforeStarted, none, 0⟩
  let w1 : ToctouWorld := ⟨.intent, .child, .beforeStarted, some .intent, 0⟩
  let w2 : ToctouWorld := ⟨.terminal, .free, .none, some .intent, 1⟩
  let w3 : ToctouWorld := ⟨.terminal, .child, .beforeStarted, none, 1⟩
  let w4 : ToctouWorld := ⟨.terminal, .free, .none, none, 2⟩
  have r1 := ToctouReach.step ToctouReach.init (ToctouStep.hostReadWalFirst w0)
  have r2 := ToctouReach.step r1 (ToctouStep.childRunAndExit w1 rfl rfl)
  have r3 := ToctouReach.step r2 (ToctouStep.hostLockAndSpawnFromStale w2 rfl rfl)
  have r4 := ToctouReach.step r3 (ToctouStep.childRunAndExit w3 rfl rfl)
  exact ⟨w4, r4, rfl⟩

/-! ### Comparison: Schema A (2-state WAL) & Schema B (3-state WAL) -/

inductive Wal2 where
  | unissued | terminal
  deriving DecidableEq, Repr

structure World2 where
  wal : Wal2
  lockHeld : Bool
  childAlive : Bool
  effectCount : Nat
  deriving DecidableEq, Repr

inductive Step2 : World2 → World2 → Prop where
  | hostSpawn (w : World2) :
      w.wal = .unissued → w.lockHeld = false → w.childAlive = false →
      Step2 w { w with lockHeld := true, childAlive := true }
  | childExternalEffect (w : World2) :
      w.lockHeld = true → w.childAlive = true →
      Step2 w { w with effectCount := w.effectCount + 1 }
  | childExitOrCrash (w : World2) :
      w.lockHeld = true →
      Step2 w { w with lockHeld := false, childAlive := false }

inductive Reach2 : World2 → Prop where
  | init : Reach2 ⟨.unissued, false, false, 0⟩
  | step {a b : World2} : Reach2 a → Step2 a b → Reach2 b

theorem schemaA_unsafe : ∃ w : World2, Reach2 w ∧ w.effectCount = 2 := by
  let w0 : World2 := ⟨.unissued, false, false, 0⟩
  let w1 : World2 := ⟨.unissued, true, true, 0⟩
  let w2 : World2 := ⟨.unissued, true, true, 1⟩
  let w3 : World2 := ⟨.unissued, false, false, 1⟩
  let w4 : World2 := ⟨.unissued, true, true, 1⟩
  let w5 : World2 := ⟨.unissued, true, true, 2⟩
  have r1 := Reach2.step Reach2.init (Step2.hostSpawn w0 rfl rfl rfl)
  have r2 := Reach2.step r1 (Step2.childExternalEffect w1 rfl rfl)
  have r3 := Reach2.step r2 (Step2.childExitOrCrash w2 rfl)
  have r4 := Reach2.step r3 (Step2.hostSpawn w3 rfl rfl rfl)
  have r5 := Reach2.step r4 (Step2.childExternalEffect w4 rfl rfl)
  exact ⟨w5, r5, rfl⟩

inductive Wal3 where
  | unissued | issued | terminal
  deriving DecidableEq, Repr

structure World3 where
  walCache : Wal3
  walDisk : Wal3
  lockHeld : Bool
  childAlive : Bool
  effectCount : Nat
  deriving DecidableEq, Repr

def initWorld3 : World3 := ⟨.unissued, .unissued, false, false, 0⟩

inductive Step3 : World3 → World3 → Prop where
  | hostWriteIssued (w : World3) :
      w.walCache = .unissued → w.lockHeld = false →
      Step3 w { w with walCache := .issued, walDisk := .issued }
  | hostSpawn (w : World3) :
      w.walCache = .issued → w.lockHeld = false → w.childAlive = false →
      Step3 w { w with lockHeld := true, childAlive := true }
  | childExternalEffect (w : World3) :
      w.lockHeld = true → w.childAlive = true →
      Step3 w { w with effectCount := w.effectCount + 1 }
  | childExitOrCrash (w : World3) :
      w.lockHeld = true →
      Step3 w { w with lockHeld := false, childAlive := false }
  | hostProcessCrash (w : World3) : Step3 w w

inductive Reach3 : World3 → Prop where
  | init : Reach3 initWorld3
  | step {a b : World3} : Reach3 a → Step3 a b → Reach3 b

theorem schemaB_prespawn_alias :
    ∃ w0 w1 : World3,
      Reach3 w0 ∧ Reach3 w1 ∧
      w0.walCache = w1.walCache ∧ w0.lockHeld = w1.lockHeld ∧
      w0.effectCount = 0 ∧ w1.effectCount = 1 := by
  let a1 : World3 := ⟨.issued, .issued, false, false, 0⟩
  let b2 : World3 := ⟨.issued, .issued, true, true, 0⟩
  let b3 : World3 := ⟨.issued, .issued, true, true, 1⟩
  let b4 : World3 := ⟨.issued, .issued, false, false, 1⟩
  have r0 := Reach3.step Reach3.init (Step3.hostWriteIssued initWorld3 rfl rfl)
  have r1 := Reach3.step r0 (Step3.hostSpawn a1 rfl rfl rfl)
  have r2 := Reach3.step r1 (Step3.childExternalEffect b2 rfl rfl)
  have r3 := Reach3.step r2 (Step3.childExitOrCrash b3 rfl)
  exact ⟨a1, b4, r0, r3, rfl, rfl, rfl, rfl⟩

end MacOSRecovery
