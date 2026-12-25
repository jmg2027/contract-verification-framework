import T4v3Cert
set_option autoImplicit false

/-!
# QuotaCooldownPlant: Real-World 0-Bit vs 1-Bit Rolling-Memory Trade-Off in `T4v3`

Addresses Reviewer §5.2: models **remote AI provider quota exhaustion & cooldown routing**,
where probing a throttled remote provider incurs a 20s timeout vs a 5s local fallback vs a 1s
healthy remote call.

Demonstrates a dramatic, certified Rolling-Memory trade-off in zero-axiom Lean 4 (`scale = 100`,
i.e. centiseconds, `den = 100`):
- **0-bit always-Remote**: nominal `[733, 734]` (`7.33 s`), worst `2000` (`20.00 s`)
- **0-bit always-Fallback** (best 0-bit policy): nominal `500` (`5.00 s`), worst `500` (`5.00 s`)
- **1-bit RollingMemory (`policy1Bit`)**: nominal **`360` (`3.60 s`)** — **28.0% lower nominal cost**
  than the best 0-bit policy, certified via `bwc_dominates` (`policy1Bit_beats_best_0bit_nominal`)!
- **Global Dual Lower Bound (`g* = 233`, `2.33 s`)**: over ALL reachable-legal deterministic
  feedback policies of arbitrary memory `M`, closing the exact Primal–Dual gap `≤ 127` (`1.27 s`)!
-/

namespace QuotaCooldownPlant

open T4v3

inductive Health where
  | healthy
  | throttled
  deriving DecidableEq, Repr

/-- Disturbance: `(noisyThrottleSignal, flipHealth)`. -/
abbrev QEvent := Bool × Bool

inductive Route where
  | tryRemote
  | useFallback
  deriving DecidableEq, Repr

def qEvents : List QEvent :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem qEvents_cover (e : QEvent) : e ∈ qEvents := by
  obtain ⟨sig, fl⟩ := e
  cases sig <;> cases fl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- Transition & noisy observation weights (`den = 100`):
    - `Healthy`: 90% stay / 10% flip; 90% signal `false` / 10% false-positive `true`.
    - `Throttled`: 80% stay / 20% recover; 80% signal `true` / 20% false-negative `false`.
    Stationary: `P(Healthy) = 2/3, P(Throttled) = 1/3`. -/
def qWeight (h : Health) (e : QEvent) : Nat :=
  match h with
  | .healthy =>
    match e.1 with
    | false => if e.2 then 9 else 81
    | true  => if e.2 then 1 else 9
  | .throttled =>
    match e.1 with
    | false => if e.2 then 4 else 16
    | true  => if e.2 then 16 else 64

def qMove (h : Health) (fl : Bool) : Health :=
  match h with
  | .healthy   => if fl then .throttled else .healthy
  | .throttled => if fl then .healthy else .throttled

/-- Per-call latency in centiseconds (`scale = 100`):
    `tryRemote`: `100` (1.0s) if healthy, `2000` (20.0s timeout) if throttled.
    `useFallback`: `500` (5.0s local fallback) always. -/
def qPrice (h : Health) (a : Route) : Nat :=
  match a with
  | .useFallback => 500
  | .tryRemote =>
    match h with
    | .healthy   => 100
    | .throttled => 2000

def quotaPlant : Plant Health QEvent Bool Route where
  init     := .healthy
  alphabet := qEvents
  den      := 100
  scale    := 100
  observe  := fun _ e => e.1
  weight   := qWeight
  move     := fun h e _ => qMove h e.2
  price    := fun h _ a => qPrice h a
  legal    := fun _ _ _ => true

/-- 0-bit Policy A: always `tryRemote` (nominal `7.33 s`). -/
def policy0Remote : Policy Unit Bool Route where
  init   := ()
  update := fun _ _ => ()
  output := fun _ => .tryRemote

/-- 0-bit Policy B: always `useFallback` (best 0-bit policy, nominal `5.00 s`). -/
def policy0Fallback : Policy Unit Bool Route where
  init   := ()
  update := fun _ _ => ()
  output := fun _ => .useFallback

/-- 1-bit Rolling-Memory Policy: stores noisy throttle signal `m : Bool` (`false => tryRemote`,
    `true => useFallback`), cutting nominal cost by 28% (`5.00 s → 3.60 s`). -/
def policy1Bit : Policy Bool Bool Route where
  init   := false
  update := fun _ obs => obs
  output := fun m => if m then .useFallback else .tryRemote

def g0Remote   : Graph (Health × Unit) QEvent := close quotaPlant policy0Remote
def g0Fallback : Graph (Health × Unit) QEvent := close quotaPlant policy0Fallback
def g1Bit      : Graph (Health × Bool) QEvent := close quotaPlant policy1Bit

def cert0Remote : Cert (Health × Unit) QEvent where
  inv     := [(.healthy, ()), (.throttled, ())]
  low     := 733
  high    := 734
  hLo     := fun s => match s.1 with | .healthy => 0 | .throttled => 6333
  hHi     := fun s => match s.1 with | .healthy => 0 | .throttled => 6334
  worstLo := 2000
  worstHi := 2000
  bias    := fun _ => 0
  bound   := 6334
  lead    := [(false, true)]
  cycle   := [(false, false)]

def cert0Fallback : Cert (Health × Unit) QEvent where
  inv     := [(.healthy, ()), (.throttled, ())]
  low     := 500
  high    := 500
  hLo     := fun _ => 0
  hHi     := fun _ => 0
  worstLo := 500
  worstHi := 500
  bias    := fun _ => 0
  bound   := 0
  lead    := []
  cycle   := [(false, false)]

def cert1Bit : Cert (Health × Bool) QEvent where
  inv     := [(.healthy, false), (.healthy, true), (.throttled, false), (.throttled, true)]
  low     := 360
  high    := 360
  hLo     := fun s => match s.1 with | .healthy => 0 | .throttled => 2200
  hHi     := fun s => match s.1 with | .healthy => 0 | .throttled => 2200
  worstLo := 2000
  worstHi := 2000
  bias    := fun _ => 0
  bound   := 2200
  lead    := [(false, true)]
  cycle   := [(false, false)]

theorem verify0Remote_ok   : verify g0Remote cert0Remote = true := rfl
theorem verify0Fallback_ok : verify g0Fallback cert0Fallback = true := rfl
theorem verify1Bit_ok      : verify g1Bit cert1Bit = true := rfl

theorem quota_0bit_remote_certified : Checked g0Remote cert0Remote :=
  sound qEvents_cover verify0Remote_ok

theorem quota_0bit_fallback_certified : Checked g0Fallback cert0Fallback :=
  sound qEvents_cover verify0Fallback_ok

theorem quota_1bit_certified : Checked g1Bit cert1Bit :=
  sound qEvents_cover verify1Bit_ok

/-- Theorem (`policy1Bit_beats_best_0bit_nominal`):
    In the quota/cooldown routing plant, the 1-bit Rolling-Memory controller (`3.60 s`)
    STRICTLY dominates the best 0-bit controller (`5.00 s`) across ALL sufficiently large
    horizons `n` (28.0% cost reduction from 1 bit of memory!). -/
theorem policy1Bit_beats_best_0bit_nominal :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ xs0 : List QEvent, xs0.length = n ∧
        ∀ xs1 : List QEvent, xs1.length = n →
          bwcMass g1Bit 1 0 n xs1 < bwcMass g0Fallback 1 0 n xs0 :=
  bwc_dominates quota_1bit_certified quota_0bit_fallback_certified rfl rfl 1 0 (by decide)

/-- Global Dual Lower Bound (`gStar = 233`, i.e. `2.33 s`) across ALL reachable-legal deterministic
    policies of arbitrary memory `M` (even omniscient policies seeing `Health`!). -/
def dualCertQuota : DualCert Health where
  invW  := [.healthy, .throttled]
  gStar := 233
  pot   := fun h => match h with | .healthy => 0 | .throttled => 1333
  bound := 1333

private theorem dual_quota_healthy (a0 a1 : Route) :
    quotaPlant.den * (dualCertQuota.gStar + dualCertQuota.pot .healthy) ≤
      tot qEvents (fun x =>
        qWeight .healthy x *
          (qPrice .healthy (if x.1 then a1 else a0) + dualCertQuota.pot (qMove .healthy x.2))) := by
  cases a0 <;> cases a1 <;> decide

private theorem dual_quota_throttled (a0 a1 : Route) :
    quotaPlant.den * (dualCertQuota.gStar + dualCertQuota.pot .throttled) ≤
      tot qEvents (fun x =>
        qWeight .throttled x *
          (qPrice .throttled (if x.1 then a1 else a0) + dualCertQuota.pot (qMove .throttled x.2))) := by
  cases a0 <;> cases a1 <;> decide

theorem quota_dual_certified : DualChecked quotaPlant dualCertQuota := by
  refine ⟨List.Mem.head _, ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro w _; cases w <;> decide
  · intro w _; cases w <;> decide
  · intro w _ x _ _
    obtain ⟨_, fl⟩ := x
    cases w <;> cases fl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.head _
  · intro w _ f _
    cases w with
    | healthy =>
      exact dual_quota_healthy (f false) (f true)
    | throttled =>
      exact dual_quota_throttled (f false) (f true)

/-- Theorem (`quota_1bit_primal_dual_gap`):
    Certifies the exact Primal–Dual optimality gap (`≤ 127` centiseconds = `1.27 s`) of `policy1Bit`
    against EVERY reachable-legal deterministic policy of arbitrary memory `M`! -/
theorem quota_1bit_primal_dual_gap {M : Type} (pAny : Policy M Bool Route)
    (hleg : PolicyLegal quotaPlant dualCertQuota.invW pAny) (n : Nat) :
    mass g1Bit (quotaPlant.init, policy1Bit.init) n ≤
      mass (close quotaPlant pAny) (quotaPlant.init, pAny.init) n +
        (n * 127 + 2200 + 1333) * 100 ^ n :=
  primal_dual_gap quota_1bit_certified quota_dual_certified pAny hleg 127 (by decide) n

end QuotaCooldownPlant
