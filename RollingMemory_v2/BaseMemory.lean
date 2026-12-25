import Synthesis
set_option autoImplicit false

namespace BaseMemory
open Tradeoffs

/-- c의 나머지 다섯 축만 고정한다. 저장할 수 있는 코드는 2^b개다. -/
def Can (c : Caps) (b : Nat) : Prop :=
  ∃ save : Bool → Fin (2 ^ b), (task {c with memory := true} save).Feasible

/-- 0비트에서도 코드 하나는 있지만 과거의 두 값을 구분할 수 없다. -/
theorem zero_code (i : Fin (2 ^ 0)) : i = ⟨0, by decide⟩ :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))

theorem zero_iff (c : Caps) : Can c 0 ↔ Realizable {c with memory := false} := by
  constructor
  · rintro ⟨save, _, p, works⟩
    refine ⟨id, ⟨.lost, trivial⟩, fun j => p (⟨0, by decide⟩, j.2), ?_⟩
    intro w hw
    have h := works w hw
    dsimp only [task] at h
    rw [zero_code (save _)] at h
    exact h
  · rintro ⟨save, _, p, works⟩
    exact ⟨fun _ => ⟨0, by decide⟩, ⟨.lost, trivial⟩, fun j => p (save false, j.2), fun w hw => works w hw⟩

def store (b : Nat) (hb : 0 < b) : Bool → Fin (2 ^ b)
  | false => ⟨0, Nat.pow_pos (by decide)⟩
  | true => ⟨1, Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hb⟩

def replay {M : Type} {b : Nat} (save : Bool → M) (p : M × Bool → Action)
    (j : Fin (2 ^ b) × Bool) : Action :=
  p (save (decide (j.1.val = 1)), j.2)

/-- 1비트 이상이면 원래 관측을 보존했다가 임의의 인코딩과 정책을 그대로 재현한다.
정책의 성공 여부와 관계없이 모든 세계에서 행동이 일치한다. -/
theorem simulate {M : Type} (c : Caps) (save : Bool → M) (p : M × Bool → Action)
    (b : Nat) (hb : 0 < b) (w : World) :
    replay save p ((task {c with memory := true} (store b hb)).signal w) =
      p ((task {c with memory := true} save).signal w) := by
  cases w <;> rfl

theorem positive_iff (c : Caps) (b : Nat) (hb : 0 < b) :
    Can c b ↔ Realizable {c with memory := true} := by
  constructor
  · rintro ⟨save, ok⟩
    exact one_bit_enough _ save ok
  · rintro ⟨save, ne, p, works⟩
    refine ⟨store b hb, ne, replay save p, ?_⟩
    intro w hw
    rw [simulate]
    exact works w hw

theorem saturation (c : Caps) (b : Nat) (hb : 0 < b) : Can c b ↔ Can c 1 :=
  (positive_iff c b hb).trans (positive_iff c 1 (by decide)).symm

theorem equivalent (c : Caps) (b : Nat) :
    Can c b ↔ Realizable {c with memory := decide (0 < b)} := by
  cases b with
  | zero => exact zero_iff c
  | succ n =>
    rw [decide_eq_true (Nat.succ_pos n)]
    exact positive_iff c _ (Nat.succ_pos n)

theorem exact_bits (c : Caps) (b : Nat) :
    Can c b ↔ c.keyed = true ∨
      ((c.readNow = true ∨ (0 < b ∧ c.stable = true)) ∧
       (c.fence = true ∨ c.quiet = true)) := by
  refine (equivalent c b).trans ((characterization _).trans ?_)
  exact or_congr Iff.rfl (and_congr
    (or_congr Iff.rfl (and_congr ⟨of_decide_eq_true, decide_eq_true⟩ Iff.rfl)) Iff.rfl)

/-- none은 이 모델에서 임의의 유한 비트 수로도 불가능함을 뜻한다. -/
def minimum (c : Caps) : Option Nat :=
  if feasible {c with memory := false} then some 0
  else if feasible {c with memory := true} then some 1 else none

theorem minimum_spec (c : Caps) (b : Nat) :
    Can c b ↔ (match minimum c with | some k => k ≤ b | none => False) := by
  refine (equivalent c b).trans ?_
  unfold minimum
  by_cases free : feasible {c with memory := false} = true
  · rw [if_pos free]
    exact ⟨fun _ => Nat.zero_le b, fun _ => monotone (x := {c with memory := false})
      ⟨id, fun h => Bool.noConfusion h, id, id, id, id⟩ ((feasible_exact _).mp free)⟩
  rw [if_neg free]
  by_cases one : feasible {c with memory := true} = true
  · rw [if_pos one]
    cases b with
    | zero => exact ⟨fun ok => (free ((feasible_exact _).mpr ok)).elim,
                     fun h => (Nat.not_succ_le_zero 0 h).elim⟩
    | succ n =>
      rw [decide_eq_true (Nat.succ_pos n)]
      exact ⟨fun _ => Nat.succ_pos n, fun _ => (feasible_exact _).mp one⟩
  rw [if_neg one]
  exact ⟨fun ok => one ((feasible_exact _).mpr
    (monotone (x := {c with memory := decide (0 < b)}) ⟨id, fun _ => rfl, id, id, id, id⟩ ok)), False.elim⟩

-- 기존 64개 조합에서 기억 플래그를 false로 고정하여 다섯 축만 센다.
def environments := space.filter fun c => !c.memory

-- 각 환경은 정확히 한 번 센다.
theorem covers (c : Caps) : {c with memory := false} ∈ environments := by
  have keep (xs : List Caps) (h : {c with memory := false} ∈ xs) :
      {c with memory := false} ∈ xs.filter (fun x => !x.memory) := by
    induction h with
    | head => rw [List.filter_cons_of_pos (by rfl)]; exact .head _
    | tail a _ ih =>
      by_cases ok : (!a.memory) = true
      · rw [List.filter_cons_of_pos (p := fun x : Caps => !x.memory) ok]; exact .tail _ ih
      · rw [List.filter_cons_of_neg (p := fun x : Caps => !x.memory) ok]; exact ih
  exact keep space (exhaustive _)

set_option maxHeartbeats 2000000 in
theorem distinct : environments.Nodup := by decide

theorem tally :
    environments.length = 32 ∧
    (environments.filter fun c => minimum c == some 0).length = 22 ∧
    (environments.filter fun c => minimum c == some 1).length = 3 ∧
    (environments.filter fun c => minimum c == none).length = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

end BaseMemory
