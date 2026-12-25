import NLCRealizability
set_option autoImplicit false

/-!
EA5는 환경 분기다. 하나의 요청 키에서 원 요청과 재명령의 실제 외부 효과가 같은 중복 제거
연산을 통과해야 한다. 명령을 보낸 시점과 외부가 그 명령을 수락한 시점을 분리한다.
-/
namespace NLC

structure Shared (u : Stream) where
  accepted : Nat → Bool
  source : Nat → Nat
  authorized : ∀ n, accepted n = true → source n ≤ n ∧ (u (source n)).act = .issueSpawn
  unique : ∀ i j, accepted i = true → accepted j = true → source i = source j → i = j
  once : ∀ i, emitted u i ↔ accepted i = true ∧ count u i = 0

variable {u : Stream}

def Fair (e : Shared u) := (∀ k, retry u k) → ∃ n, e.accepted n = true

/-- 이미 2회 이상 생성된 상태를 1로 고치는 규칙은 쓰지 않는다. -/
def increment (c : Nat) (token : Bool) :=
  if token then (if c = 0 then 1 else c) else c

theorem no_rollback (c : Nat) (token : Bool) : c ≤ increment c token := by
  cases token <;> cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem shared_step (e : Shared u) (n : Nat) :
    count u (n+1) = increment (count u n) (e.accepted n) := by
  rw [count_step]
  unfold increment
  by_cases hit : e.accepted n = true
  · rw [if_pos hit]
    by_cases zero : count u n = 0
    · have yes : (u n).worldSpawnedNow = true := (e.once n).mpr ⟨hit,zero⟩
      rw [if_pos zero,if_pos yes,zero]
    · have no : (u n).worldSpawnedNow ≠ true := fun x => zero ((e.once n).mp x).2
      rw [if_neg zero,if_neg no,Nat.add_zero]
  · have no : (u n).worldSpawnedNow ≠ true := fun x => hit ((e.once n).mp x).1
    rw [if_neg hit,if_neg no,Nat.add_zero]

theorem shared_safe (e : Shared u) : Safe u := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [shared_step e]
    unfold increment
    split
    · split
      · exact Nat.le_refl _
      · exact ih
    · exact ih

/-- 0에서 시작하는 도달 상태에 한정해 수락 시 min 식을 도출한다. -/
theorem accepted_step (e : Shared u) (n : Nat) :
    count u (n+1) = if e.accepted n then min 1 (count u n + 1) else count u n := by
  rw [shared_step e]
  have cap := shared_safe e n
  generalize count u n = c at cap ⊢
  cases e.accepted n
  · rfl
  · cases c with
    | zero => rfl
    | succ c =>
      cases c with
      | zero => rfl
      | succ c => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ cap)).elim

theorem shared_live_iff (e : Shared u) : Live u ↔ ∃ n, e.accepted n = true := by
  constructor
  · intro l
    obtain ⟨i,yes⟩ := live_effect l
    exact ⟨i,((e.once _).mp yes).1⟩
  · rintro ⟨i,yes⟩
    refine ⟨i+1,?_⟩
    rw [accepted_step e,if_pos yes,Nat.min_def,if_pos (Nat.succ_le_succ (Nat.zero_le (count u i)))]

theorem persist (flow : Follows (policy true) u) (consistent : Consistent u) :
    ∀ k, retry u k := by
  intro k
  have h := consistent (k+2)
  unfold ObsConsistentProp at h
  rw [← (reflected u (k+2)).1,← (reflected u (k+2)).2] at h
  unfold retry
  rw [flow.2.2]
  change choose true (flags u (k+2)) = .issueSpawn
  generalize flags u (k+2) = q at h ⊢
  obtain ⟨a,b,_⟩ := q
  cases a <;> cases b <;> first | rfl | exact (h ⟨rfl,rfl⟩).elim

theorem atomic_policy (flow : Follows (policy true) u) (e : Shared u) :
    Safe u ∧ Guarded u ∧ (Consistent u → Fair e → Live u) :=
  ⟨shared_safe e,quarantine flow,fun c fair => (shared_live_iff e).mpr (fair (persist flow c))⟩

/-- 전부 유실될 수 있는 경우의 허용 실행. EA5만으로는 진행을 보장할 수 없다. -/
def lost (p : Policy) : Shared (world p quiet none false) where
  accepted _ := false
  source := id
  authorized _ h := nomatch h
  unique _ _ h := nomatch h
  once i := by
    constructor
    · intro h
      rcases (emitted_world _ _ _ _ _).mp h with orig | ⟨c,_⟩
      · cases orig
      · cases i with
        | zero => cases c
        | succ _ => cases c.1
    · exact fun h => nomatch h.1

theorem atomic_alone_impossible (p : Policy) :
    ∃ (v : Stream) (_ : Shared v), Follows p v ∧ Consistent v ∧ Safe v ∧ ¬ Live v :=
  ⟨_,lost p,executed_by _ _ _ _,consistent_if_no_exec (fun _ h => nomatch h),
    shared_safe (lost p),no_delivery _ _⟩

-- 최초 명령은 0번, 재명령은 1번이다. 수락은 1번과 2번에서 순서만 바뀐다.
def pairRun : Stream := fun i =>
  { world (policy true) quiet (some 1) false i with
    inFlightAfter := if i < 2 then 1 else 0 }

private theorem pair_flow : Follows (policy true) pairRun := by
  have same (n : Nat) : history pairRun n =
      history (world (policy true) quiet (some 1) false) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ,history_succ,ih]; rfl
  refine ⟨rfl,rfl,fun k => ?_⟩
  rw [same]
  exact (executed_by (policy true) quiet (some 1) false).2.2 k

private theorem pair_consistent : Consistent pairRun := by
  intro n h
  have no (i) : (flags pairRun i).exec = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [flags_step]
      change ((flags pairRun i).exec || _) = false
      rw [ih]
      cases i <;> rfl
  have eq := (no n).symm.trans ((reflected pairRun n).1.trans h.1)
  cases eq

private theorem pair_hit (i : Nat) : emitted pairRun i ↔ 1 = i := by
  change emitted (world (policy true) quiet (some 1) false) i ↔ _
  apply Iff.trans (emitted_world _ _ _ _ i)
  constructor
  · rintro (orig | ⟨c,_⟩)
    · exact Option.some.inj orig
    · cases i with
      | zero => cases c
      | succ _ => cases c.1
  · exact fun h => Or.inl (congrArg some h)

def bothOrders (reverse : Bool) : Shared pairRun where
  accepted i := decide (i = 1 ∨ i = 2)
  source i := if i = 1 then reverse.toNat else (!reverse).toNat
  authorized i h := by
    rcases of_decide_eq_true h with rfl | rfl
    all_goals cases reverse <;> decide
  unique i j a b eq := by
    rcases of_decide_eq_true a with rfl | rfl <;> rcases of_decide_eq_true b with rfl | rfl
    all_goals first | rfl | (cases reverse <;> cases eq)
  once i := by
    apply Iff.trans (pair_hit i)
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩
      rcases of_decide_eq_true a with rfl | rfl
      · rfl
      · cases b

theorem test4_orders (reverse : Bool) :
    (bothOrders reverse).source 1 = reverse.toNat ∧
    (bothOrders reverse).source 2 = (!reverse).toNat ∧
    Follows (policy true) pairRun ∧ Consistent pairRun ∧ Fair (bothOrders reverse) ∧
    Guarded pairRun ∧ Safe pairRun ∧ Live pairRun ∧ count pairRun 3 = 1 := by
  let e := bothOrders reverse
  have fair : Fair e := fun _ => ⟨1,rfl⟩
  obtain ⟨s,g,l⟩ := atomic_policy pair_flow e
  exact ⟨rfl,rfl,pair_flow,pair_consistent,fair,g,s,l pair_consistent fair,rfl⟩

end NLC
