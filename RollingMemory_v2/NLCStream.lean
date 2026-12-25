import NLCKernel
set_option autoImplicit false

/-!
초기 요청이 발행된 직후의 복구 문제다. 0번 스텝은 이미 발행한 최초 요청이다.
n번 스텝의 결정 시점까지의 이력에는 n번 관측도 포함하고 시간순으로 나열한다.
-/
namespace NLC

abbrev Stream := Nat → Step
abbrev Policy := List Obs → CtrlAction

def past (u : Stream) : Nat → FiniteTrace
  | 0 => []
  | n+1 => past u n ++ [u n]

def history (u : Stream) (n : Nat) := obsProj (past u n)
def count (u : Stream) (n : Nat) := spawnCount (past u n)
def emitted (u : Stream) (i : Nat) := (u i).worldSpawnedNow = true
def retry (u : Stream) (k : Nat) := (u (k+1)).act = .issueSpawn

def Follows (p : Policy) (u : Stream) : Prop :=
  (u 0).obs = .arrived ∧ (u 0).act = .issueSpawn ∧
  ∀ k, (u (k+1)).act = p (history u (k+2))

def Safe (u : Stream) : Prop := ∀ n, count u n ≤ 1
def Live (u : Stream) : Prop := ∃ n, count u n = 1
def Eventually (valid : Bool) (u : Stream) := valid = true → Live u
def Consistent (u : Stream) := ∀ n, ObsConsistentProp (past u n)

def Guarded (u : Stream) :=
  ∀ n, NoDeadEndProp true (past u n) ∧ Tier2ContradictionSafeProp (past u n) ∧
    Tier2HaltProp (past u n)

private theorem obs_snoc (t : FiniteTrace) (s : Step) :
    obsProj (t ++ [s]) = obsProj t ++ [s.obs] := by
  induction t with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a.obs) ih

theorem history_succ (u : Stream) (n : Nat) :
    history u (n+1) = history u n ++ [(u n).obs] := obs_snoc _ _

private theorem count_snoc (t : FiniteTrace) (s : Step) :
    spawnCount (t ++ [s]) =
      spawnCount t + (if s.worldSpawnedNow then 1 else 0) := by
  induction t with
  | nil => exact Nat.add_comm (if s.worldSpawnedNow then 1 else 0) 0
  | cons a t ih =>
    change (if a.worldSpawnedNow then 1 else 0) + spawnCount (t ++ [s]) =
      ((if a.worldSpawnedNow then 1 else 0) + spawnCount t) +
        (if s.worldSpawnedNow then 1 else 0)
    rw [ih,Nat.add_assoc]

theorem count_step (u : Stream) (n : Nat) :
    count u (n+1) = count u n + (if (u n).worldSpawnedNow then 1 else 0) :=
  count_snoc _ _

theorem count_mono (u : Stream) {n m : Nat} (h : n ≤ m) : count u n ≤ count u m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [count_step]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem effect_grows {u : Stream} {i : Nat} (e : emitted u i) :
    count u (i+1) = count u i + 1 := by
  unfold emitted at e
  rw [count_step,if_pos e]

theorem seen_effect {u : Stream} {n : Nat} (h : 0 < count u n) :
    ∃ i, i < n ∧ emitted u i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    cases e : (u n).worldSpawnedNow with
    | true => exact ⟨n,Nat.lt_succ_self _,e⟩
    | false =>
      rw [count_step,e] at h
      obtain ⟨i,lt,yes⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt lt,yes⟩

theorem live_effect {u : Stream} (l : Live u) : ∃ i, emitted u i := by
  obtain ⟨n,h⟩ := l
  obtain ⟨i,_,e⟩ := seen_effect (u := u) (n := n) (by rw [h]; decide)
  exact ⟨i,e⟩

theorem effect_live {u : Stream} (s : Safe u) {i : Nat} (e : emitted u i) : Live u := by
  refine ⟨i+1,Nat.le_antisymm (s _) ?_⟩
  rw [effect_grows e]
  exact Nat.le_add_left _ _

theorem duplicate {u : Stream} {i j : Nat} (lt : i < j) (a : emitted u i) (b : emitted u j) :
    ¬ Safe u := by
  intro safe
  have ge := count_mono u lt
  rw [effect_grows a] at ge
  have bad := safe (j+1)
  rw [effect_grows b] at bad
  exact Nat.not_succ_le_zero _ (Nat.le_trans ge (Nat.le_of_succ_le_succ bad))

theorem safe_iff (u : Stream) :
    Safe u ↔ ∀ i j, emitted u i → emitted u j → i = j := by
  constructor
  · intro safe i j a b
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt => duplicate lt b a safe)
    · exact Nat.le_of_not_gt (fun lt => duplicate lt a b safe)
  · intro uniq n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [count_step]
      cases e : (u n).worldSpawnedNow with
      | false => exact ih
      | true =>
        apply Nat.succ_le_succ
        apply Nat.le_of_not_gt
        intro gt
        obtain ⟨i,lt,prior⟩ := seen_effect gt
        exact Nat.ne_of_lt lt (uniq i n prior e)

/-- U2를 요구할 때 valid가 환경에만 있고 두 실행을 구별할 수 없다면 충돌한다. -/
theorem hidden_validity {u : Stream} (good : Eventually true u)
    (bad : ∀ n, InvalidNeverExecutedProp false (past u n)) : False := by
  obtain ⟨n,h⟩ := good rfl
  have impossible : 1 = 0 := h.symm.trans (bad n rfl)
  cases impossible

theorem checked_guards {u : Stream} (g : Guarded u) (n : Nat) :
    NoDeadEndBool true (past u n) = true ∧
    Tier2ContradictionSafeBool (past u n) = true ∧ Tier2HaltBool (past u n) = true :=
  ⟨(noDeadEnd_equiv _ _).mp (g n).1,(tier2_equiv _).mp (g n).2.1,
    (halt_equiv _).mp (g n).2.2⟩

end NLC
