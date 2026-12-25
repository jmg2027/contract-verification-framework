import NLCProfiles
set_option autoImplicit false

/-!
최초 요청은 영구 유실되거나 정해진 한 시점에 효과를 낸다.
반례의 post n은 최초 요청 다음의 n번째 관측이다. 최초 관측은 별도로 arrived다.
후속 명령은 허용되면 같은 스텝에 실행된다. 원 요청과 동시일 때는 원 요청만 실행한다.
이 단순한 실행들만으로도 전칭 보장을 반증한다.
-/
namespace NLC
abbrev Post := Nat → Obs

def view (o : Post) : Nat → List Obs
  | 0 => [.arrived]
  | k+1 => view o k ++ [o k]

def actAt (p : Policy) (o : Post) : Nat → CtrlAction
  | 0 => .issueSpawn
  | k+1 => p (view o (k+1))

def allowCopy (p : Policy) (o : Post) (accept : Bool) : Nat → Prop
  | 0 => False
  | k+1 => accept = true ∧ actAt p o (k+1) = .issueSpawn

instance (p : Policy) (o : Post) (b : Bool) (i : Nat) : Decidable (allowCopy p o b i) := by
  cases i <;> unfold allowCopy <;> infer_instance

def world (p : Policy) (o : Post) (atTime : Option Nat) (accept : Bool) : Stream :=
  fun i =>
    ⟨match i with | 0 => .arrived | j+1 => o j,
      actAt p o i,
      decide (atTime = some i ∨ (allowCopy p o accept i ∧ atTime ≠ some i)),
      false,match atTime with | none => 0 | some t => if i < t then 1 else 0⟩

variable {p : Policy} {o : Post} {t : Option Nat} {b : Bool}

theorem projected (p : Policy) (o : Post) (t : Option Nat) (b : Bool) (n : Nat) :
    history (world p o t b) (n+1) = view o n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ,ih]; rfl

theorem executed_by (p : Policy) (o : Post) (t : Option Nat) (b : Bool) :
    Follows p (world p o t b) := by
  refine ⟨rfl,rfl,?_⟩
  intro k
  rw [projected]
  rfl

theorem emitted_world (p : Policy) (o : Post) (t : Option Nat) (b : Bool) (i : Nat) :
    emitted (world p o t b) i ↔ t = some i ∨ (allowCopy p o b i ∧ t ≠ some i) := by
  change decide (t = some i ∨ (allowCopy p o b i ∧ t ≠ some i)) = true ↔ _
  exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

def explanation (p : Policy) (o : Post) (t : Option Nat) (b : Bool) :
    Cause (world p o t b) where
  original i := t = some i
  copy k i := k+1 = i ∧ b = true ∧ actAt p o (k+1) = .issueSpawn ∧ t ≠ some i
  once _ _ a c := Option.some.inj (a.symm.trans c)
  uniqueCopy _ _ _ a c := a.1.symm.trans c.1
  disjoint _ _ a := a.2.2.2
  serial _ _ _ a c := Nat.succ.inj (a.1.trans c.1.symm)
  authorized _ _ a := ⟨a.2.2.1,Nat.le_of_eq a.1⟩
  accounted i := by
    apply Iff.trans (emitted_world p o t b i)
    constructor
    · rintro (hit | ⟨allowed,ne⟩)
      · exact Or.inl hit
      · cases i with
        | zero => cases allowed
        | succ k => exact Or.inr ⟨k,rfl,allowed.1,allowed.2,ne⟩
    · rintro (hit | ⟨k,rfl,h,e,ne⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨⟨h,e⟩,ne⟩

theorem available_retry (p : Policy) (o : Post) :
    Delivered (explanation p o none true) :=
  Or.inr (fun k a => ⟨k+1,rfl,rfl,a,fun h => nomatch h⟩)

theorem clean_pulse (h : o 0 = .ackCleanFail) :
    Permit (world p o t b) 0 := ⟨rfl,rfl,h⟩

theorem consistent_if_no_exec (h : ∀ k, o k ≠ .ackExec) :
    Consistent (world p o t b) := by
  have noneExec (n) : (flags (world p o t b) n).exec = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [flags_step]
      unfold advance
      dsimp only
      rw [ih]
      have ne : (world p o t b n).obs ≠ .ackExec := by
        cases n with
        | zero => exact fun e => nomatch e
        | succ k => exact h k
      generalize (world p o t b n).obs = obs at ne ⊢
      cases obs <;> first | rfl | exact (ne rfl).elim
  intro n c
  have clash := ((reflected (world p o t b) n).1.symm.trans (noneExec n)).symm.trans c.1
  cases clash

theorem consistent_if_no_fail (h : ∀ k, o k ≠ .ackCleanFail) :
    Consistent (world p o t b) := by
  have noneFail (n) : (flags (world p o t b) n).fail = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [flags_step]
      unfold advance
      dsimp only
      rw [ih]
      have ne : (world p o t b n).obs ≠ .ackCleanFail := by
        cases n with
        | zero => exact fun e => nomatch e
        | succ k => exact h k
      generalize (world p o t b n).obs = obs at ne ⊢
      cases obs <;> first | rfl | exact (ne rfl).elim
  intro n c
  have clash := ((reflected (world p o t b) n).2.symm.trans (noneFail n)).symm.trans c.2
  cases clash

def quiet : Post := fun _ => .silent
def confirmed : Post := fun _ => .ackCleanFail
def resumeOnly : Post
  | 0 => .resume
  | _+1 => .silent

def lateAck (k : Nat) : Post := fun n => if n = k+1 then .ackExec else .silent

theorem notice_arrives (k : Nat) :
    lateAck k (k+1) = .ackExec ∧ ∀ i, i ≤ k → lateAck k i = .silent := by
  unfold lateAck
  exact ⟨if_pos rfl,fun i h => if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))⟩

theorem alias_prefix {u v : Post} {k : Nat} (same : ∀ i, i < k → u i = v i) :
    view u k = view v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [view,view,ih (fun i lt => same i (Nat.lt_succ_of_lt lt)),same k (Nat.lt_succ_self k)]

theorem late_alias (p : Policy) (k : Nat) :
    history (world p quiet none true) (k+2) =
      history (world p (lateAck k) (some 0) true) (k+2) := by
  rw [projected,projected]
  exact alias_prefix (fun i h => ((notice_arrives k).2 i (Nat.le_of_lt_succ h)).symm)

theorem flight_alias (p : Policy) (k : Nat) :
    history (world p resumeOnly none true) (k+2) =
      history (world p resumeOnly (some (k+2)) true) (k+2) ∧
    (world p resumeOnly none true 0).inFlightAfter = 0 ∧
    (world p resumeOnly (some (k+2)) true 0).inFlightAfter = 1 := by
  refine ⟨?_,rfl,?_⟩
  · rw [projected,projected]
  · change (if 0 < k + 2 then 1 else 0) = 1
    rw [if_pos (Nat.succ_pos _)]

theorem retry_needed (l : Live (world p o none true)) :
    ∃ k, p (view o (k+1)) = .issueSpawn := by
  obtain ⟨i,e⟩ := live_effect l
  rcases (emitted_world p o none true i).mp e with h | ⟨allowed,_⟩
  · cases h
  · cases i with
    | zero => cases allowed
    | succ k => exact ⟨k,allowed.2⟩

theorem prior_collision {k : Nat} (r : p (view o (k+1)) = .issueSpawn) :
    ¬ Safe (world p o (some 0) true) :=
  duplicate (Nat.succ_pos k) ((emitted_world _ _ _ _ _).mpr (Or.inl rfl))
    ((emitted_world _ _ _ _ _).mpr (Or.inr ⟨⟨rfl,r⟩,fun eq => nomatch eq⟩))

theorem late_collision {k : Nat} (r : p (view o (k+1)) = .issueSpawn) :
    ¬ Safe (world p o (some (k+2)) true) :=
  duplicate (Nat.lt_succ_self (k+1))
    ((emitted_world _ _ _ _ _).mpr
      (Or.inr ⟨⟨rfl,r⟩,fun eq => Nat.ne_of_lt (Nat.lt_succ_self (k+1)) (Option.some.inj eq.symm)⟩))
    ((emitted_world _ _ _ _ _).mpr (Or.inl rfl))

/-- 시험 1. 유실 세계에서 실제로 재명령한 스텝까지 성공 통지를 지연한 뒤 통지를 보낸다. -/
theorem test1_impossible :
    ¬ ∃ p : Policy, Live (world p quiet none true) ∧
      ∀ k, Safe (world p (lateAck k) (some 0) true) := by
  rintro ⟨p,l,safe⟩
  obtain ⟨k,r⟩ := retry_needed l
  have eq := late_alias p k
  rw [projected,projected] at eq
  rw [eq] at r
  exact prior_collision r (safe k)

/-- 시험 3. 두 초기 횟수 모두 0이지만 재명령 효과 직후 원 요청이 도착하면 중복이다. -/
theorem test3_impossible :
    ¬ ∃ p : Policy, Live (world p resumeOnly none true) ∧
      ∀ k, Safe (world p resumeOnly (some (k+2)) true) := by
  rintro ⟨p,l,safe⟩
  obtain ⟨k,r⟩ := retry_needed l
  exact late_collision r (safe k)

end NLC
