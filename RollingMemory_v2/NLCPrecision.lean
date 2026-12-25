import NLCHandoff
set_option autoImplicit false

/-!
기존 인터페이스와 16개 조합의 판정은 유지한다.
신뢰할 수 있는 종국 통지, 수락의 시간 조건, 포기 시점의 대안은 각각 별도 계약이다.
-/
namespace NLC
variable {u : Stream}

/-- 원 요청의 결과가 언젠가 통지된다. 모든 성공 통지는 앞선 실행을 요구하고,
모든 확정 미실행 통지는 과거와 미래의 원 요청 실행을 모두 배제한다. -/
def Definitive (c : Cause u) :=
  (∀ j, (u j).obs = .ackExec → ∃ i, i < j ∧ c.original i) ∧
  (∀ j, (u j).obs = .ackCleanFail → ∀ i, ¬ c.original i) ∧
  ∃ j, (u j).obs = .ackExec ∨ (u j).obs = .ackCleanFail

private theorem first_permit (start : (u 0).obs = .arrived)
    (no : ∀ j, (u j).obs ≠ .ackExec) {j : Nat} (hit : (u j).obs = .ackCleanFail) :
    ∃ k, Permit u k := by
  have inv (n : Nat) : (∃ k, Permit u k) ∨
      ((flags u (n+1)).exec = false ∧ (flags u (n+1)).fail = false) := by
    induction n with
    | zero =>
      rw [flags_step,start]
      exact Or.inr ⟨rfl,rfl⟩
    | succ n ih =>
      rcases ih with ok | ⟨e,f⟩
      · exact Or.inl ok
      rw [flags_step]
      unfold advance
      dsimp only
      rw [e,f]
      cases ob : (u (n+1)).obs <;>
        first | exact Or.inr ⟨rfl,rfl⟩ | exact (no _ ob).elim | exact Or.inl ⟨n,e,f,ob⟩
  cases j with
  | zero => cases start.symm.trans hit
  | succ j =>
    rcases inv j with ok | ⟨e,f⟩
    · exact ok
    · exact ⟨j,e,f,hit⟩

theorem definitive_notices {c : Cause u} (start : (u 0).obs = .arrived)
    (h : Definitive c) : BothNotices c := by
  obtain ⟨exec,fail,j,ack | nack⟩ := h
  · obtain ⟨i,_,old⟩ := exec j ack
    exact Or.inl ⟨i,j,old,ack⟩
  · apply Or.inr
    apply first_permit start _ nack
    intro n yes
    obtain ⟨i,_,old⟩ := exec n yes
    exact fail j nack i old

theorem two_sided_policy {c : Cause u} (flow : Follows (policy false) u)
    (h : Definitive c) (commit : Delivered c) : Safe u ∧ Live u ∧ Guarded u := by
  have t : Truth c := fun _ p i _ => h.2.1 _ p.2.2 i
  have f : Fenced c := fun _ p i _ => h.2.1 _ p.2.2 i
  have s := tier1 flow t f
  have n := both_suffice c (definitive_notices flow.1 h)
  exact ⟨s,tier1_progress flow s n commit,quarantine flow⟩

/-- 두 결과의 증인이다. 미실행 통지와 같은 스텝에 재발행하고 그 효과가 즉시 발생한다. -/
theorem definitive_examples :
    Definitive (explanation (policy false) (lateAck 0) (some 0) true) ∧
    Definitive (explanation (policy false) confirmed none true) ∧
    let v := world (policy false) confirmed none true
    retry v 0 ∧ (explanation (policy false) confirmed none true).copy 0 1 ∧
    count v 1 = 0 ∧ emitted v 1 ∧ count v 2 = 1 := by
  refine ⟨⟨?_,?_,2,Or.inl rfl⟩,⟨?_,?_,1,Or.inr rfl⟩,rfl,
    ⟨rfl,rfl,rfl,fun h => nomatch h⟩,rfl,rfl,rfl⟩
  · intro j ack
    cases j with
    | zero => cases ack
    | succ k => exact ⟨0,Nat.succ_pos k,rfl⟩
  · intro j fail
    cases j with
    | zero => cases fail
    | succ k =>
      change lateAck 0 k = .ackCleanFail at fail
      unfold lateAck at fail
      split at fail <;> cases fail
  · intro j ack
    cases j <;> cases ack
  · exact fun _ _ _ h => nomatch h

/-- 어느 시점부터 빠짐없이 재발행하면 실행 중 적어도 한 번은 수락되어야 한다. -/
def TailFair (e : Shared u) :=
  (∃ K, ∀ k, K ≤ k → retry u k) → ∃ n, e.accepted n = true

theorem tail_suffices {e : Shared u} (h : TailFair e) : Fair e :=
  fun all => h ⟨0,fun k _ => all k⟩

def paused : Policy := fun os => if 3 ≤ os.length then .issueSpawn else .waitPending

private theorem view_length (n : Nat) : (view quiet n).length = n+1 := by
  have snoc (xs : List Obs) (o : Obs) : (xs ++ [o]).length = xs.length+1 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  induction n with
  | zero => rfl
  | succ n ih => rw [view,snoc,ih]

theorem fair_separation :
    Fair (lost paused) ∧ ¬ TailFair (lost paused) ∧ ¬ Live (world paused quiet none false) := by
  refine ⟨?_,?_,no_delivery _ _⟩
  · intro all
    have impossible : CtrlAction.waitPending = .issueSpawn := all 0
    cases impossible
  · intro strong
    have retrying : ∀ k, 1 ≤ k → retry (world paused quiet none false) k := by
      intro k hk
      change paused (view quiet (k+1)) = .issueSpawn
      unfold paused
      rw [view_length,if_pos (Nat.succ_le_succ (Nat.succ_le_succ hk))]
    obtain ⟨n,yes⟩ := strong ⟨1,retrying⟩
    cases yes

/-- 두 수락의 발생과 귀속을 함께 확인한다. 세 번째 스텝 이후에도 안전하다. -/
theorem test4_both (reverse : Bool) :
    (bothOrders reverse).accepted 1 = true ∧ (bothOrders reverse).accepted 2 = true ∧
    (bothOrders reverse).source 1 = reverse.toNat ∧
    (bothOrders reverse).source 2 = (!reverse).toNat ∧
    Safe pairRun ∧ Live pairRun ∧ count pairRun 3 = 1 :=
  ⟨rfl,rfl,rfl,rfl,shared_safe (bothOrders reverse),⟨2,rfl⟩,rfl⟩

theorem same_step_accept :
    (pairRun 1).act = .issueSpawn ∧ (bothOrders true).source 1 = 1 ∧
    (bothOrders true).accepted 1 = true ∧ count pairRun 1 = 0 ∧
    emitted pairRun 1 ∧ count pairRun 2 = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 선택 계약이다. 현재 스텝 직전의 누적 횟수가 0이면 먼저 포기 여부를 검사한다. -/
def droppedAtZero : FiniteTrace → Bool
  | [] => false
  | s :: rest =>
    (s.act == CtrlAction.dropObligation) || (if s.worldSpawnedNow then false else droppedAtZero rest)

def StrictNoDeadEndBool (valid : Bool) (t : FiniteTrace) : Bool := !valid || !(droppedAtZero t)

def StrictNoDeadEndProp (valid : Bool) (t : FiniteTrace) : Prop :=
  valid = true → ∀ (pre rest : FiniteTrace) (s : Step),
    t = pre ++ s :: rest → spawnCount pre = 0 → s.act ≠ .dropObligation

private theorem strict_violation (t future : FiniteTrace) (s : Step)
    (pre : spawnCount t = 0) (drop : s.act = .dropObligation) :
    droppedAtZero (t ++ s :: future) = true := by
  induction t with
  | nil =>
    change droppedAtZero (s :: future) = true
    rw [droppedAtZero,drop]
    rfl
  | cons a t ih =>
    rw [spawnCount] at pre
    change droppedAtZero (a :: (t ++ s :: future)) = true
    cases hit : a.worldSpawnedNow with
    | true =>
      rw [hit,if_pos rfl,Nat.one_add] at pre
      cases pre
    | false =>
      rw [hit] at pre
      rw [droppedAtZero,hit,ih ((Nat.zero_add _).symm.trans pre)]
      cases a.act <;> rfl

private theorem strict_clear (t : FiniteTrace) (ok : StrictNoDeadEndProp true t) :
    droppedAtZero t = false := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have no := ok rfl [] t a rfl rfl
    have clean : (a.act == CtrlAction.dropObligation) = false := by
      cases e : a.act <;> first | rfl | exact (no e).elim
    rw [droppedAtZero,clean]
    cases hit : a.worldSpawnedNow with
    | true => rfl
    | false =>
      apply ih
      intro h pre rest s eq zero
      apply ok h (a :: pre) rest s (congrArg (List.cons a) eq)
      rw [spawnCount,hit,zero]
      rfl

theorem strict_equiv (v : Bool) (t : FiniteTrace) :
    StrictNoDeadEndProp v t ↔ StrictNoDeadEndBool v t = true := by
  cases v with
  | false => exact ⟨fun _ => rfl,fun _ h => nomatch h⟩
  | true =>
    unfold StrictNoDeadEndBool
    constructor
    · intro ok
      rw [strict_clear t ok]
      rfl
    · intro ok _ pre rest s eq zero drop
      rw [eq,strict_violation pre rest s zero drop] at ok
      cases ok

theorem strict_refines {v : Bool} {t : FiniteTrace} (ok : StrictNoDeadEndProp v t) :
    NoDeadEndProp v t := by
  intro valid
  subst v
  have clear := strict_clear t ok
  clear ok
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [droppedAtZero] at clear
    rw [hasDropBeforeExec]
    cases hit : a.worldSpawnedNow with
    | true => rfl
    | false =>
      rw [hit] at clear
      cases drop : (a.act == CtrlAction.dropObligation) with
      | true =>
        rw [drop] at clear
        cases clear
      | false =>
        rw [drop] at clear
        exact ih clear

theorem strict_dead_end (t future : FiniteTrace) (s : Step)
    (pre : spawnCount t = 0) (drop : s.act = .dropObligation) :
    StrictNoDeadEndBool true (t ++ s :: future) = false := by
  unfold StrictNoDeadEndBool
  rw [strict_violation t future s pre drop]
  rfl

theorem simultaneous_separation :
    let t : FiniteTrace := [⟨.arrived,.issueSpawn,false,false,1⟩,
                           ⟨.resume,.dropObligation,true,false,0⟩]
    NoDeadEndBool true t = true ∧ StrictNoDeadEndBool true t = false := ⟨rfl,rfl⟩

end NLC

