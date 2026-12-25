import NLCStream
set_option autoImplicit false

/-!
같은 요청·세대의 단일 원 요청에 대한 최종 통지만 관측한다.
복구 정책은 숨은 효과 횟수, 지연 시간, 전송 중 요청 수를 읽지 않는다.
-/
namespace NLC

structure Flags where
  exec : Bool
  fail : Bool
  pulse : Bool

def empty : Flags := ⟨false,false,false⟩

def advance (q : Flags) (o : Obs) : Flags :=
  ⟨q.exec || (o == .ackExec), q.fail || (o == .ackCleanFail),
    !q.fail && (o == .ackCleanFail)⟩

def scan (q : Flags) : List Obs → Flags
  | [] => q
  | o :: t => scan (advance q o) t

def choose (atomic : Bool) (q : Flags) : CtrlAction :=
  if q.exec && q.fail then .haltContradiction
  else if atomic || (!q.exec && q.pulse) then .issueSpawn else .waitPending

def policy (atomic : Bool) : Policy := fun h => choose atomic (scan empty h)

def flags (u : Stream) (n : Nat) := scan empty (history u n)

def Permit (u : Stream) (k : Nat) :=
  (flags u (k+1)).exec = false ∧ (flags u (k+1)).fail = false ∧
    (u (k+1)).obs = .ackCleanFail

private theorem scan_snoc (q : Flags) (os : List Obs) (o : Obs) :
    scan q (os ++ [o]) = advance (scan q os) o := by
  induction os generalizing q with
  | nil => rfl
  | cons s os ih => exact ih (advance q s)

theorem flags_step (u : Stream) (n : Nat) :
    flags u (n+1) = advance (flags u n) (u n).obs := by
  unfold flags
  rw [history_succ,scan_snoc]

private theorem has_snoc (o : Obs) (t : FiniteTrace) (s : Step) :
    hasObs o (t ++ [s]) = (hasObs o t || (s.obs == o)) := by
  induction t with
  | nil => change ((s.obs == o) || false) = (false || (s.obs == o))
           cases (s.obs == o) <;> rfl
  | cons a t ih =>
    change ((a.obs == o) || hasObs o (t ++ [s])) =
      (((a.obs == o) || hasObs o t) || (s.obs == o))
    rw [ih]
    cases (a.obs == o) <;> cases hasObs o t <;> rfl

theorem reflected (u : Stream) (n : Nat) :
    (flags u n).exec = hasObs .ackExec (past u n) ∧
    (flags u n).fail = hasObs .ackCleanFail (past u n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [flags_step,past,has_snoc,has_snoc]
    unfold advance
    dsimp only
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem latched {u : Stream} {n m : Nat} (h : n ≤ m)
    (fail : (flags u n).fail = true) : (flags u m).fail = true := by
  induction h with
  | refl => exact fail
  | @step k _ ih =>
    rw [flags_step]
    change ((flags u k).fail || _) = true
    rw [ih]
    rfl

theorem permit_unique {u : Stream} {i j : Nat} (a : Permit u i) (b : Permit u j) :
    i = j := by
  have noLt {r s} (f : Permit u r) (g : Permit u s) (lt : r < s) : False := by
    have trueNow : (flags u (r+2)).fail = true := by
      rw [flags_step,f.2.2]
      change ((flags u (r+1)).fail || true) = true
      cases (flags u (r+1)).fail <;> rfl
    have conflict := (latched (Nat.succ_le_succ lt) trueNow).symm.trans g.2.1
    cases conflict
  exact Nat.le_antisymm (Nat.le_of_not_gt (noLt b a)) (Nat.le_of_not_gt (noLt a b))

private theorem decoder (q : Flags) (o : Obs) :
    choose false (advance q o) = .issueSpawn ↔
      q.exec = false ∧ q.fail = false ∧ o = .ackCleanFail := by
  obtain ⟨e,f,r⟩ := q
  cases e <;> cases f <;> cases r <;> cases o <;> decide

theorem retry_iff {u : Stream} (flow : Follows (policy false) u) (i : Nat) :
    retry u i ↔ Permit u i := by
  unfold retry
  rw [flow.2.2]
  change choose false (flags u (i+2)) = _ ↔ _
  rw [flags_step]
  exact decoder _ _

-- 모순이 발생한 바로 그 스텝을 포함한다.
private def aligned (q : Flags) : FiniteTrace → Prop
  | [] => True
  | s :: t =>
    let q' := advance q s.obs
    s.act ≠ .dropObligation ∧ ((q'.exec && q'.fail) = true → s.act = .haltContradiction) ∧
      aligned q' t

private theorem append_aligned (q : Flags) (t : FiniteTrace) (s : Step) (m : Bool)
    (ok : aligned q t) (control : s.act = choose m (advance (scan q (obsProj t)) s.obs)) :
    aligned q (t ++ [s]) := by
  induction t generalizing q with
  | nil =>
    have law (v : Flags) : choose m v ≠ .dropObligation ∧
        ((v.exec && v.fail) = true → choose m v = .haltContradiction) := by
      unfold choose
      split
      · exact ⟨by decide,fun _ => rfl⟩
      · refine ⟨?_,fun h => (‹¬ _› h).elim⟩
        split <;> decide
    obtain ⟨a,b⟩ := law (advance (scan q (obsProj [])) s.obs)
    exact ⟨fun h => a (control.symm.trans h),fun h => control.trans (b h),trivial⟩
  | cons a t ih =>
    exact ⟨ok.1,ok.2.1,ih (advance q a.obs) ok.2.2 control⟩

private theorem aligned_run {u : Stream} {m : Bool} (flow : Follows (policy m) u) (n : Nat) :
    aligned empty (past u n) := by
  cases n with
  | zero => exact trivial
  | succ n =>
    induction n with
    | zero =>
      change (u 0).act ≠ .dropObligation ∧
        (((advance empty (u 0).obs).exec && (advance empty (u 0).obs).fail) = true →
          (u 0).act = .haltContradiction) ∧ True
      rw [flow.1,flow.2.1]
      decide
    | succ k ih =>
      have a := flow.2.2 k
      change (u (k+1)).act = choose m (flags u (k+2)) at a
      rw [flags_step] at a
      exact append_aligned empty _ _ m ih a

private theorem aligned_result {q : Flags} {t : FiniteTrace} (h : aligned q t) :
    hasDropBeforeExec t = false ∧ onConflict (· ≠ .issueSpawn) q.exec q.fail t ∧
    onConflict (· = .haltContradiction) q.exec q.fail t := by
  induction t generalizing q with
  | nil => exact ⟨rfl,trivial,trivial⟩
  | cons s t ih =>
    obtain ⟨noDrop,halt,tail⟩ := h
    obtain ⟨clear,ban,stopped⟩ := ih tail
    refine ⟨?_,⟨?_,ban⟩,⟨halt,stopped⟩⟩
    · rw [hasDropBeforeExec,clear]
      have neq : (s.act == .dropObligation) = false := by
        generalize s.act = a at noDrop ⊢
        cases a <;> first | rfl | exact (noDrop rfl).elim
      rw [neq]
      split <;> rfl
    · intro seen eq
      have bad : CtrlAction.haltContradiction = .issueSpawn := (halt seen).symm.trans eq
      cases bad

/-- 독립적인 외부 가정 없이 두 정책 모두 검사기의 두 계층 중 제어기 의무를 지킨다. -/
theorem quarantine {u : Stream} {m : Bool} (flow : Follows (policy m) u) : Guarded u := by
  intro n
  obtain ⟨a,b,c⟩ := aligned_result (aligned_run flow n)
  exact ⟨fun _ => a,b,c⟩

end NLC
