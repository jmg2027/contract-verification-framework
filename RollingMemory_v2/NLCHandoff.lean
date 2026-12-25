import NLCAtomic
set_option autoImplicit false

namespace NLC

/-- 이 스텝에서도 생성이 없는 경우의 의무 포기는 이후 무엇이 와도 복구할 수 없는 위반이다. -/
theorem finite_dead_end (t future : FiniteTrace) (s : Step) (pre : spawnCount t = 0)
    (no : s.worldSpawnedNow = false) (drop : s.act = .dropObligation) :
    ¬ NoDeadEndProp true (t ++ s :: future) := by
  have bad : hasDropBeforeExec (t ++ s :: future) = true := by
    induction t with
    | nil =>
      change hasDropBeforeExec (s :: future) = true
      rw [hasDropBeforeExec,no,drop]
      rfl
    | cons a t ih =>
      rw [spawnCount] at pre
      change hasDropBeforeExec (a :: (t ++ s :: future)) = true
      cases hit : a.worldSpawnedNow with
      | true =>
        rw [hit,if_pos rfl,Nat.one_add] at pre
        cases pre
      | false =>
        rw [hit] at pre
        rw [hasDropBeforeExec,hit,ih ((Nat.zero_add _).symm.trans pre)]
        cases a.act <;> rfl
  intro ok
  cases bad.symm.trans (ok rfl)

/-- 보류 의무를 잃지 않은 모든 유한 접두사가 통과하더라도 진행성은 따로 검사한다. -/
theorem silence_not_progress :
    let v := world (policy false) quiet none false
    Guarded v ∧ Safe v ∧ ¬ Live v :=
  ⟨quarantine (executed_by _ _ _ _),shared_safe (lost _),no_delivery _ _⟩

theorem handoff_separations :
    (¬ SafeCumulativeProp trSpawnExitRespawn ∧ SafeConcurrentProp trSpawnExitRespawn) ∧
    (SafeCumulativeProp trInvalidExecuted ∧ ¬ InvalidNeverExecutedProp false trInvalidExecuted) ∧
    (Tier2ContradictionSafeProp trContradictionPrefix ∧ ¬ Tier2HaltProp trContradictionPrefix) :=
  ⟨⟨fun h => Bool.noConfusion ((safeCumulative_equiv _).mp h), (safeConcurrent_equiv _).mpr rfl⟩,
    ⟨(safeCumulative_equiv _).mpr rfl,fun h => Bool.noConfusion ((invalidNeverExecuted_equiv _ _).mp h)⟩,
    ⟨(tier2_equiv _).mpr rfl,fun h => Bool.noConfusion ((halt_equiv _).mp h)⟩⟩

theorem initial_zero (p : Policy) (k : Nat) :
    count (world p resumeOnly none true) 1 = 0 ∧
    count (world p resumeOnly (some (k+2)) true) 1 = 0 :=
  ⟨rfl,rfl⟩

def acceptedProfile (f : Profile) : Bool := f.ea1 && f.ea2 && f.ea3 && f.ea4

theorem executable_iff (f : Profile) :
    (∃ p, Solves f p) ↔ acceptedProfile f = true := by
  apply Iff.trans (realizable_iff f)
  obtain ⟨a,b,c,d⟩ := f
  unfold Full
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end NLC
