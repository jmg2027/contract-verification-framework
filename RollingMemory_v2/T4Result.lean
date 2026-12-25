import T4Candidate
import T4Bounds

/-! 생성기와 분리된 검사 단계. 커널의 정의상 동등성으로 유한 표 전체를 검증한다. -/
set_option autoImplicit false
namespace T4.Filter

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem passed : verify graph certificate = true := by rfl

theorem checked : Checked graph certificate := sound covers passed

theorem exact_effect (past : List Event) (x : Event) :
    let s := run graph graph.start past
    let a := policy.output (policy.update s.2 (x.1,x.2.1))
    total x.1 a.1 = 1 ∧ 4 ≤ price4 s.1 x a ∧ price4 s.1 x a ≤ 32 :=
  of_decide_eq_true ((safety checked past).2 x)

-- 0을 세 번 넣어 카운터를 초기화하고 1을 원하는 만큼 공급한다.
private def word (d : Bool) (q : Q) : List Event :=
  let z : Event := (false,false,false)
  let p : Event := (false,true,false)
  let last : Event := (d,true,false)
  [z,z] ++ (match q with
    | .q0 => [(d,false,false)]
    | .q1 => [z,last]
    | .q2 => [z,p,last]
    | .q3 => [z,p,p,last]
    | .q4 => [z,p,p,p,last]
    | .q5 => [z,p,p,p,p,last]
    | .q6 => [z,p,p,p,p,p,last]
    | .q7 => [z,p,p,p,p,p,p,last])

/-- 16개 코드 각각에 실제 도달하며 닫힌계는 명시한 환경과 제어기에서 생성된다. -/
theorem rates : LongRun graph certificate ∧
    graph = close (env 1860294661440) policy ∧
    (∀ m : Memory, ∃ xs : List Event, (run graph graph.start xs).2 = m) ∧
    graph.den = 80 ∧ graph.scale = 7441178645760 ∧
    certificate.low = 15250459306052 ∧ certificate.high = 15250459306052 ∧
    certificate.worstLo = 39066187890240 ∧ certificate.worstHi = 39066187890240 :=
  by
    refine ⟨long_run checked,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rintro ⟨d,q⟩
    refine ⟨word d q,?_⟩
    cases q <;> rfl

end T4.Filter
