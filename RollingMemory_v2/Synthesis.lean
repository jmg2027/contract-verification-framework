import RecoveryTradeoffs

/-!
# 닫힌 조건식을 입력으로 사용하지 않는 계산

실제 세계, 입력, 행동을 열거한다. 각 입력을 만드는 모든 세계에서 동시에 통하는
행동이 존재해야 한다. 식의 도출에 쓴 세 종류의 반례를 검색기에 알려주지 않는다.
이 모델에서 과거 신호는 한 비트이므로 identity 인코딩이 정보를 모두 보존한다.
-/

set_option autoImplicit false
namespace Tradeoffs.Search

def worlds : List World := [.lost, .early, .gap, .late]
def inputs : List (Bool × Bool) := [(false,false), (false,true), (true,false), (true,true)]
def actions : List Action := [.keep, .retry, .fencedRetry, .ensureKey]

instance (c : Caps) (w : World) : Decidable (possible c w) := by
  cases w <;> unfold possible <;> infer_instance

instance (c : Caps) (a : Action) : Decidable (allowed c a) := by
  cases a <;> unfold allowed <;> infer_instance

instance (w : World) (a : Action) : Decidable (good w a) := by
  unfold good PartialObservation.LateEffect.Correct
  infer_instance

/-- 같은 입력을 만드는 모든 실제 일정에 대해 같은 행동을 검사한다. -/
def common (c : Caps) (i : Bool × Bool) (a : Action) : Bool :=
  worlds.all fun w =>
    if possible c w ∧ (task c id).signal w = i then decide (allowed c a ∧ good w a)
    else true

def can (c : Caps) : Bool :=
  inputs.all fun i => actions.any (common c i)

def computed := Frontier.minima strict can space

/- 닫힌 식과 원래 전이로부터 계산한 결과를 커널이 모든 64가지 입력에서 대조한다. -/
set_option maxHeartbeats 4000000 in
theorem same (c : Caps) : can c = feasible c := by
  obtain ⟨o,m,s,f,q,k⟩ := c
  cases o <;> cases m <;> cases s <;> cases f <;> cases q <;> cases k <;> rfl

theorem exact_search (c : Caps) : can c = true ↔ Realizable c := by
  rw [same]
  exact feasible_exact c

theorem correct_minima (x : Caps) : x ∈ computed ↔ Minimal x :=
  minima_spec can exact_search x

set_option maxHeartbeats 8000000 in
theorem computed_exact :
    computed = [keyOnly, savedQuiet, savedFence, readQuiet, readFence] := by rfl

end Tradeoffs.Search
