import NLCPolicy
set_option autoImplicit false

/-!
수신 시점에 원 요청이 아직 실행되지 않았다는 진술과 그 뒤에도 도착하지 않는다는 진술을 분리한다.
ackCleanFail을 '절대 뒤늦게도 도착하지 않는다'는 증거로 정의할 경우 EA3는 그 정의에 포함된다.
아래의 네 스위치는 같은 응답을 두 사실로 분해한 실험에만 적용된다.
-/
namespace NLC

/-- 원 요청과 후속 명령의 효과를 귀속시키는 외부 설명이다. 제어기는 이 값을 읽지 않는다.
각 물리적 명령의 개별 효과가 최대 1회인 모델이다. 재발행 간 중복 제거는 없다. -/
structure Cause (u : Stream) where
  original : Nat → Prop
  copy : Nat → Nat → Prop
  once : ∀ i j, original i → original j → i = j
  uniqueCopy : ∀ k i j, copy k i → copy k j → i = j
  disjoint : ∀ k i, copy k i → ¬ original i
  serial : ∀ k r i, copy k i → copy r i → k = r
  authorized : ∀ k i, copy k i → retry u k ∧ k+1 ≤ i
  accounted : ∀ i, emitted u i ↔ original i ∨ ∃ k, copy k i

variable {u : Stream}

/-- 허용 신호를 사용할 시점 이전에 원 요청이 실행된 적이 없다. -/
def Truth (c : Cause u) := ∀ k, Permit u k → ∀ i, i < k+1 → ¬ c.original i

/-- 미실행이면 언젠가 첫 확정 미실행 증거가 온다. 원 요청 성공 통지는 요구하지 않는다. -/
def Complete (c : Cause u) := (∃ i, c.original i) ∨ ∃ k, Permit u k

/-- 허용 신호가 있을 때만 그 시점 및 이후 원 요청의 효과를 금지한다. -/
def Fenced (c : Cause u) := ∀ k, Permit u k → ∀ i, k+1 ≤ i → ¬ c.original i

/-- 원 요청 효과가 없는 경우에 재명령을 내면 언젠가 그 효과가 발생한다. -/
def Delivered (c : Cause u) :=
  (∃ i, c.original i) ∨ ∀ k, retry u k → ∃ i, c.copy k i

def BothNotices (c : Cause u) :=
  (∃ i j, c.original i ∧ (u j).obs = .ackExec) ∨ ∃ k, Permit u k

theorem both_suffice (c : Cause u) (full : BothNotices c) : Complete c := by
  rcases full with ⟨i,_,orig,_⟩ | clean
  · exact Or.inl ⟨i,orig⟩
  · exact Or.inr clean

/-- 외부 통지의 유한 지연 상한과 재시도 성공성은 안전에 쓰이지 않는다. -/
theorem tier1 {c : Cause u} (flow : Follows (policy false) u) (truth : Truth c)
    (fence : Fenced c) : Safe u := by
  have excludes (i k t : Nat) (old : c.original i) (new : c.copy k t) : False := by
    have permit := (retry_iff flow k).mp (c.authorized k t new).1
    by_cases prior : i < k+1
    · exact truth k permit i prior old
    · exact fence k permit i (Nat.le_of_not_gt prior) old
  apply (safe_iff u).mpr
  intro i j a b
  rcases (c.accounted i).mp a with oi | ⟨k,ci⟩
  · rcases (c.accounted j).mp b with oj | ⟨l,cj⟩
    · exact c.once i j oi oj
    · exact (excludes i l j oi cj).elim
  · rcases (c.accounted j).mp b with oj | ⟨l,cj⟩
    · exact (excludes j k i oj ci).elim
    · have pk := (retry_iff flow k).mp (c.authorized k i ci).1
      have pl := (retry_iff flow l).mp (c.authorized l j cj).1
      have eq := permit_unique pk pl
      exact c.uniqueCopy l i j (eq ▸ ci) cj

theorem tier1_progress {c : Cause u} (flow : Follows (policy false) u) (safe : Safe u)
    (notice : Complete c) (commit : Delivered c) : Live u := by
  have origLive (done : ∃ i, c.original i) : Live u := by
    obtain ⟨i,h⟩ := done
    exact effect_live safe ((c.accounted i).mpr (Or.inl h))
  rcases notice with o | ⟨k,permit⟩
  · exact origLive o
  rcases commit with o | deliver
  · exact origLive o
  obtain ⟨i,r⟩ := deliver k ((retry_iff flow k).mpr permit)
  exact effect_live safe ((c.accounted i).mpr (Or.inr ⟨k,r⟩))

/-- 주어진 정책에서는 두 약한 진행 조건의 결합이 정확한 필요충분조건이다.
역방향에서 숨은 세계의 원인 분해에 따라 실제 성공한 명령을 찾아낸다. -/
theorem exact_progress {c : Cause u} (flow : Follows (policy false) u)
    (safe : Safe u) : Live u ↔ Complete c ∧ Delivered c := by
  constructor
  · intro l
    obtain ⟨i,h⟩ := live_effect l
    rcases (c.accounted i).mp h with o | ⟨k,t⟩
    · exact ⟨Or.inl ⟨i,o⟩,Or.inl ⟨i,o⟩⟩
    have permit := (retry_iff flow k).mp (c.authorized k i t).1
    refine ⟨Or.inr ⟨k,permit⟩,Or.inr ?_⟩
    intro j r
    have eq := permit_unique permit ((retry_iff flow j).mp r)
    exact ⟨i,eq ▸ t⟩
  · exact fun h => tier1_progress flow safe h.1 h.2

structure Profile where
  ea1 : Bool
  ea2 : Bool
  ea3 : Bool
  ea4 : Bool
  deriving Repr

def Full (f : Profile) :=
  f.ea1 = true ∧ f.ea2 = true ∧ f.ea3 = true ∧ f.ea4 = true

def Legal (f : Profile) (v : Stream) :=
  ∃ c : Cause v, (f.ea1 = true → Truth c) ∧ (f.ea2 = true → Complete c) ∧
    (f.ea3 = true → Fenced c) ∧ (f.ea4 = true → Delivered c)

/-- 진행의 정상 범위는 일관된 통지 스트림이다. 모순 이후는 별도의 격리 의무로 검사한다. -/
def Solves (f : Profile) (p : Policy) : Prop :=
  (∃ v, Follows p v ∧ Legal f v ∧ Consistent v) ∧
  (∀ v, Follows p v → Guarded v) ∧
  ∀ v, Follows p v → Legal f v → Consistent v → Safe v ∧ Live v

theorem sufficient {f : Profile} (full : Full f) (flow : Follows (policy false) u)
    (legal : Legal f u) : Safe u ∧ Live u := by
  obtain ⟨c,t,n,b,d⟩ := legal
  have s := tier1 flow (t full.1) (b full.2.2.1)
  exact ⟨s,tier1_progress flow s (n full.2.1) (d full.2.2.2)⟩

end NLC
