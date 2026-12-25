import T1Stochastic
import Slice
set_option autoImplicit false

/-!
4개 물리 코드의 임의 확률 제어기에서 기실행 여부 한쪽을 고정한다.
난수 표본을 하나 고정한 결정론적 기계로 작은 쪽 코드 집합만 찾는다.
그 뒤에는 같은 집합에서 모든 표본의 전이를 원래 분포 그대로 모사한다.
-/
namespace RandomMoore

structure Controller (I S : Type) where
  init : S
  upd : I → S → Bool → Bool → S
  status : S → Bool
  out : I → S → Delay.Route

variable {I S R : Type}

def Valid (m : Controller I S) :=
  ∀ i s d x, m.status (m.upd i s d x) = d

theorem slice_two [Values R] [DecidableEq S] (seed : I) (law : Law I R)
    {m : Controller I S} (ok : Valid m) (fit : Delay.Fits (S := S) 2) :
    ∃ (d : Bool) (repr : Bool → S) (p : Predictor I R), p.law = law ∧
      (∀ j, m.status (repr j) = d) ∧
      (∀ s, m.status s = d → ∃ j, repr j = s) ∧
      (∀ i j x, m.upd i (repr j) d x = repr (p.upd i j x)) ∧
      ∀ i j, m.out i (repr j) = p.out i j := by
  let frozen : Delay.Machine S := ⟨m.init,m.upd seed,m.status,m.out seed⟩
  have safe : Delay.Valid frozen := ok seed
  obtain ⟨d,_,repr,hd,_,_,cover⟩ := Delay.slice_two safe fit
  let encode : S → Bool := fun s => if repr false = s then false else true
  have roundtrip (s : S) (h : m.status s = d) : repr (encode s) = s := by
    unfold encode
    split
    · assumption
    · obtain ⟨j,hj⟩ := cover s h
      cases j
      · exact (‹¬ repr false = s› hj).elim
      · exact hj
  let p : Predictor I R :=
    ⟨law,fun i j x => encode (m.upd i (repr j) d x),fun i j => m.out i (repr j)⟩
  exact ⟨d,repr,p,rfl,hd,cover,fun i j x => (roundtrip _ (ok i (repr j) d x)).symm,
    fun _ _ => rfl⟩

/-- 도달 상태에서만 기실행 신호가 정확한 제어기. 갱신 난수와 상태 판독 난수의
모든 조합에 대해 정확성을 요구한다. 독립인 두 난수에서는 각각의 지지집합을 쓴다. -/
structure RawController (I S : Type) where
  init : S
  upd : I → S → Bool → Bool → S
  status : I → S → Bool
  out : I → S → Delay.Route

abbrev Samples (I : Type) := List (I × Bool × Bool)

def walk (init : S) (upd : I → S → Bool → Bool → S) : Samples I → S
  | [] => init
  | (i,d,x) :: past => upd i (walk init upd past) d x

def ReachCorrect (m : RawController I S) :=
  ∀ past i j d x, m.status j (m.upd i (walk m.init m.upd past) d x) = d

def normalize (seed : I) (m : RawController I S) : Controller I S :=
  ⟨m.init,fun i s d x =>
    if m.status seed (m.upd i s d x) = d then m.upd i s d x else m.upd i m.init d x,
    m.status seed,m.out⟩

variable {m : RawController I S}

theorem normalize_valid (seed : I) (ok : ReachCorrect m) : Valid (normalize seed m) := by
  intro i s d x
  change m.status seed
    (if m.status seed (m.upd i s d x) = d then m.upd i s d x else m.upd i m.init d x) = d
  split
  · assumption
  · exact ok [] i seed d x

theorem normalize_walk (seed : I) (ok : ReachCorrect m) (past : Samples I) :
    walk (normalize seed m).init (normalize seed m).upd past = walk m.init m.upd past := by
  induction past with
  | nil => rfl
  | cons a past ih =>
    obtain ⟨i,d,x⟩ := a
    rw [walk,walk,ih]
    exact if_pos (ok past i seed d x)

theorem normalize_observation (seed : I) (ok : ReachCorrect m)
    (past : Samples I) (i j t : I) (d x : Bool) :
    let tr := (i,d,x) :: past
    let v := normalize seed m
    let r := walk v.init v.upd tr
    let s := walk m.init m.upd tr
    v.status r = m.status j s ∧ v.out t r = m.out t s := by
  dsimp only
  rw [normalize_walk seed ok]
  exact ⟨(ok past i seed d x).trans (ok past i j d x).symm,rfl⟩

end RandomMoore
