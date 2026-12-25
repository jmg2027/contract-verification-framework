import T1Limit
import T1Slice

/-!
# 네 코드까지의 일반 확률 Moore 제어기
표본형은 정확히 양의 질량인 표들로 구성한다. 동일한 분포로 매번 독립 추출한다.
입력 x는 독립인 공정 비트이고 d는 시험자가 상수로 고정할 수 있다.
-/
set_option autoImplicit false
namespace RandomMoore
open Values Size Delay
variable {I S R : Type} [Values R]

def Positive (law : Law I R) : Prop :=
  ∀ f g : I → R, (∀ i, f i ≤ g i) → law.E g ≤ law.E f → ∀ i, g i ≤ f i

private theorem classify (l : List I) (f : I → Nat) :
    (∃ i, 0 < f i) ∨ ∀ i, i ∈ l → ¬0 < f i := by
  induction l with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons i l ih =>
    by_cases b : 0 < f i
    · exact Or.inl ⟨i,b⟩
    rcases ih with h|h
    · exact Or.inl h
    right
    intro j m
    cases m with
    | head => exact b
    | tail _ hy => exact h _ hy

theorem supported (l : List I) (all : ∀ i, i ∈ l) {p : Predictor I R}
    (hp : Positive p.law) : p.FullSupport := by
  refine ⟨hp,fun f => ?_⟩
  rcases classify l f with h|h
  · exact Or.inl h
  · exact Or.inr (fun i => h i (all i))

private theorem addEq {a b c d : R} (l : a = b) (r : c = d) : a+c = b+d := by rw [l,r]

variable [Size R]

/-- 고정한 d에서 실제 갱신·출력을 평가한 기대 누적 비용의 12배. -/
def bill (L : Law I R) (upd : I → S → Bool → Bool → S) (out : I → S → Route)
    (d : Bool) : Nat → S → Bool → R
  | 0, _, _ => num 0
  | n+1, s, z =>
    L.E (fun t => num (6 * (cost z (out t (upd t s d false)) +
                             cost z (out t (upd t s d true))))) +
    half (L.E (fun t => bill L upd out d n (upd t s d false) false +
                        bill L upd out d n (upd t s d true) true))

private theorem embed {m : Controller I S} {d : Bool} {f : Bool → S} {p : Predictor I R}
    (transit : ∀ i j x, m.upd i (f j) d x = f (p.upd i j x))
    (out : ∀ i j, m.out i (f j) = p.out i j)
    (n : Nat) (i z : Bool) :
    bill p.law m.upd m.out d n (f i) z = p.full n i z := by
  induction n generalizing i z with
  | zero => rfl
  | succ n ih =>
    rw [bill,Predictor.full]
    apply addEq
    · apply p.law.eq; intro t
      rw [transit,transit,out,out]
    · apply congrArg half
      apply p.law.eq; intro t
      rw [transit,transit,ih,ih]

private theorem agrees (seed : I) (L : Law I R) {m : RawController I S}
    (ok : ReachCorrect m) (d : Bool) (n : Nat) (h : Samples I) (z : Bool) :
    let a := normalize seed m
    bill L a.upd a.out d n (walk a.init a.upd h) z =
    bill L m.upd m.out d n (walk m.init m.upd h) z := by
  induction n generalizing h z with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [bill,bill]
    apply addEq
    · apply L.eq; intro t
      have h0 := (normalize_observation seed ok h t seed t d false).2
      have h1 := (normalize_observation seed ok h t seed t d true).2
      rw [walk,walk] at h0 h1
      rw [h0,h1]
    · apply congrArg half
      apply L.eq; intro t
      exact addEq (ih ((t,d,false)::h) false) (ih ((t,d,true)::h) true)

private theorem halfBound {a b c k : R} (h : c ≤ a + k) (l : c ≤ b + k) :
    c ≤ half (a+b) + k := by
  apply twice
  rw [swap4,double]
  have t := addLe h l
  rw [swap4] at t
  exact t

/-- 모든 확률 갱신 및 경로 디코더에 대한 하한. 하나의 상수 d와 길이 독립 K가
존재하여 실제 시작점에서 12 E[비용] + K ≥ 28 n. 따라서 명목 장기 평균은 7/3 이상이다. -/
theorem stochastic_floor [DecidableEq S] (L : Law I R) (seed : I)
    (l : List I) (all : ∀ i, i ∈ l) (pos : Positive L) {m : RawController I S}
    (ok : ReachCorrect m) (fit : Delay.Fits (S := S) 2) :
    ∃ (d : Bool) (K : Nat), ∀ n z, num (n*28) ≤ bill L m.upd m.out d n m.init z + num K := by
  let a := normalize seed m
  have good : Valid a := normalize_valid seed ok
  obtain ⟨d,f,p,eq,_,cover,step,out⟩ := slice_two seed L good fit
  have reg : p.FullSupport := supported l all (by rw [eq]; exact pos)
  obtain ⟨K,hK⟩ := Predictor.nominal_floor reg
  have layer (n : Nat) (t : I) (x : Bool) :
      num (n*28) ≤ bill L a.upd a.out d n (a.upd t a.init d x) x + num K := by
    obtain ⟨j,hj⟩ := cover _ (good t a.init d x)
    rw [← hj,← eq,embed step out]
    exact hK n j x
  refine ⟨d,K+28,fun n z => ?_⟩
  have e : bill L a.upd a.out d n a.init z = bill L m.upd m.out d n m.init z :=
    agrees seed L ok d n [] z
  rw [← e]
  cases n with
  | zero => rw [Nat.zero_mul]; exact nonneg _
  | succ n =>
    let child := fun t x => bill L a.upd a.out d n (a.upd t a.init d x) x
    have each (x) : num (n*28) ≤ L.E (fun t => child t x) + num K := by
      have hs : L.E (fun _ => num (n*28)) ≤ L.E (fun t => child t x + num K) :=
        L.mono fun t => layer n t x
      rw [L.fix,L.lin,L.fix] at hs
      exact hs
    rw [Nat.succ_mul,nadd,bill,nadd,← assoc]
    apply addLe _ (refl _)
    apply Values.trans (halfBound (each false) (each true))
    apply addLe _ (refl _)
    rw [L.lin]
    have prepend (u v : R) : v ≤ u + v := by
      have le := addLe (nonneg u) (refl v)
      rw [comm (num 0),zero] at le
      exact le
    exact prepend _ _

end RandomMoore
