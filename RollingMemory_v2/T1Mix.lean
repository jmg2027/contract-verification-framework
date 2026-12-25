import T1Interval

/-!
# 열린 구간의 모든 혼합 정책을 실제 출력표 추첨으로 구현

동일한 결정론적 갱신을 거친 뒤 매번 세 가지 출력표 중 하나를 새로 뽑는다.
외부 요청열과 신호열은 사적 추첨 결과를 보기 전에 정해진다.
-/
set_option autoImplicit false
namespace Coins
open Delay

inductive Decoder where
  | backup | yes | no

def decode : Decoder → Code → Route
  | .backup, _ => .general
  | .yes, s => route s true
  | .no, s => route s false

structure Bag where
  backup : Nat
  yes : Nat
  no : Nat

def Bag.den (p : Bag) := p.backup + p.yes + p.no

def Bag.sum (p : Bag) (f : Decoder → Nat) :=
  p.backup*f .backup + p.yes*f .yes + p.no*f .no

def Bag.blend (p q : Bag) (a b : Nat) : Bag :=
  ⟨a*p.backup+b*q.backup, a*p.yes+b*q.yes, a*p.no+b*q.no⟩

def sampledCost (s : Node) (d x : Bool) (t : Decoder) :=
  cost s.2 (decode t (update s.1 d x))

/-- 확률 0인 표까지 포함하여 모든 실제 판독에서 안전성과 완료가 성립한다. -/
theorem sampled_safe (s : Node) (d x : Bool) (t : Decoder) :
    total d (update s.1 d x).1 = 1 ∧ 1 ≤ sampledCost s d x t ∧ sampledCost s d x t ≤ 5 := by
  refine ⟨?_,cost_range _ _⟩
  cases d <;> rfl

def Implements (p : Bag) (k : Rule) (r : Nat) :=
  p.den = 12*r ∧ ∀ s d x, p.sum (sampledCost s d x) = k.fee s d x

private theorem mul (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]

private theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm _ c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem gather (a b x y z w : Nat) :
    a*x + b*y + (a*z+b*w) = a*(x+z)+b*(y+w) := by
  rw [Nat.add_add_add_comm,Nat.mul_add,Nat.mul_add b]

private theorem combine (a b : Nat) {k l : Rule} {p q : Bag}
    (h : Implements p k 1) (j : Implements q l 1) :
    Implements (p.blend q a b) (mix a b k l) (a+b) := by
  constructor
  · unfold Bag.den Bag.blend
    rw [gather,gather]
    change a*p.den + b*q.den = _
    rw [h.1,j.1,Nat.mul_one,Nat.mul_add,Nat.mul_comm a,Nat.mul_comm b]
  · intro s d x
    change _ = a*k.fee s d x+b*l.fee s d x
    rw [← h.2,← j.2]
    unfold Bag.sum Bag.blend
    rw [distribute,distribute,distribute,mul a,mul b,mul a p.yes,mul b q.yes,
        mul a p.no,mul b q.no,gather,gather]

private theorem base_bags :
    Implements ⟨12,0,0⟩ general 1 ∧ Implements ⟨0,9,3⟩ coin 1 ∧
    Implements ⟨0,12,0⟩ eager 1 := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  all_goals rintro ⟨⟨d,q⟩,z⟩ u x
  all_goals cases q <;> cases z <;> cases x <;> rfl

/-- 분모는 (12r)^n이다. 현재 표본이 다음 코드에 영향을 주지 않아
    같은 미래 추첨 분포를 각 가지 안에서 독립적으로 사용한다. -/
def draws (p : Bag) (s : Node) : List Bool → List Bool → Nat
  | [], _ => 0
  | _::_, [] => 0
  | d::ds, x::xs =>
    let tail := draws p (update s.1 d x,x) ds xs
    p.sum (fun t => sampledCost s d x t * p.den^ds.length + tail)

private theorem expand (p : Bag) (f : Decoder → Nat) (n c : Nat) :
    p.sum (fun t => f t*n+c) = p.sum f*n+p.den*c := by
  unfold Bag.sum Bag.den
  rw [Nat.mul_add,Nat.mul_add p.yes,Nat.mul_add p.no,
      ← mul p.backup,← mul p.yes,← mul p.no,Nat.add_add_add_comm _ (p.backup*c) _ (p.yes*c),
      Nat.add_add_add_comm _ (p.backup*c+p.yes*c),← distribute _ _ n,
      ← distribute _ _ c,← distribute _ _ n,← distribute _ _ c]

/-- 임의 길이의 사적 표본열에 대한 가중합이 각 단계의 평균 비용 합과 일치한다. -/
theorem sampled_expectation {k : Rule} {p : Bag} {r : Nat} (ok : Implements p k r)
    (s : Node) (ds xs : List Bool) (len : xs.length = ds.length) :
    draws p s ds xs * p.den = pathCost (asKernel k) s ds xs * p.den^ds.length := by
  induction ds generalizing s xs with
  | nil => rw [draws,pathCost,Nat.zero_mul,Nat.zero_mul]
  | cons d ds ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [draws,expand,ok.2,Nat.mul_comm p.den (draws _ _ _ _),
          ih _ _ (Nat.succ.inj len),pathCost,← distribute _ _ (p.den^ds.length),
          List.length_cons,Nat.pow_succ,mul _ (p.den^ds.length)]
      rfl

/-- 열린 구간 후보의 모든 혼합에서 동일한 2비트 갱신과 세 출력표의
    정수 질량만으로 전이당 평균 비용을 실현한다. -/
theorem sampled_mix (a b : Nat) (k : Rule)
    (shape : k = mix a b general coin ∨ k = mix a b coin eager) :
    ∃ p : Bag, Implements p k (a+b) := by
  obtain ⟨g,c,e⟩ := base_bags
  rcases shape with rfl | rfl
  · exact ⟨_,combine a b g c⟩
  · exact ⟨_,combine a b c e⟩

theorem open_interval_realized (r w : Nat) (lo : 3*r < w) (hi : w < 5*r) :
    ∃ (k : Rule) (p : Bag), 0 < p.den ∧ Implements p k r ∧ Guaranteed k ∧ k.w = 12*w ∧
      (∀ s ds xs, xs.length = ds.length →
        draws p s ds xs * (12*r) = pathCost (asKernel k) s ds xs * (12*r)^ds.length) ∧
      ∀ (S : Type) (m : Machine S), Correct m → Fits (S := S) 2 →
        ¬ Budget m (4*r) k.g (12*w) := by
  obtain ⟨a,b,k,len,shape,g,worst,strict⟩ := open_interval r w lo hi
  obtain ⟨p,impl⟩ := sampled_mix _ _ _ shape
  rw [len] at impl
  have pos : 0 < r := by
    cases r with
    | zero => cases hi
    | succ n => exact Nat.succ_pos n
  refine ⟨k,p,?_,impl,g,worst,?_,strict⟩
  · rw [impl.1]
    exact Nat.mul_pos (by decide) pos
  · intro s ds xs l
    rw [← impl.1]
    exact sampled_expectation impl _ _ _ l

end Coins
