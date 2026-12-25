import T1Coins

/-!
결정론적 갱신은 세 정책에서 공통이다. 두 디코더 중 하나를 매번 독립적으로 선택한다.
각 분모 12에서 평균한 전이 비용에 다시 a:b 혼합을 사용한다. 외부 입력만 최악화한다.
-/
set_option autoImplicit false
namespace Coins
open Delay

structure Rule where
  fee : Node → Bool → Bool → Nat
  g : Nat
  w : Nat
  h : Node → Nat
  j : Node → Nat

def asKernel (r : Rule) : Kernel Node := ⟨fun s d x => (update s.1 d x,x),r.fee⟩

def Pass (r : Rule) := Upper (asKernel r) r.g r.w r.h r.j ∧
  ∀ s, r.h s ≤ 48 ∧ r.j s ≤ 48

def general : Rule := ⟨fun s _ _ => 12*cost s.2 .general,36,36,fun _ => 0,fun _ => 0⟩
def coin : Rule :=
  ⟨(graph 9 3).fee,30,48,proj (quad 0 12 24 0),proj (quad 0 12 12 0)⟩
def eager : Rule :=
  ⟨(graph 12 0).fee,28,60,proj (quad 16 16 48 0),fun _ => 0⟩

theorem endpoints : Pass general ∧ Pass coin ∧ Pass eager := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals rintro ⟨⟨d,q⟩,p⟩
  all_goals cases d <;> cases q <;> cases p <;> decide

def mix (a b : Nat) (k l : Rule) : Rule :=
  ⟨fun s d x => a*k.fee s d x + b*l.fee s d x,
    a*k.g + b*l.g, a*k.w + b*l.w,
    fun s => a*k.h s + b*l.h s, fun s => a*k.j s + b*l.j s⟩

private theorem rejoin (a b x y z w : Nat) :
    a*x + b*y + (a*z+b*w) = a*(x+z)+b*(y+w) := by
  rw [Nat.add_add_add_comm,Nat.mul_add,Nat.mul_add b]

private theorem twice (a x : Nat) : a*(2*x) = 2*(a*x) := by rw [Nat.two_mul,Nat.mul_add,Nat.two_mul]

private theorem convex {k l : Rule} (u : Pass k) (v : Pass l) (a b : Nat) :
    let r := mix a b k l
    Upper (asKernel r) r.g r.w r.h r.j ∧
      ∀ s, r.h s ≤ a*48+b*48 ∧ r.j s ≤ a*48+b*48 := by
  constructor
  · intro s d
    have avg := Nat.add_le_add (Nat.mul_le_mul_left a (u.1 s d).1)
      (Nat.mul_le_mul_left b (v.1 s d).1)
    rw [twice,twice,← Nat.mul_add] at avg
    constructor
    · dsimp only [mix,asKernel]
      rw [rejoin,rejoin a b (k.h _),rejoin,rejoin]
      exact avg
    · intro x
      dsimp only [mix,asKernel]
      rw [rejoin,rejoin a b k.w]
      exact Nat.add_le_add (Nat.mul_le_mul_left a ((u.1 s d).2 x))
        (Nat.mul_le_mul_left b ((v.1 s d).2 x))
  · exact fun s => ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (u.2 s).1) (Nat.mul_le_mul_left _ (v.2 s).1),
      Nat.add_le_add (Nat.mul_le_mul_left _ (u.2 s).2) (Nat.mul_le_mul_left _ (v.2 s).2)⟩

def Guaranteed (k : Rule) : Prop :=
  ∃ C : Nat, ∀ s ds, mass (asKernel k) s ds ≤ (ds.length*k.g+C)*2^ds.length ∧
      peak (asKernel k) s ds ≤ ds.length*k.w+C

theorem interpolate {k l : Rule} (u : Pass k) (v : Pass l) (a b : Nat) :
    Guaranteed (mix a b k l) := by
  obtain ⟨up,bounds⟩ := convex u v a b
  exact ⟨_,upper_bound up bounds⟩

private theorem mulDist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm _ c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem assocN (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]

private theorem denom (r n : Nat) : n*(4*r) = r*(n*4) := by
  rw [← assocN,Nat.mul_comm _ r]

/-- a:b는 범용과 동전 정책의 혼합이다. a,b가 모두 양수일 때 W<4이며 평균이 3보다 작다
(a=0이면 W가 4이므로 아래 단독 구간에서는 a>0까지 요구한다). -/
theorem interior_low (a b : Nat) (ha : 0 < a) (hb : 0 < b) {S : Type} {m : Machine S}
    (ok : Correct m) (fit : Fits (S := S) 2) :
    Guaranteed (mix a b general coin) ∧
    ¬ Budget m (4*(a+b)) (a*36+b*30) (a*36+b*48) := by
  refine ⟨interpolate endpoints.1 endpoints.2.1 _ _,?_⟩
  intro budget
  obtain ⟨g,w,front,_,avg,worst⟩ := two_pareto ok fit budget
  rw [denom,mulDist] at avg worst
  have high : 12 ≤ w → False := by
    intro ge
    have over := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by decide : 36 < 48) ha)
      (Nat.le_refl (b*48))
    have t := Nat.mul_le_mul_right 4 ge
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a t)
      (Nat.mul_le_mul_left b t)) worst) over
  rcases front with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact high (by decide)
  · exact high (by decide)
  · exact Nat.not_lt_of_ge avg (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (by decide : 30 < 36) hb) _)

/-- a:b는 동전과 전용 정책의 혼합이다. a>0이면 4 ≤ W상한 < 5이고 명목 평균은 8/3 미만이다. -/
theorem interior_high (a b : Nat) (ha : 0 < a) {S : Type} {m : Machine S}
    (ok : Correct m) (fit : Fits (S := S) 2) :
    Guaranteed (mix a b coin eager) ∧
    ¬ Budget m (4*(a+b)) (a*30+b*28) (a*48+b*60) := by
  refine ⟨interpolate endpoints.2.1 endpoints.2.2 _ _,?_⟩
  intro budget
  obtain ⟨g,w,front,_,avg,worst⟩ := two_pareto ok fit budget
  rw [denom,mulDist] at avg worst
  have high : 8 ≤ g → False := by
    intro ge
    have over := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by decide : 30 < 32) ha)
      (Nat.mul_le_mul_left b (by decide : 28 ≤ 32))
    have t := Nat.mul_le_mul_right 4 ge
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a t)
      (Nat.mul_le_mul_left b t)) avg) over
  rcases front with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Nat.not_lt_of_ge worst (Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (by decide : 48 < 60) ha) (Nat.le_refl (b*60)))
  · exact high (by decide)
  · exact high (by decide)

end Coins

namespace Coins
open Delay

private theorem remove (x y z : Nat) (l : x+y ≤ x+z) : y ≤ z := by
  induction x with
  | zero => rw [Nat.zero_add,Nat.zero_add] at l; exact l
  | succ x ih =>
    rw [Nat.succ_add,Nat.succ_add] at l
    exact ih (Nat.le_of_succ_le_succ l)

private theorem splitRate (r w k : Nat) (lo : k*r ≤ w) (hi : w < (k+1)*r) :
    ∃ a b, a+b=r ∧ 0<a ∧ k*r+b=w := by
  obtain ⟨b,hb⟩ := Nat.le.dest lo
  rw [Nat.succ_mul,← hb] at hi
  have lt : b < r := remove _ _ _ hi
  obtain ⟨a,ha⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have pos : 0 < a := by
    cases a with
    | zero => rw [← ha] at lt; exact (Nat.lt_irrefl _ lt).elim
    | succ _ => exact Nat.succ_pos _
  exact ⟨a,b,(Nat.add_comm _ _).trans ha,pos,hb⟩

/-- 3과 5 사이 모든 유리수 w/r에서 결정론적 명목 최적치보다 엄격히 좋은
확률 출력 정책이 있다. 분모는 12r, w는 정수 분자다. -/
theorem open_interval (r w : Nat) (lo : 3*r < w) (hi : w < 5*r) :
    ∃ a b k, a+b = r ∧ (k = mix a b general coin ∨ k = mix a b coin eager) ∧
      Guaranteed k ∧ k.w = 12*w ∧
      ∀ (S : Type) (m : Machine S), Correct m → Fits (S := S) 2 →
        ¬ Budget m (4*r) k.g (12*w) := by
  by_cases cut : w < 4*r
  · obtain ⟨a,b,h,ha,hb⟩ := splitRate r w 3 (Nat.le_of_lt lo) cut
    have pos : 0 < b := by
      rw [← hb] at lo
      exact remove (3*r) _ _ lo
    have eq : a*36+b*48 = 12*w := by
      rw [← hb,← h,Nat.mul_add,← assocN, Nat.mul_comm 12 b,
        Nat.mul_comm (12*3),mulDist,Nat.add_assoc,← Nat.mul_add]
    refine ⟨a,b,_,h,Or.inl rfl,interpolate endpoints.1 endpoints.2.1 a b,eq,?_⟩
    intro S m ok fit
    rw [← h,← eq]
    exact (interior_low a b ha pos ok fit).2
  · obtain ⟨a,b,h,ha,hb⟩ := splitRate r w 4 (Nat.le_of_not_gt cut) hi
    have eq : a*48+b*60 = 12*w := by
      rw [← hb,← h,Nat.mul_add,← assocN, Nat.mul_comm 12 b,
        Nat.mul_comm (12*4),mulDist,Nat.add_assoc,← Nat.mul_add]
    refine ⟨a,b,_,h,Or.inr rfl,interpolate endpoints.2.1 endpoints.2.2 a b,eq,?_⟩
    intro S m ok fit
    rw [← h,← eq]
    exact (interior_high a b ha ok fit).2

end Coins
