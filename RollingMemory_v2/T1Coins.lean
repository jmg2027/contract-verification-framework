import StreamResults

/-!
확률적 출력의 구체적 증거. W는 외부 입력열을 고른 뒤 제어기의 사적 난수로 평균한
비용의 최악 장기 평균이다. 난수의 실현값 자체까지 최대화하는 계약은 별도로 다룬다.
-/
set_option autoImplicit false
namespace Coins
open Delay

abbrev Code := Bool × Bool
abbrev Node := Code × Bool

def update (s : Code) (d x : Bool) := (d, fast.next s.2 x)
def route (s : Code) (coin : Bool) : Route :=
  if s.2 then .zero else if coin then .one else .zero

def singleCost (s : Node) (d x r : Bool) :=
  cost s.2 (route (update s.1 d x) r)

/-- a와 b는 동전의 참과 거짓의 질량. 분모는 a+b다. -/
def graph (a b : Nat) : Kernel Node where
  next s d x := (update s.1 d x,x)
  fee s d x := a*singleCost s d x true + b*singleCost s d x false

theorem safe_every_coin (s : Node) (d x r : Bool) :
    total d (update s.1 d x).1 = 1 ∧
      1 ≤ singleCost s d x r ∧ singleCost s d x r ≤ 5 := by
  refine ⟨?_,cost_range _ _⟩
  cases d <;> rfl

/-- 전체 동전열의 가중 누적 비용. 분모는 (a+b)^n이다. -/
def toss (a b : Nat) (s : Node) : List Bool → List Bool → Nat
  | [], _ => 0
  | _::_, [] => 0
  | d::ds, x::xs =>
    let tail := toss a b ((graph a b).next s d x) ds xs
    a*(singleCost s d x true * (a+b)^ds.length + tail) +
    b*(singleCost s d x false * (a+b)^ds.length + tail)

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]

private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm _ c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem private_expectation (a b : Nat) (s : Node) (ds xs : List Bool)
    (len : xs.length = ds.length) :
    toss a b s ds xs * (a+b) = pathCost (graph a b) s ds xs * (a+b)^ds.length := by
  induction ds generalizing s xs with
  | nil => rw [toss,pathCost,Nat.zero_mul,Nat.zero_mul]
  | cons d ds ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [toss,pathCost,Nat.mul_add a,Nat.mul_add b,Nat.add_add_add_comm,← assoc a,
          ← assoc b,← dist (a*singleCost _ _ _ _),← dist a b, Nat.mul_comm (a+b),
          ih _ _ (Nat.succ.inj len),← dist _ _ ((a+b)^ds.length),
          List.length_cons,Nat.pow_succ,assoc _ ((a+b)^ds.length)]
      rfl

def proj (v : Joint → Nat) (s : Node) := v (s.1.2,s.2)
def Tight (k : Kernel Node) (g w : Nat) :=
  ∀ s ds,
    (ds.length*g)*2^ds.length ≤ mass k s ds + 24*2^ds.length ∧
    mass k s ds ≤ (ds.length*g+24)*2^ds.length ∧
    ds.length*w ≤ peak k s ds + 24 ∧ peak k s ds ≤ ds.length*w+24

private theorem squeeze {k : Kernel Node} {g w : Nat} {l u j j' : Node → Nat}
    (lo : Lower k g w l j) (hi : Upper k g w u j')
    (bl : ∀ s, l s ≤ 24 ∧ j s ≤ 24) (bu : ∀ s, u s ≤ 24 ∧ j' s ≤ 24) : Tight k g w := by
  intro s ds
  obtain ⟨a,b⟩ := lower_bound lo bl s ds
  obtain ⟨c,d⟩ := upper_bound hi bu s ds
  exact ⟨a,c,b,d⟩

/-- q'=0에서 2/3 확률로 전용 1. 분모 9에서 (23,33). -/
theorem improves_both : Tight (graph 6 3) 23 33 := by
  apply squeeze (l:=proj (quad 0 12 12 4)) (u:=proj (quad 0 12 16 4))
    (j:=proj (quad 12 12 12 0)) (j':=proj (quad 0 12 12 0))
  all_goals rintro ⟨⟨e,q⟩,z⟩
  all_goals cases e <;> cases q <;> cases z <;> decide

/-- q'=0에서 3/4 확률로 전용 1. 분모 12에서 (30,48). -/
theorem improves_at_four : Tight (graph 9 3) 30 48 := by
  apply squeeze (l:=proj (quad 0 12 12 0)) (u:=proj (quad 0 12 24 0))
    (j:=proj (quad 24 12 24 0)) (j':=proj (quad 0 12 12 0))
  all_goals rintro ⟨⟨e,q⟩,z⟩
  all_goals cases e <;> cases q <;> cases z <;> decide

theorem strict_gains :
    23*3 < 8*9 ∧ 33 < 4*9 ∧ 30*3 < 8*12 ∧ 48 = 4*12 ∧
    (4*23 + 33)*15 < 43*(5*9) := by decide

theorem deterministic_impossible {S : Type} {m : Machine S} (ok : Correct m)
    (fit : Fits (S := S) 2) :
    ¬ Budget m 3 23 33 ∧ ¬ Budget m 4 30 48 := by
  constructor
  · intro h
    exact (by decide : ¬8*3 ≤ 23) (capped_optimum (by decide) ok fit h (by decide))
  · intro h
    exact (by decide : ¬8*4 ≤ 30) (capped_optimum (by decide) ok fit h (by decide))

/-- 실현된 동전열까지 적대적으로 고르면 0 신호 및 모든 참 동전에서 매번 비용 5. -/
def allTrue (s : Node) : Nat → Nat
  | 0 => 0
  | n+1 => singleCost s false false true + allTrue ((graph 6 3).next s false false) n

theorem pathwise_counter (n : Nat) : allTrue ((false,false),false) n = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 5 + allTrue ((false,false),false) n = 5*(n+1)
    rw [ih,Nat.mul_succ,Nat.add_comm]

end Coins
