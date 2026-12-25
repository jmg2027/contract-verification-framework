import T1Mean
set_option autoImplicit false

namespace RandomMoore
open Delay Values
variable {I R : Type} [Values R]

def copies (x : R) : Nat → R
  | 0 => num 0
  | n+1 => copies x n + x

theorem natCopies (x n : Nat) : copies (num x : R) n = num (n*x) := by
  induction n with
  | zero => rw [copies,Nat.zero_mul]
  | succ n ih => rw [copies,ih,Nat.succ_mul,nadd]

private theorem more {x y : R} (le : x ≤ y) (n : Nat) : copies x n ≤ copies y n := by
  induction n with
  | zero => exact refl _
  | succ _ ih => exact addLe ih le

private theorem plus (x y : R) (n : Nat) : copies (x+y) n = copies x n + copies y n := by
  induction n with
  | zero => exact (zero _).symm
  | succ n ih =>
    rw [copies,copies,copies,ih,swap4]

theorem meanCopies (p : Law I R) (f : I → R) (n : Nat) :
    copies (p.E f) n = p.E (fun i => copies (f i) n) := by
  induction n with
  | zero => exact (p.fix _).symm
  | succ n ih =>
    rw [copies,ih,← p.lin]
    exact p.eq fun _ => rfl

/-- 매 시점 새로운 난수로 전체 갱신표와 출력표를 뽑는다. 두 표 사이의 상관도 허용한다.
표본 간에는 독립성이 있고 과거에서 오는 사적 정보는 현재 저장된 비트 하나뿐이다. -/
structure Predictor (I R : Type) [Values R] where
  law : Law I R
  upd : I → Bool → Bool → Bool
  out : I → Bool → Route

namespace Predictor

variable (p : Predictor I R)
def row (t : I) := kind (p.upd t)
def scale (x : R) := p.law.E fun t => copies x (delta (p.row t))
def move (f : Bool → R) (i : Bool) :=
  p.law.E fun t => f (p.upd t i false) + f (p.upd t i true)

/-- 현재 비트를 기록한 뒤 다음 비트로 갱신하고 출력할 때의 비용. 단위는 실제 비용의 12배다. -/
def pay (i : Bool) :=
  p.law.E fun u => p.law.E fun v =>
    num (trials (p.upd u) (p.upd v) (p.out v) i)

def bias (i : Bool) :=
  p.law.E fun u => p.law.E fun v => num (low (p.row u) (p.row v) i)

theorem bias_low (i : Bool) : p.bias i ≤ p.pay i :=
  p.law.mono fun _ => p.law.mono fun _ => nle (trials_lower _ _ _ _)

theorem bias_bound (i : Bool) : p.bias i + p.bias i ≤ num 72 := by
  have u : p.bias i ≤ num 36 := by
    have b : p.bias i ≤ p.law.E (fun _ => p.law.E (fun _ => num 36)) :=
      p.law.mono fun _ => p.law.mono fun _ => nle (Nat.sub_le _ _)
    rw [p.law.fix,p.law.fix] at b
    exact b
  have h := addLe u u
  rw [← nadd] at h
  exact h

theorem scale_add (x y : R) : p.scale (x+y) = p.scale x + p.scale y := by
  unfold scale
  rw [← p.law.lin]
  exact p.law.eq fun _ => plus _ _ _

theorem scale_mono {x y : R} (h : x ≤ y) : p.scale x ≤ p.scale y :=
  p.law.mono fun _ => more h _

theorem move_add (f g : Bool → R) (i : Bool) :
    p.move (fun j => f j + g j) i = p.move f i + p.move g i := by
  unfold move
  rw [← p.law.lin]
  exact p.law.eq fun _ => swap4 _ _ _ _

theorem move_mono {f g : Bool → R} (h : ∀ j, f j ≤ g j) (i : Bool) :
    p.move f i ≤ p.move g i :=
  p.law.mono fun _ => addLe (h _) (h _)

theorem move_const (x : R) (i : Bool) :
    p.move (fun _ => x) i = x+x := p.law.fix _

theorem exchange (f : Bool → R) (i : Bool) :
    p.scale (p.move f i) = p.move (fun j => p.scale (f j)) i := by
  unfold scale move
  refine Eq.trans (p.law.eq fun _ => meanCopies p.law _ _) ?_
  rw [p.law.swap (fun t u => copies (f (p.upd u i false) + f (p.upd u i true)) (delta (p.row t)))]
  apply p.law.eq; intro t
  rw [← p.law.lin]
  exact p.law.eq fun _ => plus _ _ _

set_option maxHeartbeats 14000000 in
private theorem countBalance (a b c d i : Bool) (u v : Row) :
    let t := (cnt a b, cnt (!c) (!d))
    let l := if i then c else a
    let r := if i then d else b
    right t u v + (low u v i + low u v i) =
      delta t * low u v i + (low u v l + low u v r) := by
  obtain ⟨e,f⟩ := u
  obtain ⟨g,h⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide

private theorem balance (t : I) (u v : Row) (i : Bool) :
    right (p.row t) u v + (low u v i + low u v i) =
      delta (p.row t) * low u v i +
        (low u v (p.upd t i false) + low u v (p.upd t i true)) := by
  cases i
  · exact countBalance (p.upd t false false) (p.upd t false true)
      (p.upd t true false) (p.upd t true true) false _ _
  · exact countBalance (p.upd t false false) (p.upd t false true)
      (p.upd t true false) (p.upd t true true) true _ _

private theorem natExpand (f : I → I → Nat) (n : Nat) :
    copies (p.law.E fun u => p.law.E fun v => num (f u v)) n =
      (p.law.E fun u => p.law.E fun v => num (n*f u v)) := by
  rw [meanCopies]
  apply p.law.eq; intro u
  rw [meanCopies]
  exact p.law.eq fun v => natCopies _ _

private theorem balanceMean (i : Bool) :
    p.law.cube (fun t u v => right (p.row t) (p.row u) (p.row v)) +
      (p.bias i + p.bias i) = p.scale (p.bias i) + p.move p.bias i := by
  unfold Law.cube scale move
  conv => lhs; rhs; rw [← p.law.fix (p.bias i + p.bias i)]
  rw [← p.law.lin, ← p.law.lin]
  apply p.law.eq; intro t
  unfold bias
  rw [p.natExpand (fun u v => low (p.row u) (p.row v) i)]
  repeat rw [← p.law.lin]
  apply p.law.eq; intro u
  repeat rw [← p.law.lin]
  apply p.law.eq; intro v
  repeat rw [← nadd]
  exact congrArg num (p.balance t (p.row u) (p.row v) i)

theorem local_bound (i : Bool) :
    p.scale (num 28) + (p.bias i + p.bias i) ≤ p.scale (p.pay i) + p.move p.bias i := by
  have h := p.law.symmetrize (fun t u v => left (p.row t) (p.row u) (p.row v))
    (fun t u v => right (p.row t) (p.row u) (p.row v))
    (fun a b c d => sym_lower _ _ _ _)
  have eq : p.law.cube (fun t u v => left (p.row t) (p.row u) (p.row v)) =
      p.scale (num 28) := by
    unfold Law.cube left scale
    apply p.law.eq; intro a
    rw [p.law.fix,p.law.fix,natCopies]
  rw [eq] at h
  apply trans (addLe h (refl _))
  rw [p.balanceMean]
  exact addLe (p.scale_mono (p.bias_low i)) (refl _)

end Predictor
end RandomMoore
