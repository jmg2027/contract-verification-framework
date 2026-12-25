import StreamCore
set_option autoImplicit false
namespace RandomMoore
open Delay

inductive Count where
  | z | o | t
  deriving DecidableEq, Repr

def val : Count → Nat
  | .z => 0
  | .o => 1
  | .t => 2

def cnt : Bool → Bool → Count
  | false, false => .z
  | false, true => .o
  | true, false => .o
  | true, true => .t

abbrev Row := Count × Count

/-- 새 난수가 선택한 결정론적 갱신 표. 서로 다른 두 시점의 표는 독립이다. -/
def kind (u : Bool → Bool → Bool) : Row :=
  (cnt (u false false) (u false true), cnt (!(u true false)) (!(u true true)))

def delta (t : Row) := val t.1 + val t.2

def low (u v : Row) (i : Bool) :=
  36 - 12 * (if (if i then u.2 else u.1) = .o then
    (if delta v ≤ 2 then 2 - delta v else delta v - 2) else 0)

def trials (u v : Bool → Bool → Bool) (a : Bool → Route) (i : Bool) :=
  let c (x y) := 3 * cost x (a (v (u i x) y))
  c false false + c false true + c true false + c true true

def binary (a b : Bool) (x : Bool) := if x then b else a
def decoder (a b : Route) (x : Bool) := if x then b else a

private def rowCost (a b : Bool) (v : Bool → Bool → Bool) (r : Bool → Route) :=
  trials (fun _ => binary a b) v r false

private def localOK (a b c d e f : Bool) (p q : Route) :=
  let v := fun i => if i then binary e f else binary c d
  rowCost a b v (decoder p q)

set_option maxHeartbeats 4000000 in
private theorem rowCheck (a b c d e f : Bool) (p q : Route) :
    36 - 12 * (if cnt a b = .o then
      (if val (cnt c d) + val (cnt (!e) (!f)) ≤ 2 then
        2 - (val (cnt c d) + val (cnt (!e) (!f))) else
        val (cnt c d) + val (cnt (!e) (!f)) - 2) else 0) ≤ localOK a b c d e f p q := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases p <;> cases q <;> decide

theorem trials_lower (u v : Bool → Bool → Bool) (r : Bool → Route) (i : Bool) :
    low (kind u) (kind v) i ≤ trials u v r i := by
  have out (x) : r x = decoder (r false) (r true) x := by cases x <;> rfl
  have ext (x y) : v x y = (if x then binary (v true false) (v true true)
      else binary (v false false) (v false true)) y := by cases x <;> cases y <;> rfl
  have eq : trials u v r i = localOK (u i false) (u i true) (v false false)
      (v false true) (v true false) (v true true) (r false) (r true) := by
    unfold trials
    dsimp only
    rw [out (v (u i false) false),out (v (u i false) true),
        out (v (u i true) false),out (v (u i true) true),
        ext (u i false) false,ext (u i false) true,ext (u i true) false,ext (u i true) true]
    rfl
  rw [eq]
  have h := rowCheck (u i false) (u i true) (v false false)
      (v false true) (v true false) (v true true) (r false) (r true)
  cases i with
  | false => exact h
  | true =>
    have same : low (kind u) (kind v) true =
        low (cnt (u true false) (u true true),Count.z) (kind v) false := by
      unfold low kind
      dsimp only
      cases u true false <;> cases u true true <;> rfl
    rw [same]
    exact h

def left (t _ _ : Row) := delta t * 28
def right (t u v : Row) := val t.2 * low u v false + val t.1 * low u v true

def sym3 (f : Row → Row → Row → Nat) (a b c : Row) :=
  (f a b c + f a c b) + (f b a c + f b c a) + (f c a b + f c b a)

def sym4 (f : Row → Row → Row → Nat) (a b c d : Row) :=
  sym3 f a b c + sym3 f a b d + sym3 f a c d + sym3 f b c d

def every (p : Row → Bool) : Bool :=
  p (.z,.z) && p (.z,.o) && p (.z,.t) && p (.o,.z) && p (.o,.o) &&
  p (.o,.t) && p (.t,.z) && p (.t,.o) && p (.t,.t)

private theorem unpack (p : Row → Bool) (h : every p = true) (a : Row) : p a = true := by
  have both {x y : Bool} (e : (x && y) = true) : x = true ∧ y = true := by
    cases x <;> cases y <;> cases e <;> exact ⟨rfl,rfl⟩
  unfold every at h
  obtain ⟨h,h8⟩ := both h
  obtain ⟨h,h7⟩ := both h
  obtain ⟨h,h6⟩ := both h
  obtain ⟨h,h5⟩ := both h
  obtain ⟨h,h4⟩ := both h
  obtain ⟨h,h3⟩ := both h
  obtain ⟨h,h2⟩ := both h
  obtain ⟨h0,h1⟩ := both h
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> assumption

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem fourOK : (every fun a => every fun b => every fun c => every fun d =>
    decide (sym4 left a b c d ≤ sym4 right a b c d)) = true := by rfl

theorem sym_lower (a b c d : Row) : sym4 left a b c d ≤ sym4 right a b c d :=
  of_decide_eq_true (unpack _ (unpack _ (unpack _ (unpack _ fourOK a) b) c) d)

end RandomMoore
