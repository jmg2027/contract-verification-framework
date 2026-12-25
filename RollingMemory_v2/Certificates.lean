import PotentialData
import Amortize

/-!
입력 확률은 전이표에 가정하지 않는다. 명목 비용은 0과 1을 반반 주며
최악 비용은 매 단계 임의로 고른다. 잠재함수는 직전 신호와 기억의 쌍에만 붙는다.
비용과 속도는 모두 실제 값의 3배로 스케일한다.
-/
set_option autoImplicit false
namespace Delay

def tinyK (p : Tiny) : Kernel Joint where
  next s _ x := (p.next s.1 x, x)
  fee s _ x := 3 * loss p s.1 s.2 x

def cert (p : Tiny) : Cert :=
  table (p.next false false) (p.next false true) (p.next true false) (p.next true true)
    (p.read false) (p.read true)

def Frontier (g w : Nat) :=
  (g = 7 ∧ w = 15) ∨ (g = 8 ∧ w = 12) ∨ (g = 9 ∧ w = 9)

instance (g w : Nat) : Decidable (Frontier g w) := by unfold Frontier; infer_instance

def make (a b c d : Bool) (u v : Route) : Tiny :=
  ⟨fun i x => if i then (if x then d else c) else (if x then b else a),
   fun i => if i then v else u⟩

private def Local (p : Tiny) (z : Cert) (s : Joint) :=
  z.h s ≤ 18 ∧ z.j s ≤ 18 ∧
  (2 * (z.g + z.h s) ≤ ((tinyK p).fee s false false + (tinyK p).fee s false true) +
      (z.h ((tinyK p).next s false false) + z.h ((tinyK p).next s false true))) ∧
  (∃ x, z.w + z.j s ≤ (tinyK p).fee s false x + z.j ((tinyK p).next s false x))

private instance (p : Tiny) (z : Cert) (s : Joint) : Decidable (Local p z s) := by
  unfold Local; infer_instance

private def Check (p : Tiny) (z : Cert) :=
  Frontier z.g z.w ∧ (p.read false = p.read true → z.g = 9 ∧ z.w = 9) ∧
  ∀ i prev, Local p z (i,prev)

private instance (p : Tiny) (z : Cert) : Decidable (Check p z) := by
  unfold Check; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem check (a b c d : Bool) (u v : Route) :
    Check (make a b c d u v) (table a b c d u v) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> decide

private theorem checked (p : Tiny) : Check p (cert p) := by
  let q := make (p.next false false) (p.next false true)
    (p.next true false) (p.next true true) (p.read false) (p.read true)
  have step (i x) : p.next i x = q.next i x := by cases i <;> cases x <;> rfl
  have read (i) : p.read i = q.read i := by cases i <;> rfl
  have c : Check q (cert p) := check _ _ _ _ _ _
  refine ⟨c.1,c.2.1,?_⟩
  intro i prev
  have eq (x) : (tinyK p).fee (i,prev) false x = (tinyK q).fee (i,prev) false x := by
    change 3 * cost prev (p.read (p.next i x)) = 3 * cost prev (q.read (q.next i x))
    rw [step, read]
  have nx (x) : (tinyK p).next (i,prev) false x = (tinyK q).next (i,prev) false x :=
    congrArg (fun t => (t,x)) (step i x)
  obtain ⟨h,j,g,x,w⟩ := c.2.2 i prev
  refine ⟨h,j,?_,x,?_⟩
  · rw [eq,eq,nx,nx]; exact g
  · rw [eq,nx]; exact w

/-- 모든 2상태 예측기의 긴 실행 비용을 세 가지 대표 비용 중 하나로 아래에서 제한한다. -/
theorem certified (p : Tiny) :
    Frontier (cert p).g (cert p).w ∧
    (p.read false = p.read true → (cert p).g = 9 ∧ (cert p).w = 9) ∧
    Lower (tinyK p) (cert p).g (cert p).w (cert p).h (cert p).j ∧
    ∀ s, (cert p).h s ≤ 18 ∧ (cert p).j s ≤ 18 := by
  obtain ⟨pair,constant,each⟩ := checked p
  exact ⟨pair,constant,fun s _ => (each s.1 s.2).2.2,
    fun s => ⟨(each s.1 s.2).1,(each s.1 s.2).2.1⟩⟩

end Delay
