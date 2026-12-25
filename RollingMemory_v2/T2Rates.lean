import Amortize
import RateMath
import T2Data

/-!
직전 비트 p는 환경 상태이며 제어기가 직접 읽지 못합니다. 현재 비트 x를 받아
코드 q를 먼저 갱신한 후 그 코드만으로 행동을 고릅니다. 비용 단위는 1/24입니다.
Amortize의 고정 입력 자리는 사용하지 않으며 목록 길이만 지평을 나타냅니다.
-/
set_option autoImplicit false
namespace T2
open Delay

abbrev Update := Bool → Bool → Bool
abbrev Decoder := Bool → Bool

def average : Update := fun q x => x && !q
def robust : Update := fun _ x => x

-- b가 참일 때만 직전 0, 현재 1인 오답에 할인이 적용됩니다.
def penalty (b p x a : Bool) : Nat :=
  if a = p then 0 else if b && !p && x then 1 else 2

def model (b : Bool) (u : Update) (d : Decoder) : Kernel Joint where
  next s _ x := (u s.1 x, x)
  fee s _ x := 24 * penalty b s.2 x (d (u s.1 x))

-- 한 행은 입력에 따라 달라지고 다른 행은 그 행으로 돌아가는 네 갱신표입니다.
def groupA (u : Update) : Bool :=
  ((u false false != u false true) && !u true false && !u true true) ||
  (u false false && u false true && (u true false != u true true))

def cert (u : Update) (d : Decoder) :=
  lookup (u false false) (u false true) (u true false) (u true true) (d false) (d true)

def target (b : Bool) (z : Cert) := if b then z.w else 48
def bias (b : Bool) (z : Cert) := if b then z.j else z.sym

def Gaps (a : Bool) (z : Cert) : Prop :=
  16 ≤ z.g ∧ 36 ≤ z.w ∧ (a = true → 40 ≤ z.w) ∧
  (a = false → 18 ≤ z.g) ∧ (z.g ≤ 16 → z.w = 48)

private def Row (k : Kernel Joint) (b : Bool) (z : Cert) (s : Joint) : Prop :=
  z.h s ≤ 72 ∧ bias b z s ≤ 72 ∧
  2 * (z.g + z.h s) ≤ k.fee s false false + k.fee s false true +
      (z.h (k.next s false false) + z.h (k.next s false true)) ∧
  ∃ x, target b z + bias b z s ≤ k.fee s false x + bias b z (k.next s false x)

private def Checked (u : Update) (d : Decoder) (z : Cert) : Prop :=
  Gaps (groupA u) z ∧ ∀ b q p, Row (model b u d) b z (q, p)

private instance (u : Update) (d : Decoder) (z : Cert) : Decidable (Checked u d z) := by
  unfold Checked Gaps Row; infer_instance

private def trans (a b c e : Bool) : Update :=
  fun q x => if q then (if x then e else c) else (if x then b else a)

private def decode (l r : Bool) : Decoder := fun q => if q then r else l

set_option maxHeartbeats 8000000 in
private theorem validate (a b c e l r : Bool) :
    Checked (trans a b c e) (decode l r) (lookup a b c e l r) := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases l <;> cases r <;> decide

/-- 임의의 함수도 여섯 입력 위치를 읽으면 전수 검사한 표와 각 전이에서 일치합니다. -/
theorem certified (u : Update) (d : Decoder) (b : Bool) :
    Gaps (groupA u) (cert u d) ∧
    Lower (model b u d) (cert u d).g (target b (cert u d)) (cert u d).h (bias b (cert u d)) ∧
    ∀ s, (cert u d).h s ≤ 72 ∧ bias b (cert u d) s ≤ 72 := by
  let v := trans (u false false) (u false true) (u true false) (u true true)
  let e := decode (d false) (d true)
  have same (q x) : u q x = v q x := by cases q <;> cases x <;> rfl
  have read (q) : d q = e q := by cases q <;> rfl
  have checks : Checked v e (cert u d) := validate _ _ _ _ _ _
  have row (s : Joint) := checks.2 b s.1 s.2
  refine ⟨checks.1, ?_, fun s => ⟨(row s).1, (row s).2.1⟩⟩
  intro s t
  have fee (x) : (model b u d).fee s t x = (model b v e).fee s false x := by
    dsimp only [model]
    rw [same, read]
  have nxt (x) : (model b u d).next s t x = (model b v e).next s false x :=
    congrArg (fun j => (j, x)) (same s.1 x)
  obtain ⟨avg, x, worst⟩ := (row s).2.2
  refine ⟨?_, x, ?_⟩
  · rw [fee, fee, nxt, nxt]; exact avg
  · rw [fee, nxt]; exact worst

/-- 장기 비용의 유리수 상한 a/(24r). 오차 C는 구간 길이와 무관합니다. -/
def Nominal {S : Type} (k : Kernel S) (s : S) (r a : Nat) : Prop :=
  ∃ C, ∀ ds, mass k s ds * r ≤ (ds.length * a + C) * 2^ds.length

def Worst {S : Type} (k : Kernel S) (s : S) (r a : Nat) : Prop :=
  ∃ C, ∀ ds, peak k s ds * r ≤ ds.length * a + C

private theorem long (n : Nat) : ∃ ds : List Bool, n < ds.length := by
  induction n with
  | zero => exact ⟨[false], Nat.zero_lt_succ _⟩
  | succ n ih =>
    obtain ⟨ds, h⟩ := ih
    exact ⟨false :: ds, Nat.succ_lt_succ h⟩

variable {u : Update} {d : Decoder} {s : Joint} {b : Bool} {r a : Nat}

theorem nominal_lower (hi : Nominal (model b u d) s r a) : (cert u d).g * r ≤ a := by
  obtain ⟨C, top⟩ := hi
  obtain ⟨ds, len⟩ := long (72*r+C)
  obtain ⟨_, lo, bounded⟩ := certified u d b
  exact rate_bound len (Nat.pow_pos (by decide : 0 < 2))
    (lower_bound lo bounded s ds).1 (top ds)

theorem worst_lower (hi : Worst (model b u d) s r a) : target b (cert u d) * r ≤ a := by
  obtain ⟨C, top⟩ := hi
  obtain ⟨ds, len⟩ := long (72*r+C)
  obtain ⟨_, lo, bounded⟩ := certified u d b
  apply rate_bound (t := 1) (m := peak (model b u d) s ds) len (by decide)
  · rw [Nat.mul_one, Nat.mul_one]; exact (lower_bound lo bounded s ds).2
  · rw [Nat.mul_one]; exact top ds

theorem nominal_min (hi : Nominal (model b u d) s r a) : 16*r ≤ a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (certified u d b).1.1) (nominal_lower hi)

theorem worst_min (hi : Worst (model true u d) s r a) : 36*r ≤ a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (certified u d true).1.2.1) (worst_lower hi)

/-- 하한을 따라가는 하나의 결정론적 적대자입니다. 각 지평에 맞춰 새로 고르지 않습니다. -/
def cumulative (k : Kernel Joint) (pick : Joint → Bool) (s : Joint) : Nat → Nat
  | 0 => 0
  | n+1 => k.fee s false (pick s) + cumulative k pick (k.next s false (pick s)) n

theorem one_adversary (b : Bool) (u : Update) (d : Decoder) :
    ∃ pick, ∀ s n, n * target b (cert u d) ≤ cumulative (model b u d) pick s n + 72 := by
  let k := model b u d
  let j := bias b (cert u d)
  let w := target b (cert u d)
  let pick := fun s => if w + j s ≤ k.fee s false false + j (k.next s false false)
    then false else true
  obtain ⟨_, step, bounded⟩ := certified u d b
  have witness (s : Joint) : w + j s ≤ k.fee s false (pick s) + j (k.next s false (pick s)) := by
    unfold pick
    split
    · assumption
    · obtain ⟨x, hx⟩ := (step s false).2
      cases x with
      | false => exact (‹¬ w + j s ≤ k.fee s false false + j (k.next s false false)› hx).elim
      | true => exact hx
  have strong (s : Joint) (n : Nat) : n*w + j s ≤ cumulative k pick s n + 72 := by
    induction n generalizing s with
    | zero => rw [Nat.zero_mul, Nat.zero_add]; exact (bounded s).2
    | succ n ih =>
      rw [Nat.succ_mul, Nat.add_assoc, cumulative]
      apply Nat.le_trans (Nat.add_le_add_left (witness s) _)
      rw [Nat.add_left_comm, Nat.add_assoc (k.fee s false (pick s))]
      exact Nat.add_le_add_left (ih _) _
  exact ⟨pick, fun s n => Nat.le_trans (Nat.le_add_right _ _) (strong s n)⟩

private def TopTest (k : Kernel Joint) (g w : Nat) (h j : Joint → Nat) : Prop :=
  ∀ q p, let s := (q,p)
    h s ≤ 72 ∧ j s ≤ 72 ∧
    k.fee s false false + k.fee s false true + (h (k.next s false false) + h (k.next s false true))
      ≤ 2 * (g + h s) ∧ ∀ x, k.fee s false x + j (k.next s false x) ≤ w + j s

private instance (k : Kernel Joint) (g w : Nat) (h j : Joint → Nat) : Decidable (TopTest k g w h j) := by
  unfold TopTest; infer_instance

private theorem budgets {g w : Nat} (h j : Joint → Nat)
    (check : TopTest (model b u d) g w h j) (s : Joint) :
    Nominal (model b u d) s 1 g ∧ Worst (model b u d) s 1 w := by
  have step : Upper (model b u d) g w h j := fun t _ => (check t.1 t.2).2.2
  have bounded (t : Joint) : h t ≤ 72 ∧ j t ≤ 72 :=
    ⟨(check t.1 t.2).1, (check t.1 t.2).2.1⟩
  refine ⟨⟨72, fun ds => ?_⟩, ⟨72, fun ds => ?_⟩⟩
  · rw [Nat.mul_one]; exact (upper_bound step bounded s ds).1
  · rw [Nat.mul_one]; exact (upper_bound step bounded s ds).2

theorem average_cert (b : Bool) (s : Joint) :
    Nominal (model b average Bool.not) s 1 16 ∧ Worst (model b average Bool.not) s 1 48 := by
  refine budgets (quad 16 16 48 0) (quad 0 0 0 0) ?_ s
  cases b <;> decide

theorem robust_cert (s : Joint) :
    Nominal (model true robust id) s 1 18 ∧ Worst (model true robust id) s 1 36 := by
  exact budgets (quad 0 12 0 12) (quad 0 12 0 12) (by decide) s

-- 최적성에는 한 시작점에서 가능한 것만 요구합니다. 반대 방향 하한은 모든 시작점에 적용됩니다.
def AvgOpt (u : Update) : Prop := ∃ d s, Nominal (model true u d) s 1 16
def RobOpt (u : Update) : Prop := ∃ d s, Worst (model true u d) s 1 36

theorem attained : AvgOpt average ∧ RobOpt robust :=
  ⟨⟨Bool.not, (false,false), (average_cert true _).1⟩, ⟨id, (false,false), (robust_cert _).2⟩⟩

private theorem avg_group (opt : AvgOpt u) : groupA u = true := by
  obtain ⟨e,t,hi⟩ := opt
  cases c : groupA u with
  | true => rfl
  | false =>
    have le := nominal_lower hi
    rw [Nat.mul_one] at le
    exact (by decide : ¬ (18 : Nat) ≤ 16) (Nat.le_trans ((certified u e true).1.2.2.2.1 c) le) |>.elim

/-- 평균 최적 압축기 위에서 디코더를 바꿔도 최악 평균은 5/3 이상입니다. -/
theorem avg_gap (opt : AvgOpt u) (hi : Worst (model true u d) s r a) : 40*r ≤ a :=
  Nat.le_trans (Nat.mul_le_mul_right _ ((certified u d true).1.2.2.1 (avg_group opt))) (worst_lower hi)

/-- 최악 최적 압축기 위에서 디코더를 바꿔도 명목 평균은 3/4 이상입니다. -/
theorem robust_gap (opt : RobOpt u) (hi : Nominal (model true u d) s r a) : 18*r ≤ a := by
  obtain ⟨e,t,cap⟩ := opt
  cases c : groupA u with
  | true =>
    have lo : 40 * 1 ≤ 36 :=
      Nat.le_trans (Nat.mul_le_mul_right _ ((certified u e true).1.2.2.1 c)) (worst_lower cap)
    exact ((by decide : ¬ (40 : Nat) * 1 ≤ 36) lo).elim
  | false =>
    exact Nat.le_trans (Nat.mul_le_mul_right _ ((certified u d true).1.2.2.2.1 c)) (nominal_lower hi)

theorem no_shared_update (u : Update) : ¬ (AvgOpt u ∧ RobOpt u) := by
  rintro ⟨opt, _, _, cap⟩
  exact (by decide : ¬ (40 : Nat) * 1 ≤ 36) (avg_gap opt cap)

/-- 평균 최적 출력까지 유지하면 할인 모형의 최악 평균은 2 이상입니다. -/
theorem fixed_output (avg : Nominal (model true u d) s 1 16)
    (hi : Worst (model true u d) s r a) : 48*r ≤ a := by
  have min := nominal_lower avg
  rw [Nat.mul_one] at min
  have eq := (certified u d true).1.2.2.2.2 min
  rw [← eq]
  exact worst_lower hi

/-- 할인을 없애면 모든 정책의 최악 평균 하한이 2입니다.
average_cert false가 한 정책으로 명목·최악 두 하한을 동시에 달성합니다. -/
theorem symmetric_min (hi : Worst (model false u d) s r a) : 48*r ≤ a :=
  worst_lower hi

end T2
