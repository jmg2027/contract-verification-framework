import T4Core

/-!
# 전이 한 행에서 모든 길이로

공통 분모로 만든 가중합 위에 잠재함수 부등식을 귀납한다. 최악 비용은
모든 경로에 대한 상한과 실제로 도달하는 사이클의 하한으로 나눠 증명한다.
-/
set_option autoImplicit false
namespace T4
variable {S X : Type} {k : Graph S X} {c : Cert S X}

private theorem dist (a b t : Nat) : (a+b)*t = a*t + b*t := by
  rw [Nat.mul_comm _ t, Nat.mul_add, Nat.mul_comm t a, Nat.mul_comm t b]

private theorem assoc (a b t : Nat) : a*b*t = a*(b*t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem flip (a d t : Nat) : a*(t*d) = d*a*t := by
  rw [← assoc, Nat.mul_comm _ d, ← assoc d]

private theorem mono (k : Graph S X) (s : S) {u v : X → Nat} (le : ∀ x, u x ≤ v x) :
    avg k s u ≤ avg k s v := by
  unfold avg
  induction k.letters with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (le x)) ih

private theorem addConst (k : Graph S X) (s : S) (u : X → Nat) (b : Nat)
    (row : tot k.letters (k.weight s) = k.den) :
    avg k s (fun x => u x + b) = avg k s u + k.den*b := by
  unfold avg
  rw [← row]
  induction k.letters with
  | nil => change 0 = 0 + 0*b; rw [Nat.zero_mul]
  | cons x tail ih =>
    rw [tot, ih, tot, tot, Nat.mul_add, dist, Nat.add_add_add_comm]

private theorem mulConst (k : Graph S X) (s : S) (u : X → Nat) (b : Nat) :
    avg k s (fun x => u x * b) = avg k s u * b := by
  unfold avg
  induction k.letters with
  | nil => change 0 = 0*b; rw [Nat.zero_mul]
  | cons x xs ih => rw [tot, ih, tot, dist, assoc]

private theorem accumulate (k : Graph S X) (s : S) (n g : Nat) (h : S → Nat)
    (row : tot k.letters (k.weight s) = k.den) :
    avg k s (fun x => k.cost s x * k.den^n + (n*g + h (k.next s x)) * k.den^n) =
      (avg k s (fun x => k.cost s x + h (k.next s x)) + k.den*(n*g)) * k.den^n := by
  rw [← addConst k s _ _ row, ← mulConst]
  have eq (x : X) :
      k.cost s x * k.den^n + (n*g + h (k.next s x))*k.den^n =
        (k.cost s x + h (k.next s x) + n*g)*k.den^n := by
    rw [← dist, Nat.add_comm (n*g), Nat.add_assoc]
  unfold avg
  induction k.letters with
  | nil => rfl
  | cons x xs ih => rw [tot,tot,ih]; exact congrArg (fun z => k.weight s x * z + _) (eq x)

private theorem grow (n g u d : Nat) :
    (n.succ*g + u)*d^n.succ = (d*(g+u) + d*(n*g))*d^n := by
  rw [Nat.pow_succ, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (n*g), flip, Nat.mul_add]

private theorem lowerSum (v : Checked k c) (s : S) (mem : s ∈ c.inv) (n : Nat) :
    (n*c.low + c.hLo s)*k.den^n ≤ mass k s n + c.bound*k.den^n := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one, mass, Nat.zero_add, Nat.mul_one]
    exact (v.localAvg s mem).2.1
  | succ n ih =>
    obtain ⟨row,_,_,_,lo,_⟩ := v.localAvg s mem
    rw [grow]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right lo _))
    rw [← accumulate k s _ _ _ row, mass, Nat.pow_succ, flip, assoc k.den c.bound,
      ← addConst k s _ _ row]
    apply mono
    intro x
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (ih _ (v.edges s mem x).2.1) _

private theorem upperSum (v : Checked k c) (s : S) (mem : s ∈ c.inv) (n : Nat) :
    mass k s n ≤ (n*c.high + c.hHi s)*k.den^n := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨row,_,_,_,_,hi⟩ := v.localAvg s mem
    rw [grow]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _))
    rw [← accumulate k s _ _ _ row, mass]
    exact mono k s (fun x => Nat.add_le_add_left (ih _ (v.edges s mem x).2.1) _)

/-- 실제 이력 뒤의 임의 길이 구간에서 두 경계와의 차이는 유계다.
    분모 scale × den^n으로 나누면 누적 기대비용에 관한 식이다. -/
theorem average (v : Checked k c) (past : List X) (n : Nat) :
    n*c.low*k.den^n ≤ mass k (run k k.start past) n + c.bound*k.den^n ∧
    mass k (run k k.start past) n ≤ (n*c.high + c.bound)*k.den^n := by
  have mem := (safety v past).1
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (lowerSum v _ mem n),
    Nat.le_trans (upperSum v _ mem n)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (v.localAvg _ mem).2.2.1 _))⟩


/-- 확률분포를 사용하지 않는 상한. 환경이 이전 상태를 보고 입력을 골라도 적용된다. -/
theorem worst_upper (v : Checked k c) (past xs : List X) :
    charge k (run k k.start past) xs ≤ xs.length*c.worstHi + c.bound := by
  have aux (s : S) (mem : s ∈ c.inv) : charge k s xs ≤ xs.length*c.worstHi + c.bias s := by
    induction xs generalizing s with
    | nil => exact Nat.zero_le _
    | cons x tail ih =>
      obtain ⟨_,next,le⟩ := v.edges s mem x
      rw [charge,List.length_cons,Nat.succ_mul,Nat.add_assoc]
      apply Nat.le_trans (Nat.add_le_add_left (ih _ next) _)
      rw [Nat.add_left_comm]
      exact Nat.add_le_add_left le _
  have mem := (safety v past).1
  exact Nat.le_trans (aux _ mem) (Nat.add_le_add_left (v.localAvg _ mem).2.2.2.1 _)

private theorem appendCharge (k : Graph S X) (s : S) (a b : List X) :
    charge k s (a ++ b) = charge k s a + charge k (run k s a) b := by
  induction a generalizing s with
  | nil => exact (Nat.zero_add _).symm
  | cons x tail ih =>
    change k.cost s x + charge k (k.next s x) (tail ++ b) =
      k.cost s x + charge k (k.next s x) tail + charge k (run k (k.next s x) tail) b
    rw [ih, Nat.add_assoc]

private theorem appendLen (a b : List X) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x tail ih =>
    rw [List.length_cons, Nat.succ_add]
    exact congrArg Nat.succ ih

private theorem splitLen {a n : Nat} (le : a ≤ n) : ∃ m, n = a + m := by
  induction le with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨m,e⟩ := ih
    exact ⟨m+1,congrArg Nat.succ e⟩

private theorem someWord (x : X) (n : Nat) : ∃ xs : List X, xs.length = n := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨x::xs,congrArg Nat.succ e⟩

private theorem repeatLoop (k : Graph S X) (z : S) (a : List X) (x : X) (w : Nat)
    (pos : 0 < a.length) (closed : run k z a = z) (hi : a.length*w ≤ charge k z a) (n : Nat) :
    ∃ xs : List X, xs.length = n ∧ n*w ≤ charge k z xs + a.length*w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : a.length ≤ n
    · obtain ⟨m,eq⟩ := splitLen le
      have small : m < n := eq.symm ▸ Nat.lt_add_of_pos_left pos
      obtain ⟨ys,len,lower⟩ := ih m small
      refine ⟨a ++ ys,(appendLen a ys).trans ((congrArg (a.length + ·) len).trans eq.symm),?_⟩
      rw [appendCharge, closed, Nat.add_assoc, eq, dist]
      exact Nat.add_le_add hi lower
    · obtain ⟨ys,len⟩ := someWord x n
      exact ⟨ys,len, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge le))
        (Nat.le_add_left _ _)⟩

/-- 초기 상태에서 접근할 수 있는 사이클로 모든 길이에 대해 하한을 달성하는
    입력열을 만든다. 진입 및 마지막 미완성 한 바퀴 비용만 오차로 둔다. -/
theorem worst_lower (v : Checked k c) (n : Nat) : ∃ xs : List X, xs.length = n ∧
    n*c.worstLo ≤ charge k k.start xs + (c.lead.length + c.cycle.length)*c.worstLo := by
  obtain ⟨pos,closed,hi⟩ := v.loop
  have witness : ∃ _ : X, True := by
    cases h : c.cycle with
    | nil => rw [h] at pos; cases pos
    | cons x _ => exact ⟨x,True.intro⟩
  obtain ⟨x,_⟩ := witness
  by_cases le : c.lead.length ≤ n
  · obtain ⟨m,eq⟩ := splitLen le
    obtain ⟨ys,len,h⟩ := repeatLoop k _ _ x _ pos closed hi m
    refine ⟨c.lead ++ ys,(appendLen _ ys).trans ((congrArg (c.lead.length + ·) len).trans eq.symm),?_⟩
    rw [appendCharge, eq, dist, dist, Nat.add_assoc (charge k k.start c.lead)]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [Nat.add_left_comm (charge k (run k k.start c.lead) ys)]
    exact Nat.add_le_add_left h _
  · obtain ⟨ys,len⟩ := someWord x n
    exact ⟨ys,len,Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_of_not_ge le) (Nat.le_add_right _ _))) (Nat.le_add_left _ _)⟩


/-- 장기 구간의 수렴 의미. 양수 r에 대해 충분히 큰 모든 n에서 요청당 산술평균 오차는
    1/(r×scale) 이하다. 아래는 나눗셈 없이 해당 부등식을 그대로 쓴 것이다.
    상하한이 같으면 그 값으로 수렴한다. -/
def LongRun (k : Graph S X) (c : Cert S X) : Prop :=
  ∀ r : Nat, 0 < r → ∃ N, 0 < N ∧ ∀ n, N ≤ n →
    (n*c.low*k.den^n)*r ≤ mass k k.start n*r + n*k.den^n ∧
    mass k k.start n*r ≤ (n*c.high*k.den^n)*r + n*k.den^n ∧
    (∀ xs : List X, xs.length = n → charge k k.start xs*r ≤ n*c.worstHi*r + n) ∧
    ∃ xs : List X, xs.length = n ∧ n*c.worstLo*r ≤ charge k k.start xs*r + n

theorem long_run (v : Checked k c) : LongRun k c := by
  intro r _
  let e := (c.lead.length + c.cycle.length)*c.worstLo
  refine ⟨(c.bound+e)*r+1, Nat.succ_pos _, ?_⟩
  intro n large
  have below := Nat.le_of_succ_le large
  have a := Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_add_right c.bound e)) below
  have b := Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_add_left e c.bound)) below
  have small : c.bound*k.den^n*r ≤ n*k.den^n := by
    rw [assoc, Nat.mul_comm _ r, ← assoc]
    exact Nat.mul_le_mul_right _ a
  obtain ⟨lo,hi⟩ := average v [] n
  obtain ⟨xs,len,edge⟩ := worst_lower v n
  refine ⟨?_,?_,?_,xs,len,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul_right r lo)
    rw [dist]
    exact Nat.add_le_add_left small _
  · apply Nat.le_trans (Nat.mul_le_mul_right r hi)
    rw [dist,dist]
    exact Nat.add_le_add_left small _
  · intro ys l
    apply Nat.le_trans (Nat.mul_le_mul_right r (worst_upper v [] ys))
    rw [l,dist]
    exact Nat.add_le_add_left a _
  · apply Nat.le_trans (Nat.mul_le_mul_right r edge)
    rw [dist]
    exact Nat.add_le_add_left b _

end T4
