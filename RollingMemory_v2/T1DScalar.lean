import T1Horizon

/-!
# 비음수 이진 유리수의 구체적 모형

값은 n / 2^e이다. 지수가 양수면 분자를 홀수로 정규화한다.
몫 타입이나 실수 공리를 사용하지 않고 공통 분모에서 자연수 계산으로 옮긴다.
-/
set_option autoImplicit false
namespace RandomMoore

structure Dyadic where
  n : Nat
  e : Nat
  odd : 0 < e → ∀ k : Nat, n ≠ k+k

namespace Dyadic

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

private theorem powers (m n : Nat) : 2^(m+n) = 2^m*2^n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih =>
    change 2^((m+n)+1) = _
    rw [Nat.pow_succ 2 (m+n),ih,assoc,Nat.pow_succ 2 n]

def den (x : Dyadic) := 2^x.e
private theorem positive (x : Dyadic) : 0 < den x := Nat.pow_pos (by decide)

def whole (a : Nat) : Dyadic := ⟨a,0,fun h => nomatch h⟩

private def splitNat (a : Nat) : {k : Nat // a = k+k ∨ a = k+k+1} := by
  induction a with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ a ih =>
    obtain ⟨k,eq⟩ := ih
    by_cases h : a = k+k
    · exact ⟨k,Or.inr (congrArg Nat.succ h)⟩
    · refine ⟨k+1,Or.inl ?_⟩
      rw [eq.resolve_left h]
      exact (Nat.succ_add k (k+1)).symm

private theorem uneven (k a : Nat) : k+k+1 ≠ a+a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => intro h; cases h
    | succ a =>
      intro h
      rw [Nat.succ_add] at h
      exact Nat.noConfusion (Nat.succ.inj h)
  | succ k ih =>
    cases a with
    | zero => intro h; cases h
    | succ a =>
      intro h
      rw [Nat.succ_add k (k+1), Nat.succ_add a (a+1)] at h
      exact ih a (Nat.succ.inj (Nat.succ.inj h))

/-- x를 분모 d, 분자 a로 나타낼 수 있다. -/
private def Rep (x : Dyadic) (a d : Nat) := 0 < d ∧ d*x.n = x.den*a

private def reduce (a e : Nat) : {x : Dyadic // Rep x a (2^e)} := by
  induction e generalizing a with
  | zero => exact ⟨whole a,by decide,rfl⟩
  | succ e ih =>
    obtain ⟨k,eq⟩ := splitNat a
    by_cases even : a = k+k
    · obtain ⟨x,_,r⟩ := ih k
      refine ⟨x,Nat.pow_pos (by decide),?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2^e), assoc, r, even, Nat.mul_add, Nat.two_mul]
    · refine ⟨⟨a,e+1,?_⟩,Nat.pow_pos (by decide),rfl⟩
      intro _ t h
      exact uneven k t ((eq.resolve_left even).symm.trans h)

private theorem separate (x y : Dyadic) (eq : x.den*y.n = y.den*x.n) :
    x.e ≤ y.e := by
  apply Nat.le_of_not_gt
  intro lt
  have diff {a b : Nat} (le : a ≤ b) : ∃ k, b = a+k := by
    induction le with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,p⟩ := ih
      exact ⟨k+1,congrArg Nat.succ p⟩
  obtain ⟨k,exp⟩ := diff lt
  unfold den at eq
  rw [exp,powers,Nat.pow_succ 2 y.e,assoc,assoc] at eq
  have h := Nat.eq_of_mul_eq_mul_left (positive y) eq
  rw [Nat.two_mul] at h
  exact x.odd (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) _ h.symm

private theorem unique (x y : Dyadic) (eq : y.den*x.n = x.den*y.n) : x = y := by
  have exp := Nat.le_antisymm (separate x y eq.symm) (separate y x eq)
  unfold den at eq
  rw [exp] at eq
  have num := Nat.eq_of_mul_eq_mul_left (positive y) eq
  cases x; cases y
  cases exp; cases num
  rfl

private def le (x y : Dyadic) := y.den*x.n ≤ x.den*y.n

private def plus (x y : Dyadic) := (reduce (y.den*x.n + x.den*y.n) (x.e+y.e)).val

private def halve (x : Dyadic) := (reduce x.n (x.e+1)).val

variable {x y z : Dyadic} {d a b c : Nat}

private theorem enlarge (h : Rep x a d) (k : Nat) (pos : 0 < k) : Rep x (k*a) (k*d) := by
  refine ⟨Nat.mul_pos pos h.1,?_⟩
  rw [assoc,h.2,swap k x.den]

private theorem selfRep (t : Dyadic) : Rep t t.n t.den := ⟨positive _,rfl⟩

private theorem wholeRep (a d : Nat) (pos : 0 < d) : Rep (whole a) (d*a) d := by
  refine ⟨pos,?_⟩
  exact (Nat.one_mul _).symm

private theorem pair (x y : Dyadic) : ∃ d a b, Rep x a d ∧ Rep y b d := by
  refine ⟨y.den*x.den,_,x.den*y.n,enlarge (selfRep x) _ (positive y),?_⟩
  rw [Nat.mul_comm y.den x.den]
  exact enlarge (selfRep y) _ (positive x)

private theorem three (x y z : Dyadic) : ∃ d a b c, Rep x a d ∧ Rep y b d ∧ Rep z c d := by
  obtain ⟨d,a,b,h,k⟩ := pair x y
  refine ⟨z.den*d,_,_,d*z.n,enlarge h _ (positive z),enlarge k _ (positive z),?_⟩
  rw [Nat.mul_comm z.den d]
  exact enlarge (selfRep z) _ h.1

private theorem comparison (h : Rep x a d) (k : Rep y b d) : le x y ↔ a ≤ b := by
  have reduceLe {m u v : Nat} (p : 0 < m) : m*u ≤ m*v ↔ u ≤ v :=
    ⟨fun l => Nat.le_of_mul_le_mul_left l p, Nat.mul_le_mul_left m⟩
  unfold le
  apply Iff.trans (reduceLe h.1).symm
  rw [swap d y.den,swap d x.den,h.2,k.2,← assoc,← assoc,Nat.mul_comm y.den x.den]
  exact reduceLe (Nat.mul_pos (positive x) (positive y))

private theorem same (h : Rep x a d) (k : Rep y a d) : x = y :=
  unique x y (Nat.le_antisymm ((comparison h k).mpr (Nat.le_refl _))
    ((comparison k h).mpr (Nat.le_refl _)))

private theorem together (h : Rep x a d) (k : Rep y b d) : Rep (plus x y) (a+b) d := by
  have p : Rep (plus x y) (y.den*x.n + x.den*y.n) (x.den*y.den) := by
    unfold den
    rw [← powers]
    exact (reduce _ _).property
  refine ⟨h.1,Nat.eq_of_mul_eq_mul_left p.1 ?_⟩
  rw [swap _ d, p.2, swap d (plus x y).den, swap (x.den*y.den) (plus x y).den]
  apply congrArg ((plus x y).den * ·)
  rw [Nat.mul_add,swap d y.den,swap d x.den,h.2,k.2,Nat.mul_add,← assoc,← assoc,
      Nat.mul_comm y.den x.den]


private theorem rawTrans (l : le x y) (r : le y z) : le x z := by
  obtain ⟨_,_,_,_,p,q,t⟩ := three x y z
  exact (comparison p t).mpr (Nat.le_trans ((comparison p q).mp l) ((comparison q t).mp r))

private theorem rawMono (l : le x y) (t : Dyadic) : le (plus x t) (plus y t) := by
  obtain ⟨_,_,_,_,p,q,r⟩ := three x y t
  exact (comparison (together p r) (together q r)).mpr
    (Nat.add_le_add_right ((comparison p q).mp l) _)

private theorem rawComm (x y : Dyadic) : plus x y = plus y x := by
  obtain ⟨d,a,b,p,q⟩ := pair x y
  have h := together q p
  rw [Nat.add_comm] at h
  exact same (together p q) h

private theorem rawAssoc (x y z : Dyadic) : plus (plus x y) z = plus x (plus y z) := by
  obtain ⟨_,_,_,_,p,q,r⟩ := three x y z
  have h := together (together p q) r
  rw [Nat.add_assoc] at h
  exact same h (together p (together q r))

private theorem embedding (a : Nat) : Rep (whole a) a 1 := by
  have h := wholeRep a 1 (by decide)
  rw [Nat.one_mul] at h
  exact h

private theorem oneZero (d : Nat) (p : 0 < d) : Rep (whole 0) 0 d := wholeRep 0 d p

instance values : Values Dyadic where
  add := plus
  le := le
  num := whole
  nadd m n := same (embedding _) (together (embedding m) (embedding n))
  nle := fun h => (comparison (embedding _) (embedding _)).mpr h
  refl _ := Nat.le_refl _
  trans := rawTrans
  addLe := by
    intro a b c d l r
    change le (plus a c) (plus b d)
    apply rawTrans (rawMono l _)
    rw [rawComm b c,rawComm b d]
    exact rawMono r _
  twice := by
    intro a b h
    obtain ⟨_,_,_,p,q⟩ := pair a b
    have t := (comparison (together p p) (together q q)).mp h
    rw [← Nat.two_mul,← Nat.two_mul] at t
    exact (comparison p q).mpr (Nat.le_of_mul_le_mul_left t (by decide))
  triple := by
    intro a b h
    obtain ⟨_,_,_,p,q⟩ := pair a b
    have t := (comparison (together (together p p) p) (together (together q q) q)).mp h
    have tri (z : Nat) : z+z+z = 3*z := by rw [Nat.succ_mul 2, Nat.two_mul]
    rw [tri,tri] at t
    exact (comparison p q).mpr (Nat.le_of_mul_le_mul_left t (by decide))
  comm := rawComm
  assoc := rawAssoc
  swap4 := by
    intro a b c d
    change plus (plus a b) (plus c d) = plus (plus a c) (plus b d)
    rw [rawAssoc a b,← rawAssoc b, rawComm b c, rawAssoc c b, rawAssoc a c]
  zero x := same (together (selfRep x) (oneZero _ (positive x))) (selfRep x)
  nonneg x := (comparison (oneZero _ (positive x)) (selfRep x)).mpr (Nat.zero_le _)

open Values

theorem reflect {a b : Nat} (h : (num a : Dyadic) ≤ num b) : a ≤ b :=
  (comparison (embedding _) (embedding _)).mp h

private theorem repCopies (h : Rep x a d) (n : Nat) : Rep (copies x n) (n*a) d := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact oneZero _ h.1
  | succ n ih => rw [Nat.succ_mul]; exact together ih h

private theorem anti {a b : Dyadic} (h : a ≤ b) (t : b ≤ a) : a = b :=
  unique a b (Nat.le_antisymm h t)

instance size : Size Dyadic where
  half := halve
  double x := by
    have h : Rep (halve x) x.n (2*x.den) := by
      unfold den
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact (reduce _ _).property
    have k := enlarge (selfRep x) 2 (by decide)
    rw [Nat.two_mul x.n] at k
    exact same (together h h) k
  cancel := fun h => anti (twice (h ▸ Values.refl _)) (twice (h ▸ Values.refl _))
  antisymm := anti
  pos := fun h => (by decide : ¬1 ≤ 0) (reflect h)
  total x y := Nat.le_total (y.den*x.n) (x.den*y.n)
  arch := by
    intro x notZero y
    obtain ⟨d,a,b,p,q⟩ := pair x y
    have positiveA : 0 < a := Nat.lt_of_not_ge
      (fun h => notZero ((comparison p (oneZero _ p.1)).mpr h))
    refine ⟨b,(comparison q (repCopies p b)).mpr ?_⟩
    have h := Nat.mul_le_mul_left b positiveA
    rw [Nat.mul_one] at h
    exact h


theorem cancel_right {u v k : Dyadic} (l : u+k ≤ v+k) : u ≤ v := by
  obtain ⟨d,i,j,t,p,q,r⟩ := three u v k
  have sum := (comparison (together p r) (together q r)).mp l
  rw [Nat.add_comm i t,Nat.add_comm j t] at sum
  have sub {m a b : Nat} (h : m+a ≤ m+b) : a ≤ b := by
    induction m with
    | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
    | succ m ih =>
      rw [Nat.succ_add,Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)
  exact (comparison p q).mpr (sub sum)

end Dyadic
end RandomMoore
