import T1Local

/-!
무리수 확률도 다루기 위해 실수 구현 대신 비음수 스칼라와 유한 기댓값의 법칙을
명시적인 매개변수로 둔다. 같은 추출을 두 번 쓸 때는 독립인 새 표본을 뜻한다.
어떤 정책의 최적성도 이 인터페이스에서 가정하지 않는다.
-/
set_option autoImplicit false
namespace RandomMoore

class Values (R : Type) extends Add R, LE R where
  num : Nat → R
  nadd (m n : Nat) : num (m+n) = num m + num n
  nle {m n : Nat} : m ≤ n → num m ≤ num n
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  addLe {a b c d : R} : a ≤ b → c ≤ d → a+c ≤ b+d
  twice {a b : R} : a+a ≤ b+b → a ≤ b
  triple {a b : R} : a+a+a ≤ b+b+b → a ≤ b
  swap4 (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d)
  comm (a b : R) : a+b = b+a
  assoc (a b c : R) : a+b+c = a+(b+c)
  zero (x : R) : x + num 0 = x
  nonneg (x : R) : num 0 ≤ x

open Values
variable {I R : Type} [Values R]

structure Law (I R : Type) [Values R] where
  E : (I → R) → R
  fix (a : R) : E (fun _ => a) = a
  lin (f g : I → R) : E (fun i => f i + g i) = E f + E g
  mono {f g : I → R} : (∀ i, f i ≤ g i) → E f ≤ E g
  eq {f g : I → R} : (∀ i, f i = g i) → E f = E g
  swap (f : I → I → R) : E (fun i => E (f i)) = E (fun j => E (fun i => f i j))

namespace Law
variable (p : Law I R)

def cube (f : I → I → I → Nat) :=
  p.E fun a => p.E fun b => p.E fun c => num (f a b c)

theorem cubeAdd (f g : I → I → I → Nat) :
    p.cube (fun a b c => f a b c + g a b c) = p.cube f + p.cube g := by
  unfold cube
  rw [← p.lin]
  apply p.eq; intro a
  rw [← p.lin]
  apply p.eq; intro b
  rw [← p.lin]
  exact p.eq (fun c => nadd _ _)

private theorem flip12 (f : I → I → I → Nat) :
    p.cube (fun a b c => f b a c) = p.cube f :=
  (p.swap fun a b => p.E fun c => num (f a b c)).symm

private theorem flip23 (f : I → I → I → Nat) :
    p.cube (fun a b c => f a c b) = p.cube f :=
  p.eq fun a => (p.swap fun b c => num (f a b c)).symm

def pair3 (f : I → I → I → Nat) (a b c : I) := f a b c + f a c b

private theorem pairMean (f : I → I → I → Nat) :
    p.cube (pair3 f) = p.cube f + p.cube f := by
  unfold pair3
  rw [p.cubeAdd f (fun a b c => f a c b),p.flip23]

def sum3 (f : I → I → I → Nat) (a b c : I) :=
  pair3 f a b c + pair3 f b a c + pair3 f c a b

private theorem threeMean (f : I → I → I → Nat) :
    p.cube (sum3 f) = (p.cube f + p.cube f) + (p.cube f + p.cube f) +
      (p.cube f + p.cube f) := by
  let q := pair3 f
  have x := p.flip12 q
  have y := p.flip23 (fun a b c => q b a c)
  have z : p.cube q = p.cube f + p.cube f := p.pairMean f
  unfold sum3
  rw [p.cubeAdd (fun a b c => q a b c + q b a c) (fun a b c => q c a b),
      p.cubeAdd q (fun a b c => q b a c),y,x,z]

private def four (f : I → I → I → I → Nat) :=
  p.E fun a => p.E fun b => p.E fun c => p.E fun d => num (f a b c d)

private theorem fourAdd (f g : I → I → I → I → Nat) :
    p.four (fun a b c d => f a b c d + g a b c d) = p.four f + p.four g := by
  unfold four
  rw [← p.lin]
  exact p.eq (fun i => p.cubeAdd (f i) (g i))

def sum4 (f : I → I → I → Nat) (a b c d : I) :=
  f a b c + f a b d + f a c d + f b c d

private theorem fourMean (f : I → I → I → Nat) :
    p.four (sum4 f) = p.cube f + p.cube f + p.cube f + p.cube f := by
  have a : p.four (fun i j k _ => f i j k) = p.cube f :=
    p.eq fun _ => p.eq fun _ => p.eq fun _ => p.fix _
  have b : p.four (fun i j _ l => f i j l) = p.cube f :=
    p.eq fun _ => p.eq fun _ => p.fix _
  have c : p.four (fun i _ k l => f i k l) = p.cube f :=
    p.eq fun _ => p.fix _
  have d : p.four (fun _ j k l => f j k l) = p.cube f := p.fix _
  unfold sum4
  rw [p.fourAdd (fun i j k l => f i j k + f i j l + f i k l) (fun _ j k l => f j k l),
      p.fourAdd (fun i j k l => f i j k + f i j l) (fun i _ k l => f i k l),
      p.fourAdd (fun i j k _ => f i j k) (fun i j _ l => f i j l),a,b,c,d]

theorem symmetrize (f g : I → I → I → Nat)
    (loc : ∀ i j k l, sum4 (sum3 f) i j k l ≤ sum4 (sum3 g) i j k l) :
    p.cube f ≤ p.cube g := by
  have h : p.four (sum4 (sum3 f)) ≤ p.four (sum4 (sum3 g)) :=
    p.mono fun i => p.mono fun j => p.mono fun k => p.mono fun l => nle (loc i j k l)
  rw [p.fourMean,p.fourMean,assoc _ (p.cube (sum3 f)) _,assoc _ (p.cube (sum3 g)) _,p.threeMean,p.threeMean] at h
  exact twice (triple (twice (twice h)))

end Law
end RandomMoore
