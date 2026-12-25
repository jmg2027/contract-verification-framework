import StreamCore
import Amortize
import Slice

/-!
외부 계약은 요청 단위다. 각 요청의 초기 효과 횟수가 0 또는 1이고
이미 처리됐으면 확인만, 아니면 딱 한 번 실행한다. 두 작업 모두 경로를
하나 사용하며 1, 3, 5 단위 뒤에 성공한다. 다른 요청은 그 뒤 시작한다.
-/
set_option autoImplicit false
namespace Delay
variable {S : Type}

def total (done seen : Bool) := done.toNat + (!seen).toNat

theorem exact_iff (d y : Bool) : (total d y ≤ 1 ∧ 1 ≤ total d y) ↔ y = d := by
  cases d <;> cases y <;> decide

/-- 목록의 앞이 최신 사건이다. 직전 경로 신호는 증명용 환경 상태로만 사용된다. -/
def run (m : Machine S) : List (Bool × Bool) → S
  | [] => m.init
  | (d,x) :: h => m.step (run m h) d x

def last : List (Bool × Bool) → Bool
  | [] => false
  | (_,x) :: _ => x

def Correct (m : Machine S) :=
  ∀ h d x, m.status (m.step (run m h) d x) = d

theorem valid_correct {m : Machine S} (v : Valid m) : Correct m := fun _ => v _

theorem cost_range (p : Bool) (a : Route) : 1 ≤ cost p a ∧ cost p a ≤ 5 := by
  cases p <;> cases a <;> decide

/-- 임의 순서와 길이에서 각 요청은 누적 효과 1회, 비용은 1~5다. -/
theorem safety_progress {m : Machine S} (h : Correct m) (past : List (Bool × Bool)) (d x : Bool) :
    let s := m.step (run m past) d x
    total d (m.status s) = 1 ∧ 1 ≤ cost (last past) (m.read s) ∧
      cost (last past) (m.read s) ≤ 5 := by
  refine ⟨?_,cost_range _ _⟩
  have t := (exact_iff _ _).mpr (h past d x)
  exact Nat.le_antisymm t.1 t.2

/-- 모든 도달 상태에서 안전과 진행이 동시에 성립하면 기실행 신호를 복원해야 한다. -/
theorem compulsory (m : Machine S) :
    Correct m ↔ ∀ h d x,
    let y := m.status (m.step (run m h) d x)
    total d y ≤ 1 ∧ 1 ≤ total d y :=
  ⟨fun p h d x => (exact_iff _ _).mpr (p h d x),
   fun p h d x => (exact_iff _ _).mp (p h d x)⟩

-- 도달하지 않는 코드만 잘못 처리하는 구현도 하한 검사의 대상에 넣는다.
def normalize (m : Machine S) : Machine S :=
  { m with step := fun s d x =>
    if m.status (m.step s d x) = d then m.step s d x else m.step m.init d x }

theorem normalize_valid {m : Machine S} (h : Correct m) : Valid (normalize m) := by
  intro s d x
  change m.status (if m.status (m.step s d x) = d then m.step s d x else m.step m.init d x) = d
  split
  · assumption
  · exact h [] d x

theorem normalize_step {m : Machine S} (h : Correct m) (past : List (Bool × Bool)) (d x : Bool) :
    (normalize m).step (run m past) d x = m.step (run m past) d x :=
  if_pos (h past d x)

theorem normalize_run {m : Machine S} (h : Correct m) (past : List (Bool × Bool)) :
    run (normalize m) past = run m past := by
  induction past with
  | nil => rfl
  | cons a past ih =>
    obtain ⟨d,x⟩ := a
    rw [run,run,ih,normalize_step h]

def kernel (m : Machine S) : Kernel (S × Bool) where
  next s d x := (m.step s.1 d x,x)
  fee s d x := 3 * cost s.2 (m.read (m.step s.1 d x))

def start (m : Machine S) (h : List (Bool × Bool)) := (run m h,last h)

/-- 임의의 실제 이력 뒤, 모든 유한 구간에 공통으로 적용되는 비용 상한.
g/(3r), w/(3r)는 각각 명목·최악의 요청당 장기 비용 상한이다. -/
def Budget (m : Machine S) (r g w : Nat) : Prop :=
  ∃ C : Nat, ∀ h ds,
    mass (kernel m) (start m h) ds * r ≤ (ds.length*g + C) * 2^ds.length ∧
    peak (kernel m) (start m h) ds * r ≤ ds.length*w + C

theorem normalized_cost {m : Machine S} (ok : Correct m) (h : List (Bool × Bool))
    (ds : List Bool) :
    mass (kernel (normalize m)) (start (normalize m) h) ds =
      mass (kernel m) (start m h) ds ∧
    peak (kernel (normalize m)) (start (normalize m) h) ds =
      peak (kernel m) (start m h) ds := by
  induction ds generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    have e (x) : (kernel (normalize m)).fee (start (normalize m) h) d x =
        (kernel m).fee (start m h) d x := by
      change 3 * cost (last h) (m.read (run (normalize m) ((d,x)::h))) =
        3 * cost (last h) (m.read (run m ((d,x)::h)))
      rw [normalize_run ok]
    have child (x) :
        mass (kernel (normalize m)) ((kernel (normalize m)).next (start (normalize m) h) d x) ds =
          mass (kernel m) ((kernel m).next (start m h) d x) ds ∧
        peak (kernel (normalize m)) ((kernel (normalize m)).next (start (normalize m) h) d x) ds =
          peak (kernel m) ((kernel m).next (start m h) d x) ds := ih ((d,x)::h)
    constructor
    · rw [mass,mass,e,e,(child false).1,(child true).1]
    · rw [peak,peak,e,e,(child false).2,(child true).2]

theorem normalize_budget {m : Machine S} (ok : Correct m) {r g w : Nat}
    (cap : Budget m r g w) : Budget (normalize m) r g w := by
  obtain ⟨C,b⟩ := cap
  refine ⟨C,fun h ds => ?_⟩
  obtain ⟨me,pe⟩ := normalized_cost ok h ds
  rw [me,pe]
  exact b h ds

def single : Machine Bool := ⟨false, fun _ d _ => d, id, fun _ => .general⟩

def tiny (p : Tiny) : Machine (Bool × Bool) :=
  ⟨(false,false),fun s d x => (d,p.next s.2 x),Prod.fst,fun s => p.read s.2⟩

def shift : Machine (Bool × Bool × Bool) :=
  ⟨(false,false,false),fun s d x => (d,s.2.2,x),Prod.fst,
    fun s => if s.2.1 then .one else .zero⟩

theorem shift_exact (h : List (Bool × Bool)) (d x : Bool) :
    cost (last h) (shift.read (shift.step (run shift h) d x)) = 1 := by
  have last_eq : (run shift h).2.2 = last h := by
    cases h with
    | nil => rfl
    | cons a _ => cases a; rfl
  change cost (last h) (if (run shift h).2.2 then .one else .zero) = 1
  rw [last_eq]
  cases last h <;> rfl

theorem one_fits : Fits (S := Bool) 1 :=
  ⟨[false,true],by decide,by intro s; cases s <;> first | exact .head _ | exact .tail _ (.head _)⟩

theorem two_fits : Fits (S := Bool × Bool) 2 := by
  refine ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,?_⟩
  rintro ⟨i,j⟩
  cases i <;> cases j
  all_goals repeat first | exact .head _ | apply List.Mem.tail

theorem three_fit (n : Nat) : Fits (S := Bool × Bool × Bool) (n+3) := by
  refine ⟨[(false,false,false),(false,false,true),(false,true,false),(false,true,true),
           (true,false,false),(true,false,true),(true,true,false),(true,true,true)],?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 3 n)
  · rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k
    all_goals repeat first | exact .head _ | apply List.Mem.tail

theorem min_bits (b : Nat) :
    (∃ (T : Type) (m : Machine T), Fits (S := T) b ∧ Correct m) ↔ 0 < b := by
  cases b with
  | zero =>
    constructor
    · rintro ⟨T,m,f,c⟩
      exact (no_zero (normalize_valid c) f).elim
    · intro h; cases h
  | succ n =>
    refine ⟨fun _ => Nat.succ_pos _, fun _ => ⟨Bool,single,?_,valid_correct (fun _ _ _ => rfl)⟩⟩
    obtain ⟨xs,h,all⟩ := one_fits
    exact ⟨xs,Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.succ_pos n)),all⟩

end Delay
