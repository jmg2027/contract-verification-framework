import FrontierBits

/-!
0은 기실행을 인정하는 명령이다. 과거 미실행 사건에서는 재시도 명령을 하나만 선택한다.
명령은 모두 유한 시간에 끝난다. 비용 5인 전용 경로 불일치도 생성 성공이다.
표에 들어 있는 명령의 주소가 저장 코드이며 같은 명령이 중복된 표도 허용한다.
-/
set_option autoImplicit false
namespace Retry

def RetryAction (a : Nat) : Prop := a = 1 ∨ ∃ i, a = tag i

/-- 어느 힌트가 들어와도 선택한 재시도 명령이 표에 들어 있다. -/
def Deploy (b : Nat) (table : List Nat) (pick : Hint → Nat) : Prop :=
  table.length ≤ 2^b ∧ 0 ∈ table ∧
  ∀ i, pick i ∈ table ∧ RetryAction (pick i)

def Achieves (b : Nat) (v : Hint → Nat) : Prop :=
  ∃ table pick, Deploy b table pick ∧ ∀ i, cost i (pick i) = v i

def extra (a : Nat) : Nat := if a = 0 then 0 else 1

/-- 두 종류의 과거 입력 모두 복구 뒤 누적 횟수가 1이다. -/
theorem exact_effect {b : Nat} {xs : List Nat} {p : Hint → Nat} (run : Deploy b xs p) :
    1 + extra 0 = 1 ∧ ∀ i, 0 + extra (p i) = 1 := by
  refine ⟨rfl, fun i => ?_⟩
  rcases (run.2.2 i).2 with h | ⟨j,h⟩
  · rw [h]; rfl
  · rw [h]; cases j <;> rfl

/-- 임의의 유효한 구현을 같은 비트 예산을 쓰는 메뉴로 압축할 수 있다. -/
theorem project {b : Nat} {v : Hint → Nat} (run : Achieves b v) :
    ∃ m, Fits b m ∧ ∀ i, best m i ≤ v i := by
  obtain ⟨xs, p, ⟨len, done, ok⟩, eq⟩ := run
  have h (i) := (offered_code xs (p i)).mpr (ok i)
  have valid : active (readTable xs) = true := by
    apply (active_iff _).mpr
    rcases h .a with ⟨g, _⟩ | ⟨j, yes, _⟩
    · exact Or.inl g
    · exact Or.inr ⟨j, yes⟩
  exact ⟨readTable xs, table_bound ⟨len, done, valid⟩, fun i => eq i ▸ best_lower (h i) i⟩

/-- 유한한 각 힌트별로 가장 싼 행동을 선택해 하나의 결정론적 인코더를 구성한다. -/
theorem implement {b : Nat} {m : Menu} (fits : Fits b m) : Achieves b (best m) := by
  obtain ⟨xs, valid, rfl⟩ := (realizable b m).mp fits
  obtain ⟨a,ha,ea⟩ := best_attained valid.2.2 .a
  obtain ⟨b',hb,eb⟩ := best_attained valid.2.2 .b
  obtain ⟨c,hc,ec⟩ := best_attained valid.2.2 .c
  obtain ⟨d,hd,ed⟩ := best_attained valid.2.2 .d
  obtain ⟨e,he,ee⟩ := best_attained valid.2.2 .e
  obtain ⟨f,hf,ef⟩ := best_attained valid.2.2 .f
  obtain ⟨g,hg,eg⟩ := best_attained valid.2.2 .g
  obtain ⟨h,hh,eh⟩ := best_attained valid.2.2 .h
  let choose : Hint → Nat := fun i => match i with
    | .a => a
    | .b => b'
    | .c => c
    | .d => d
    | .e => e
    | .f => f
    | .g => g
    | .h => h
  refine ⟨xs, choose, ⟨valid.1, valid.2.1, ?_⟩, ?_⟩
  · intro i
    apply (offered_code xs _).mp
    cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf | exact hg | exact hh
  · intro i
    cases i <;> first | exact ea | exact eb | exact ec | exact ed | exact ee | exact ef | exact eg | exact eh

theorem minimum_bits (b : Nat) : (∃ v, Achieves b v) ↔ 0 < b := by
  cases b with
  | zero =>
    constructor
    · rintro ⟨_, run⟩
      obtain ⟨m, fits, _⟩ := project run
      exact (zero_impossible m fits).elim
    · intro h; cases h
  | succ k =>
    exact ⟨fun _ => Nat.succ_pos k, fun _ => ⟨_, implement (winners_fit k).1⟩⟩

/-- 동시에 두 목적에 같은 구현을 쓰도록 요구하지 않는다. k+1은 총 비트 수다. -/
theorem optimal (k : Nat) :
    Achieves (k+1) (best (meanOpt k)) ∧ Achieves (k+1) (best (riskOpt k)) ∧
    ∀ v, Achieves (k+1) v →
      mean100 (best (meanOpt k)) ≤ mean100 v ∧ risk500 (best (riskOpt k)) ≤ risk500 v := by
  refine ⟨implement (winners_fit k).1, implement (winners_fit k).2, ?_⟩
  intro v run
  obtain ⟨m, fits, lower⟩ := project run
  obtain ⟨avg, worst⟩ := menu_optima k m fits
  exact ⟨Nat.le_trans avg (mean_mono lower), Nat.le_trans worst (risk_mono lower)⟩

theorem saturation (n : Nat) :
    mean100 (best (meanOpt (n+3))) = 100 ∧ risk500 (best (riskOpt (n+3))) = 500 := ⟨rfl,rfl⟩

/-- 평균의 100배, 최악 기대비용의 500배. 추가 1비트가 명목 최적 정책의
환경 변화 민감도를 높이는 구간이 존재한다. -/
theorem switch_at_three :
    mean100 (best (meanOpt 2)) < mean100 (best (meanOpt 1)) ∧
    risk500 (best (meanOpt 1)) < risk500 (best (meanOpt 2)) ∧
    risk500 (best (riskOpt 2)) < risk500 (best (riskOpt 1)) := by decide

end Retry
