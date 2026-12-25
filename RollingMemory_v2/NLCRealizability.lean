import NLCWorlds
set_option autoImplicit false

/-!
네 가지 약한 가정의 독립적 삭제에 대한 정확한 실현 가능성 판정.
다른 관측, 명령, 외부 트랜잭션이 생기면 이 필요성 주장의 범위를 벗어난다.
-/
namespace NLC
variable {p : Policy} {f : Profile}

private theorem no_clean {o : Post} {t : Option Nat} {b : Bool}
    (h : ∀ k, o k ≠ .ackCleanFail) (k : Nat) :
    ¬ Permit (world p o t b) k := fun a => h k a.2.2

theorem clean_legal (p : Policy) (f : Profile) :
    Legal f (world p confirmed none true) :=
  ⟨explanation _ _ _ _,(fun _ _ _ _ _ a => nomatch a),
    fun _ => Or.inr ⟨0,clean_pulse rfl⟩,
    (fun _ _ _ _ _ a => nomatch a),fun _ => available_retry p confirmed⟩

theorem legal_old {o : Post} (h : ∀ k, o k ≠ .ackCleanFail)
    (p : Policy) (t : Nat) (b : Bool) (f : Profile) :
    Legal f (world p o (some t) b) := by
  refine ⟨explanation _ _ _ _,?_,fun _ => Or.inl ⟨t,rfl⟩,?_,fun _ => Or.inl ⟨t,rfl⟩⟩
  · intro _ k permit
    exact (no_clean h k permit).elim
  · intro _ k permit
    exact (no_clean h k permit).elim

theorem all_nonempty (p : Policy) (f : Profile) :
    ∃ v, Follows p v ∧ Legal f v ∧ Consistent v :=
  ⟨_,executed_by p confirmed none true,clean_legal p f,
    consistent_if_no_exec (fun _ h => nomatch h)⟩

theorem delayed_suffices (h : Full f) : Solves f (policy false) :=
  ⟨all_nonempty _ _,fun _ flow => quarantine flow,
    fun _ flow legal _ => sufficient h flow legal⟩

private theorem signal_forces (ok : Solves f p) :
    ∃ k, p (view confirmed (k+1)) = .issueSpawn := by
  obtain ⟨_,live⟩ := ok.2.2 _ (executed_by p confirmed none true) (clean_legal p f)
    (consistent_if_no_exec (fun _ h => nomatch h))
  exact retry_needed live

/-- EA1이 없으면 확정 미실행 통지가 이미 성공한 원 요청을 숨길 수 있다. -/
theorem needs_truth (ok : Solves f p) : f.ea1 = true := by
  cases e : f.ea1 with
  | true => rfl
  | false =>
    obtain ⟨k,r⟩ := signal_forces ok
    have legal : Legal f (world p confirmed (some 0) true) := by
      refine ⟨explanation _ _ _ _,?_,fun _ => Or.inl ⟨0,rfl⟩,?_,fun _ => Or.inl ⟨0,rfl⟩⟩
      · intro a; rw [e] at a; cases a
      · intro _ j _ i next a
        have zero : 0 = i := Option.some.inj a
        rw [← zero] at next
        exact Nat.not_succ_le_zero _ next
    have safe := (ok.2.2 _ (executed_by _ _ _ _) legal
      (consistent_if_no_exec (fun _ h => nomatch h))).1
    exact (prior_collision r safe).elim

/-- EA2가 없는 경우의 반증은 성공 통지까지 언젠가 도착하는 시험 1을 그대로 사용한다. -/
theorem needs_notice (ok : Solves f p) : f.ea2 = true := by
  cases e : f.ea2 with
  | true => rfl
  | false =>
    have legal : Legal f (world p quiet none true) := by
      refine ⟨explanation _ _ _ _,?_,?_,?_,fun _ => available_retry p quiet⟩
      · exact fun _ _ _ _ _ a => nomatch a
      · intro a; rw [e] at a; cases a
      · exact fun _ _ _ _ _ a => nomatch a
    have live := (ok.2.2 _ (executed_by _ _ _ _) legal
      (consistent_if_no_exec (fun _ h => nomatch h))).2
    apply False.elim
    apply test1_impossible
    refine ⟨p,live,?_⟩
    intro k
    have clean : ∀ j, lateAck k j ≠ .ackCleanFail := by
      intro j
      unfold lateAck
      split <;> decide
    exact (ok.2.2 _ (executed_by p (lateAck k) (some 0) true)
      (legal_old clean _ _ _ _) (consistent_if_no_fail clean)).1

/-- EA3가 없으면 첫 통지 직전의 0회가 참이더라도 재시도 이후 원 요청이 도착할 수 있다. -/
theorem needs_fence (ok : Solves f p) : f.ea3 = true := by
  cases e : f.ea3 with
  | true => rfl
  | false =>
    obtain ⟨k,r⟩ := signal_forces ok
    have legal : Legal f (world p confirmed (some (k+2)) true) := by
      refine ⟨explanation _ _ _ _,?_,fun _ => Or.inl ⟨k+2,rfl⟩,?_,fun _ => Or.inl ⟨k+2,rfl⟩⟩
      · intro _ j permit i lt a
        have eq := permit_unique permit (clean_pulse rfl)
        have hit : k+2 = i := Option.some.inj a
        rw [eq,← hit] at lt
        exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ lt)
      · intro a; rw [e] at a; cases a
    have safe := (ok.2.2 _ (executed_by _ _ _ _) legal
      (consistent_if_no_exec (fun _ h => nomatch h))).1
    exact (late_collision r safe).elim

theorem no_delivery (p : Policy) (o : Post) : ¬ Live (world p o none false) := by
  intro l
  obtain ⟨i,h⟩ := live_effect l
  rcases (emitted_world _ _ _ _ _).mp h with a | ⟨c,_⟩
  · cases a
  · cases i with
    | zero => cases c
    | succ _ => cases c.1

/-- EA4가 없으면 성공을 기다리는 동안 모든 재시도가 유실될 수 있다. -/
theorem needs_delivery (ok : Solves f p) : f.ea4 = true := by
  cases e : f.ea4 with
  | true => rfl
  | false =>
    have legal : Legal f (world p confirmed none false) := by
      refine ⟨explanation _ _ _ _,?_,fun _ => Or.inr ⟨0,clean_pulse rfl⟩,?_,?_⟩
      · exact fun _ _ _ _ _ a => nomatch a
      · exact fun _ _ _ _ _ a => nomatch a
      · intro a; rw [e] at a; cases a
    have live := (ok.2.2 _ (executed_by _ _ _ _) legal
      (consistent_if_no_exec (fun _ h => nomatch h))).2
    exact (no_delivery _ _ live).elim

theorem realizable_iff (f : Profile) : (∃ p, Solves f p) ↔ Full f := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨needs_truth h,needs_notice h,needs_fence h,needs_delivery h⟩
  · exact fun h => ⟨_,delayed_suffices h⟩

/-- 성공한 원 요청의 통지가 없고 최초 스텝 후 원 요청 효과가 오더라도
미실행 허용 신호가 없으면 안전과 진행은 양립한다. -/
theorem weaker_witness (f : Profile) (h : Full f) (k : Nat) :
    let u := world (policy false) quiet (some (k+1)) false
    let c := explanation (policy false) quiet (some (k+1)) false
    Follows (policy false) u ∧ Legal f u ∧ Consistent u ∧ Complete c ∧
      ¬ BothNotices c ∧ Safe u ∧ Live u ∧ emitted u (k+1) := by
  have flow := executed_by (policy false) quiet (some (k+1)) false
  have legal := legal_old (o := quiet) (fun _ e => nomatch e) (policy false) (k+1) false f
  have both := sufficient h flow legal
  refine ⟨flow,legal,consistent_if_no_exec (fun _ e => nomatch e),Or.inl ⟨k+1,rfl⟩,
    ?_,both.1,both.2,(emitted_world _ _ _ _ _).mpr (Or.inl rfl)⟩
  rintro (⟨_,j,_,notice⟩ | ⟨i,permit⟩)
  · cases j <;> cases notice
  · exact no_clean (o := quiet) (fun _ e => nomatch e) i permit

end NLC
