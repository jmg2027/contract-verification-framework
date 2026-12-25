import T4Bounds

/-! 외부 증명서 하나의 검사 결과를 모든 이력의 안전성과 무한 지평 경계로 옮긴다. -/
set_option autoImplicit false
namespace T4
variable {S X : Type} [DecidableEq S]

theorem certify {k : Graph S X} {c : Cert S X}
    (cover : ∀ x, x ∈ k.letters) (ok : verify k c = true) :
    (∀ xs : List X, run k k.start xs ∈ c.inv ∧ ∀ x, k.safe (run k k.start xs) x = true) ∧
    LongRun k c :=
  ⟨safety (sound cover ok),long_run (sound cover ok)⟩

end T4
