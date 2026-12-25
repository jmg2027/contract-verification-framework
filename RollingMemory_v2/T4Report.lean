import T4Result
import T4API
set_option autoImplicit false
namespace T4.Filter

/-- 선택한 정책의 안전성, 무한 지평 결과와 유리수 표기의 정수 대조. -/
theorem report :
    (∀ xs : List Event, run graph graph.start xs ∈ certificate.inv ∧
      ∀ x, graph.safe (run graph graph.start xs) x = true) ∧
    LongRun graph certificate ∧
    certificate.low = certificate.high ∧ certificate.worstLo = certificate.worstHi ∧
    certificate.low * 1860294661440 = 3812614826513 * graph.scale ∧
    certificate.worstHi * 4 = 21 * graph.scale ∧
    certificate.inv.length = 32 ∧ graph.letters.length = 8 ∧
    1000000 < 16^(16*4) * 6^16 := by
  have v := certify covers passed
  exact ⟨v.1,v.2,rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

end T4.Filter
