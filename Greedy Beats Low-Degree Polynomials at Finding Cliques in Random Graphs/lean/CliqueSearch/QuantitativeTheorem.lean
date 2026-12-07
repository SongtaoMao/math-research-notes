import CliqueSearch.BlockAmplification
import CliqueSearch.MainResult
import CliqueSearch.SearchThreshold

/-! The quantitative success probability and matching construction in Theorem 1.1. -/
namespace CliqueSearch
universe u

theorem paper_linear_lower_bound : LinearBound.{u} :=
  linear_bound_of_amplification amplified_count_bound

/-- Both assertions in the current manuscript, including the linear dependence
on the degree and on the error term in the probability bound. -/
theorem paper_theorem_1_1_strong : LinearBound.{u} ∧ UpperBound :=
  ⟨paper_linear_lower_bound, paper_upper_bound⟩

end CliqueSearch
