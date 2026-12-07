import CliqueSearch.FiniteUpper
import CliqueSearch.UpperParameters

/-! # Deterministic clique search up to the logarithmic target -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace CliqueSearch

/-- The upper bound in Theorem 1.1, with the norm factor uniform in p and ε. -/
theorem paper_upper_bound : UpperBound := by
  obtain ⟨Γ,hΓ,construct⟩ := finite_upper_bound
  refine ⟨Γ,hΓ,?_⟩
  intro p hp h1 ε he he' s hs htar
  refine ⟨8,by norm_num,?_⟩
  filter_upwards [eventual_block_parameters hp h1 he he' s hs htar] with n h
  obtain ⟨B,m,q,hB,hBm,hsn,hsm,hr,hr',hBr,hq,hmom,hsize⟩ := h
  have hnum := retention_admissible p hsn (r:=1/Real.log n) (by linarith) hq hmom hsize
  obtain ⟨f,hD,hnorm,hprob⟩ := construct n B m (s n) p (1/Real.log n) q hB hBm hsn hsm
    hr hr' hBr (zero_le_one.trans hq) hmom hsize hnum
  exact ⟨f,hD,hnorm,by simpa only [mul_one_div] using hprob⟩

end CliqueSearch
