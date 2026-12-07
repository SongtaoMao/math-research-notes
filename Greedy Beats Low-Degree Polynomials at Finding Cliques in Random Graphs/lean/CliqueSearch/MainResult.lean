import CliqueSearch.SeedAveraging
import CliqueSearch.FixedScale
import CliqueSearch.GraphCubic
import CliqueSearch.UpperBound

/-! Summing the dyadic estimates and averaging over the seed gives the preliminary cube-root bound. The amplified result is exported by CliqueSearch.QuantitativeTheorem. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
universe u
namespace CliqueSearch

private theorem deterministic_cover {n s : ℕ} (hs : 0 < s) (p : unitInterval)
    (f : Score n) (τ : ℝ) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | success G (f G) s τ} ≤
    ∑ j ∈ Finset.range (n+1), (SimpleGraph.binomialRandom (Fin n) p).real
      {G | success G (f G) s τ ∧ 2^j*s ≤ (rounded G (f G)).card ∧
        (rounded G (f G)).card < 2*(2^j*s)} := by
  classical
  let : MeasurableSingletonClass (Graph n) := ⟨fun G => by simp⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have unit_law (A : Set (Graph n × Unit)) :
      (jointLaw n p (Measure.dirac ())).real A = μ.real ((fun G => (G,())) ⁻¹' A) := by
    simp only [jointLaw, measureReal_def, Measure.prod_dirac, μ]
    have hmeas : Measurable (fun G : Graph n => (G, ())) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hmeas A.toFinite.measurableSet]
  have h := success_le_sum_scale hs p (Measure.dirac ()) (deterministic f) τ
  simp only [successProb, unit_law] at h
  simpa [scaleEvent,deterministic,Set.preimage, pow_succ, Nat.mul_comm, Nat.mul_assoc,
    Nat.mul_left_comm] using h

theorem fixed_polynomial_lower_bound : FixedLowerBound := by
  intro p hp h1 τ hτ hτ'
  obtain ⟨b,hb,hb',hc⟩ := threshold_of_tolerance hτ hτ'
  obtain ⟨C,hC,cubic⟩ := fixed_seed_cubic p hp h1 b hb
  let T := C*5^(1/3:ℝ)/(1-τ/(4*(1-b)^2))
  have hT : 0 < T := div_pos (mul_pos hC (by positivity)) hc
  have hconst : 0 < dyadicConstant := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  refine ⟨T*dyadicConstant,mul_pos hT hconst,?_⟩
  intro n s D hs _ f hf
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let E := ∫ G, energy (f G) ∂μ
  let A := (D:ℝ)*E/(s:ℝ)
  let mass := fun j => μ.real {G | success G (f G) s τ ∧ 2^j*s ≤ (rounded G (f G)).card ∧
      (rounded G (f G)).card < 2*(2^j*s)}
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hE : 0 ≤ E := integral_nonneg fun _ => energy_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hscale (j : ℕ) : mass j ≤ T*((A*s)^(1/3:ℝ)/((2:ℝ)^j*s) + ((2:ℝ)^j*s)^(-(1/3):ℝ)) := by
    have hk : s ≤ 2^j*s := Nat.le_mul_of_pos_left _ (by positivity)
    have H := fixed_scale_mass_le p hp h1 hτ hb' hc hC.le cubic hs hk f hf
    have heq : A*s = (D:ℝ)*E := by dsimp [A]; field_simp
    rw [heq]
    simpa [mass, T, E, μ, Nat.cast_mul, Nat.cast_pow] using H
  have h := lower_of_dyadic_bounds (n+1) mass _ A (s:ℝ) T hs' hA hT.le
    (deterministic_cover hs p f τ) (fun j _ => hscale j)
  have heq : A/(s:ℝ)^2 = (D:ℝ)/(s:ℝ)^3*E := by dsimp [A]; field_simp
  rw [heq] at h
  exact h

theorem paper_lower_bound : LowerBound.{u} :=
  lowerBound_of_fixedLowerBound fixed_polynomial_lower_bound

/-- The cube-root lower bound and deterministic upper bound, retained for earlier callers. -/
theorem paper_theorem_1_1 : PaperTheorem11.{u} := ⟨paper_lower_bound, paper_upper_bound⟩

end CliqueSearch
