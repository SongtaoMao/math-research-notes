import CliqueSearch.Model
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! Randomization at unit norm budget: the last part of the norm-budget theorem. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CliqueSearch

private local instance graphSingletons (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using
      SimpleGraph.measurable_edgeSet (MeasurableSet.singleton G.edgeSet)

/-- Use the deterministic score on heads and the zero vector on tails. -/
def thinnedScore {n : ℕ} (f : Score n) : RandomScore n Bool :=
  fun G coin => if coin then f G else 0

theorem thinnedScore_degree {n D : ℕ} {f : Score n} (hf : HasDegree D f) :
    HasSeedDegree D (thinnedScore f) := by
  intro coin
  cases coin with
  | true => exact hf
  | false =>
    intro i
    exact ⟨0, by simp, by simp [thinnedScore]⟩

theorem thinnedScore_measurable {n : ℕ} (f : Score n) :
    ScoreMeasurable (thinnedScore f) := fun _ => .of_discrete

private theorem zero_fails {n s : ℕ} (hs : 0 < s) (G : Graph n) (τ : ℝ) :
    ¬success G 0 s τ := by
  intro h
  have hsize := h.1
  norm_num [rounded, high] at hsize
  omega

theorem thinnedScore_success {n s : ℕ} (hs : 0 < s) (p a : unitInterval)
    (f : Score n) (τ : ℝ) :
    successProb p (bernoulliMeasure true false a) (thinnedScore f) s τ =
      (a : ℝ) * successProb p (Measure.dirac ()) (deterministic f) s τ := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A := {G : Graph n | success G (f G) s τ}
  have event : {x : Graph n × Bool | success x.1 (thinnedScore f x.1 x.2) s τ} =
      A ×ˢ ({true} : Set Bool) := by
    ext ⟨G,c⟩
    cases c <;> simp [A,thinnedScore,zero_fails hs]
  unfold successProb jointLaw
  rw [event, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [measureReal_def, Measure.prod_dirac, Measure.map_apply .of_discrete .of_discrete]
  simp [deterministic, Set.preimage, A, mul_comm]

theorem thinnedScore_energy {n : ℕ} (p a : unitInterval) (f : Score n) :
    meanEnergy p (bernoulliMeasure true false a) (thinnedScore f) =
      ENNReal.ofReal (a : ℝ) * meanEnergy p (Measure.dirac ()) (deterministic f) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let h := fun (G : Graph n) => ENNReal.ofReal (energy (f G))
  have point (G : Graph n) :
      (∫⁻ c, ENNReal.ofReal (energy (thinnedScore f G c)) ∂bernoulliMeasure true false a) =
        ENNReal.ofReal (a : ℝ) * h G := by
    simp [bernoulliMeasure_def,lintegral_add_measure,lintegral_smul_measure,
      thinnedScore,h,energy, ENNReal.ofReal_eq_coe_nnreal a.2.1]
    rfl
  unfold meanEnergy jointLaw
  rw [lintegral_prod _ (by exact Measurable.of_discrete.aemeasurable)]
  simp_rw [point]
  rw [lintegral_const_mul _ .of_discrete, Measure.prod_dirac, lintegral_map .of_discrete .of_discrete]
  rfl

/-- A deterministic score at norm factor Γ can be used at unit budget by
running it with probability 1/Γ.  Both the loss of success probability
and the gain in the norm budget are exact multiplicative factors. -/
theorem unit_budget_from_deterministic {n D s : ℕ} (hs : 0 < s) (p : unitInterval)
    {Γ τ : ℝ} (hΓ : 1 ≤ Γ) (f : Score n) (hd : HasDegree D f)
    (he : meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ * s)) :
    ∃ (a : unitInterval) (g : RandomScore n Bool),
      ScoreMeasurable g ∧ HasSeedDegree D g ∧
      meanEnergy p (bernoulliMeasure true false a) g ≤ ENNReal.ofReal s ∧
      successProb p (bernoulliMeasure true false a) g s τ =
        successProb p (Measure.dirac ()) (deterministic f) s τ / Γ := by
  have hpos : 0 < Γ := by linarith
  let a : unitInterval := ⟨1/Γ, div_nonneg zero_le_one hpos.le, (div_le_one hpos).mpr hΓ⟩
  refine ⟨a, thinnedScore f, thinnedScore_measurable f, thinnedScore_degree hd, ?_, ?_⟩
  · rw [thinnedScore_energy]
    apply (mul_le_mul_right he (ENNReal.ofReal (a:ℝ))).trans
    rw [← ENNReal.ofReal_mul a.2.1]
    apply le_of_eq
    congr 1
    change 1/Γ * (Γ*(s:ℝ)) = _
    field_simp
  · rw [thinnedScore_success hs]
    change 1/Γ * _ = _
    ring

end CliqueSearch
