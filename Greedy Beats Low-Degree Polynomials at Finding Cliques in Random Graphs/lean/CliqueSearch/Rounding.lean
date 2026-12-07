import CliqueSearch.Theorem11
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Transfer Wein success on a size range to an expected count of large coordinates. -/
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace CliqueSearch

def clip (t : ℝ) : ℝ := min 1 (max 0 (2*t-1))

def above {n : ℕ} (b : ℝ) (y : Fin n → ℝ) := Finset.univ.filter (fun i => b ≤ y i)

/-- The pointwise part of the last proof in Section 2, for the actual rounding rule. -/
theorem many_above_of_success {n s k : ℕ} {G : Graph n} {y g : Fin n → ℝ}
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : b < 1) (h : success G y s τ)
    (hsk : s ≤ k) (hkI : k ≤ (rounded G y).card)
    (hproj : ∑ i, (clip (y i)-g i) * ((if i ∈ rounded G y then 1 else 0)-g i) ≤ 0) :
    (1-τ/(4*(1-b)^2))*(k : ℝ) ≤ ((above b g).card : ℝ) := by
  classical
  have hsub : ((high y ∪ middle y) \ rounded G y) ⊆ ((high y \ rounded G y) ∪ middle y) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    tauto
  have herr : ((((high y ∪ middle y) \ rounded G y).card : ℕ) : ℝ) ≤ τ*s :=
    le_trans (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)) h.2
  have hv (i : Fin n) : 0 ≤ clip (y i) ∧ clip (y i) ≤ 1 := by simp [clip]
  have hon (i : Fin n) (hi : i ∈ rounded G y) : clip (y i) = 1 := by
    have hy : 1 ≤ y i := (Finset.mem_filter.mp (mem_rounded.mp hi).1).2
    exact min_eq_left (le_trans (by linarith : 1 ≤ 2*y i-1) (le_max_right _ _))
  have hoff (i : Fin n) (hi : i ∉ high y ∪ middle y) : clip (y i) = 0 := by
    simp only [Finset.mem_union, high, middle, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hle : 2*y i-1 ≤ 0 := by by_contra! hpos; exact hi (or_iff_not_imp_left.mpr (fun ht => ⟨by linarith, lt_of_not_ge ht⟩))
    simp [clip, max_eq_left hle]
  have hcount := large_coords_of_projection (rounded G y) (high y ∪ middle y)
    (fun i => clip (y i)) g (s := (s : ℝ)) (k := (k : ℝ))
    (by exact_mod_cast hsk) (by exact_mod_cast hkI)
    hτ hb herr hv hon hoff hproj
  refine hcount.trans ?_
  exact_mod_cast Finset.card_le_card (show ((rounded G y).filter fun i => b ≤ g i) ⊆ above b g from
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)

theorem above_count_integrable {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → Fin n → ℝ) (b : ℝ)
    (hm : ∀ i, Measurable fun x => g x i) :
    Integrable (fun x => ((above b (g x)).card : ℝ)) μ := by
  have hset : Measurable (fun x => above b (g x)) := by
    apply measurable_finset_iff.mpr
    intro i
    simpa [above] using (measurableSet_setOfPred.mp (measurableSet_le measurable_const (hm i)))
  have hcard : Measurable (fun t : Finset (Fin n) => (t.card : ℝ)) := .of_discrete
  refine Integrable.of_bound (hcard.comp hset).aestronglyMeasurable n (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show (above b (g x)).card ≤ n by simpa using (above b (g x)).card_le_univ)

/-- Average the pointwise projection test over the graph and its independent seed. -/
theorem scale_mass_le_expected_count {n s j : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : unitInterval) (ν : Measure Ω) [IsProbabilityMeasure ν] (f g : RandomScore n Ω)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : b < 1) (hc : 0 ≤ 1-τ/(4*(1-b)^2))
    (hm : ScoreMeasurable g)
    (hproj : ∀ x ∈ scaleEvent f s τ j,
      ∑ i, (clip (f x.1 x.2 i)-g x.1 x.2 i) *
        ((if i ∈ rounded x.1 (f x.1 x.2) then 1 else 0)-g x.1 x.2 i) ≤ 0) :
    (1-τ/(4*(1-b)^2))*(((2:ℕ)^j*s : ℕ):ℝ) * (jointLaw n p ν).real (scaleEvent f s τ j) ≤
    ∫ x, ((above b (g x.1 x.2)).card : ℝ) ∂jointLaw n p ν := by
  let μ := jointLaw n p ν
  let t : ℝ := (1-τ/(4*(1-b)^2))*(((2:ℕ)^j*s : ℕ):ℝ)
  let a := fun x : Graph n × Ω => ((above b (g x.1 x.2)).card : ℝ)
  have ht : 0 ≤ t := mul_nonneg hc (Nat.cast_nonneg _)
  have hsub : scaleEvent f s τ j ⊆ {x | t ≤ a x} := by
    intro x hx
    apply many_above_of_success hτ hb hx.1 _ hx.2.1 (hproj x hx)
    exact Nat.le_mul_of_pos_left s (by positivity)
  have hle := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
  exact (mul_le_mul_of_nonneg_left hle ht).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _)
      (above_count_integrable μ _ b hm) t)

end CliqueSearch
