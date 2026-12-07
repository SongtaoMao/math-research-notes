import CliqueSearch.RandomCubic

/-! The expected influence of graph-dependent projection onto the capped
clique hull, with the same seed before and after every edge change. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped BigOperators

theorem cappedProjection_lipschitz {n : ℕ} (G : Graph n) (m : ℕ) :
    LipschitzWith 1 (cappedProjection G m) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H := projection_move (K₀:=cappedHull G m) (K₁:=cappedHull G m) (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (v₀:=x) (v₁:=y) (w:=(0:Point n)) (r:=0)
    (cappedProjection_mem G m x) (cappedProjection_mem G m y) (Set.Subset.rfl)
    (by simpa only [sub_zero] using cappedProjection_mem G m x)
    (exists_capped_projection G m x).choose_spec.2
    (exists_capped_projection G m y).choose_spec.2 (by simp)
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [mul_zero,add_zero] using H)

theorem seeded_projection_influence {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : unitInterval) (m : ℕ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (v : Graph n → Ω → Point n) (hm : ∀ G, Measurable (v G))
    (hv : ∀ G w i, v G w i ∈ Set.Icc (0:ℝ) 1) :
    (∫ w, vectorInfluence (p:ℝ) (projected m (fun G => v G w)) ∂ν) ≤
      (∫ w, vectorInfluence (p:ℝ) (fun G => v G w) ∂ν) +
      2*(1-(p:ℝ))*(∫ G, (((min m (restrictedCliqueNum G Finset.univ)).choose 2:ℕ):ℝ)
        ∂SimpleGraph.binomialRandom (Fin n) p) := by
  have hi : Integrable (fun w => vectorInfluence (p:ℝ) (fun G => v G w)) ν := by
    apply integrable_vectorInfluence_of_bound ν p v (R:=Real.sqrt n) _ hm
    intro G w
    apply (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        have h := hv G w i
        nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
      _ = _ := by simp
  have hg : Integrable (fun w => vectorInfluence (p:ℝ) (projected m (fun G => v G w))) ν :=
    integrable_vectorInfluence ν p (fun G w => cappedProjection G m (v G w))
      (fun G w => cappedProjection_mem G m _) (fun G => (cappedProjection_lipschitz G m).continuous.measurable.comp (hm G))
  have h := integral_mono hg (hi.add (integrable_const _))
    (fun w => projection_influence_clique_number p m (fun G => v G w) (fun G i => (hv G w i).2))
  simpa only [Pi.add_apply,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] using h

end CliqueSearch
