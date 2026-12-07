import CliqueSearch.Cubic
import CliqueSearch.ProjectionEnergy

/-! Lower bound on one range of rounded sizes, for a fixed polynomial score. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory BiasedCube
open scoped BigOperators

private theorem integral_above_count {n : ℕ} (p : unitInterval) (b : ℝ) (g : Graph n → Point n) :
    (∫ G, ((above b (g G)).card : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∑ i, scoreMass (p:ℝ) b g i := by
  rw [integral_eq_cube_mean]
  have per (G : Graph n) : ((above b (g G)).card : ℝ) =
      ∑ i : Fin n, if b ≤ g G i then (1:ℝ) else 0 := by simp [above, Finset.sum_boole]
  simp_rw [per, expect_finsum]
  rfl

private theorem offCharge_le_vector {n : ℕ} (p : unitInterval) (g : Graph n → Point n) :
    ∑ i, offCharge (p:ℝ) g i ≤ vectorInfluence (p:ℝ) g := by
  rw [vectorInfluence_coordinates]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
  intro e _ _
  have h := expect_le p.2.1 p.2.2 (fun x => sq_nonneg (delta e (fun y => g (graphOfBits y) i) x))
  rw [mean_constant] at h
  exact mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) h

theorem fixed_scale_mass_le {n s k D : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {τ b C : ℝ} (hτ : 0 ≤ τ) (hb : b < 1) (hc : 0 < 1-τ/(4*(1-b)^2)) (hC : 0 ≤ C)
    (cubic : ∀ (n m : ℕ) (g : Graph n → Point n), (∀ G, g G ∈ cappedHull G m) →
      ∑ i, scoreMass (p:ℝ) b g i ≤ C*(1+∑ i, offCharge (p:ℝ) g i)^(1/3:ℝ))
    (hs : 1 ≤ s) (hsk : s ≤ k) (f : Score n) (hf : HasDegree D f) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | success G (f G) s τ ∧
      k ≤ (rounded G (f G)).card ∧ (rounded G (f G)).card < 2*k} ≤
      C*5^(1/3:ℝ)/(1-τ/(4*(1-b)^2)) *
        (((D:ℝ)*(∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p))^(1/3:ℝ)/(k:ℝ) +
          (k:ℝ)^(-(1/3):ℝ)) := by
  classical
  let : MeasurableSingletonClass (Graph n) := ⟨fun G => by
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using SimpleGraph.measurable_edgeSet
      (MeasurableSet.singleton G.edgeSet)⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let c := 1-τ/(4*(1-b)^2)
  let g := projected (2*k) (clipped f)
  let E := {G | success G (f G) s τ ∧ k ≤ (rounded G (f G)).card ∧ (rounded G (f G)).card < 2*k}
  let count := fun G => ((above b (g G)).card : ℝ)
  have sub : E ⊆ {G | c*k ≤ count G} := fun G h =>
    many_above_cappedProjection hτ hb h.1 hsk h.2.1 h.2.2.le
  have mass : c*k*μ.real E ≤ ∑ i, scoreMass (p:ℝ) b g i := by
    rw [← integral_above_count]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) sub) (mul_nonneg hc.le (Nat.cast_nonneg _))).trans
      (mul_meas_ge_le_integral_of_nonneg (f:=count) (ae_of_all μ (fun _ => Nat.cast_nonneg _))
        Integrable.of_finite _)
  have bound := (offCharge_le_vector p g).trans (projected_influence_at_scale p hp hp' k f hf)
  have nonneg : 0 ≤ ∑ i, offCharge (p:ℝ) g i := Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 g i
  have deg : 0 ≤ (D:ℝ)*(∫ G, energy (f G) ∂μ) := mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hs.trans hsk
  have h := scale_bound_of_cubic (s:=1) (A:=(D:ℝ)*(∫ G, energy (f G) ∂μ)) hc hC hk
    (by simpa using deg) nonneg (by simpa using bound) mass
    (cubic n (2*k) g (fun G => cappedProjection_mem G _ _))
  simpa [c,E,μ] using h

end CliqueSearch
