import CliqueSearch.HypergraphCapacity
import CliqueSearch.HypergraphFourthMoment
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity

/-! Low-degree hypergraph scores. After the random seed is fixed, only a
bounded number of labels can have a large score outside a deterministic
set picked from the second moments of the individual scores. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube Classical
open scoped BigOperators

theorem integral_edgeLaw {E : Type*} [Fintype E] (p : unitInterval) (f : (E → Bool) → ℝ) :
    ∫ g, f g ∂edgeLaw E p = mean (p:ℝ) f := by
  classical
  have hatom (g : E → Bool) : (edgeLaw E p).real {g} = atom (p:ℝ) g := by
    rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases h : g e <;> simp [weight]
  rw [integral_fintype Integrable.of_finite]
  simp only [hatom,smul_eq_mul,mean]

/-- The exact fourth-moment estimate under the random edge law. -/
theorem score_fourth_moment {E : Type*} [Fintype E] (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (D : ℕ) (P : MvPolynomial E ℝ)
    (hd : P.totalDegree ≤ D) :
    let f := fun x : E → Bool => MvPolynomial.eval (fun i => bit (x i)) P
    (∫ g, f g^4 ∂edgeLaw E p) ≤
      ((noiseRadius p)⁻¹ ^ 4)^D * (∫ g, f g^2 ∂edgeLaw E p)^2 := by
  classical
  intro f
  simpa only [integral_edgeLaw] using polynomial_fourth_bound hp hp' D P hd

/-- Uniform over finite families of admissible hyperedges and vertices. The
right-hand cutoff is deterministic, for the given score family. -/
theorem high_outside_labels {E V : Type*} [Fintype E] [Fintype V]
    (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (D : ℕ) (P : V → MvPolynomial E ℝ) (hd : ∀ i, (P i).totalDegree ≤ D) :
    let f := fun (i : V) (x : E → Bool) => MvPolynomial.eval (fun e => bit (x e)) (P i)
    let v := fun i => ∫ x, f i x^2 ∂edgeLaw E p
    let energy := ∑ i, v i
    let C := ((noiseRadius p)⁻¹^4)^D
    ∃ B : Finset V, (B.card : ℝ) ≤ C*energy*(1+energy) ∧
      ∑ i ∈ Finset.univ \ B, (edgeLaw E p).real {x | 1 ≤ f i x} ≤ 1 := by
  classical
  intro f v W C
  have hv (i : V) : 0 ≤ v i := integral_nonneg fun _ => sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hv i
  have hC : 0 < C := by dsimp only [C]; exact pow_pos (pow_pos (inv_pos.mpr (noiseRadius_pos hp hp')) _) _
  let z := C*(1+W)
  have hz : 0 < z := mul_pos hC (by linarith)
  let B := Finset.univ.filter fun i => 1/z ≤ v i
  refine ⟨B,?_,?_⟩
  · have ha : ∑ _i ∈ B, 1/z ≤ ∑ i ∈ B, v i := Finset.sum_le_sum
      fun i hi => (Finset.mem_filter.mp hi).2
    have hb : ∑ i ∈ B, v i ≤ W := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => hv i)
    have hdiv : (B.card:ℝ)/z ≤ W := by simpa [div_eq_mul_inv] using ha.trans hb
    calc
      _ ≤ W*z := (div_le_iff₀ hz).mp hdiv
      _ = _ := by dsimp [z]; ring
  · have cost (i : V) (hi : i ∈ Finset.univ \ B) :
        (edgeLaw E p).real {x | 1 ≤ f i x} ≤ v i/(1+W) := by
      have hsmall : v i ≤ 1/z := le_of_lt (lt_of_not_ge fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      have hsub : {x | 1 ≤ f i x} ⊆ {x | 1 ≤ f i x^4} := by
        intro x hx
        exact one_le_pow₀ (show 1 ≤ f i x from hx)
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := edgeLaw E p)
        (f := fun x => f i x ^ 4) (ae_of_all _ fun _ => by positivity) Integrable.of_finite (1:ℝ)
      have h4 := score_fourth_moment p hp hp' D (P i) (hd i)
      calc
        _ ≤ (edgeLaw E p).real {x | 1 ≤ f i x^4} := measureReal_mono hsub
        _ ≤ _ := (by simpa only [one_mul] using hm : _ ≤ ∫ x, f i x^4 ∂edgeLaw E p)
        _ ≤ C * (v i)^2 := h4
        _ ≤ (C * v i)*(1/z) := by nlinarith [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC.le (hv i))]
        _ = _ := by dsimp [z]; field_simp
    have hb : ∑ i ∈ Finset.univ \ B, v i ≤ W := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => hv i)
    have hpos : 0 < 1+W := by linarith
    calc
      _ ≤ ∑ i ∈ Finset.univ \ B, v i/(1+W) := Finset.sum_le_sum cost
      _ = (∑ i ∈ Finset.univ \ B, v i)/(1+W) := by rw [Finset.sum_div]
      _ ≤ 1 := (div_le_one hpos).2 (by linarith)

end CliqueSearch.Hypergraph
