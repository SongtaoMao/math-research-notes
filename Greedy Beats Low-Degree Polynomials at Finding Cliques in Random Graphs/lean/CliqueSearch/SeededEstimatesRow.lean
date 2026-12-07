import CliqueSearch.SeededEstimatesCubic

/-! The finite row average is the conditional mean on each fibre of the
incident edge indicators. The identity is proved for each fixed seed. -/
noncomputable section
namespace CliqueSearch
open BiasedCube MeasureTheory
open scoped BigOperators

private theorem revealed_on_fibre {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ}
    (hp : 0 < p) (h1 : p < 1) (B : Finset E) (x : E → Bool) (f : (E → Bool) → ℝ) :
    let I := fun z : E → Bool => if ∀ i ∈ B, z i = x i then (1:ℝ) else 0
    mean p (fun z => f z * I z) = revealed p B f x * mean p I := by
  classical
  intro I
  have hretain (z y : E → Bool) : I (retain B z y) = I z := by simp +contextual [I,retain]
  have hI : revealed p B I = I := by
    funext z
    unfold revealed
    simp_rw [hretain]
    exact mean_constant p _
  have inner : mean p (fun z => f z * I z) = mean p (fun z => revealed p B f z * I z) := by
    rw [parseval hp h1,parseval hp h1]
    apply Finset.sum_congr rfl
    intro S _
    have hi := coeff_revealed hp h1 B I S
    rw [hI] at hi
    rw [coeff_revealed hp h1]
    by_cases hs : S ⊆ B
    · simp [hs]
    · have hz : coeff p I S = 0 := by simpa only [if_neg hs] using hi
      simp [hs,hz]
  rw [inner]
  have term (z : E → Bool) : revealed p B f z * I z = revealed p B f x * I z := by
    by_cases h : ∀ i ∈ B, z i = x i
    · have eqr (y : E → Bool) : retain B z y = retain B x y := by
        funext i
        by_cases hi : i ∈ B <;> simp [retain,hi,h]
      simp only [revealed,eqr]
    · simp [I,h]
  simp_rw [term]
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Test the conditional expectation against the indicator of any prescribed
row. Both sides are under the original random graph law. -/
theorem rowMean_fibre_integral {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (f : Graph n → Point n) (G₀ : Graph n) (i : Fin n) :
    let row := fun G : Graph n => if ∀ e ∈ incidentEdges i, graphBits G e = graphBits G₀ e then (1:ℝ) else 0
    (∫ G, f G i * row G ∂SimpleGraph.binomialRandom (Fin n) p) =
      rowMean p f G₀ i * ∫ G, row G ∂SimpleGraph.binomialRandom (Fin n) p := by
  classical
  intro row
  have hbits (x : Edge n → Bool) : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv x
  rw [integral_eq_cube_mean,integral_eq_cube_mean]
  simpa only [row,hbits,rowMean] using revealed_on_fibre hp h1 (incidentEdges i) (graphBits G₀) (fun y => f (graphOfBits y) i)

end CliqueSearch
