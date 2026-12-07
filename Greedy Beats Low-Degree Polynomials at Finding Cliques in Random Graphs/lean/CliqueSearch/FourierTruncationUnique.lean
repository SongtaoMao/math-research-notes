import CliqueSearch.FourierTruncationMoments

namespace CliqueSearch.FourierTruncation
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

private local instance graphSingletons (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    have h := SimpleGraph.measurable_edgeSet (MeasurableSet.singleton G.edgeSet)
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using h

variable {n : ℕ} {I : Type*} [Fintype I]

open Classical in
theorem offDiagonal_sum (b : I → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else b i*b j) = (∑ i, b i)^2 - ∑ i, (b i)^2 := by
  classical
  have ht (i j : I) : (if i = j then 0 else b i*b j) =
      b i*b j - (if j = i then (b i)^2 else 0) := by
    by_cases h : i = j
    · simp [h,pow_two]
    · simp [h,Ne.symm h]
  simp_rw [ht,Finset.sum_sub_distrib]
  simp [pow_two,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

open Classical in
theorem unique_probability (sets : I → Finset (Fin n)) (p : unitInterval) :
    (∑ i, (p:ℝ)^(sets i).card.choose 2) -
        (∑ i, ∑ j, if i = j then 0 else jointClique p (sets i) (sets j)) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real {G | (successful sets G).card = 1} := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let U := {G | (successful sets G).card = 1}
  have point (G : Graph n) :
      (∑ i, cliqueFlag (sets i) G) -
        (∑ i, ∑ j, if i = j then 0 else cliqueFlag (sets i) G * cliqueFlag (sets j) G)
      ≤ U.indicator (1 : Graph n → ℝ) G := by
    rw [offDiagonal_sum]
    have idemp (i : I) : (cliqueFlag (sets i) G)^2 = cliqueFlag (sets i) G := by
      simp only [cliqueFlag]; split_ifs <;> norm_num
    simp_rw [idemp]
    have hc : (∑ i, cliqueFlag (sets i) G) = ((successful sets G).card : ℝ) := by
      simp [successful,cliqueFlag,Finset.sum_boole]
    rw [hc]
    have hu := unique_count_bound (successful sets G).card
    simpa only [U,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,
      show ∀ k : ℝ, k^2-k = k*(k-1) by intro k; ring] using hu
  have hi := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite point
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_indicator_one (U.toFinite.measurableSet),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hi
  simp only [integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hi
  have heq (i j : I) : (∫ G, (if i = j then 0 else cliqueFlag (sets i) G * cliqueFlag (sets j) G) ∂μ) =
      if i = j then 0 else jointClique p (sets i) (sets j) := by
    split_ifs <;> simp [μ,integral_flag_pair]
  have hsingle (i : I) : (∫ G, cliqueFlag (sets i) G ∂μ) = (p:ℝ)^(sets i).card.choose 2 := integral_flag p _
  simpa only [heq,hsingle] using hi

end
end CliqueSearch.FourierTruncation
