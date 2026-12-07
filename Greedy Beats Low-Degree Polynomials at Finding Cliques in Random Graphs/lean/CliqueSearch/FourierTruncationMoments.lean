import CliqueSearch.FourierTruncationScores
import CliqueSearch.FourierTruncationFamily
import CliqueSearch.FourierTruncationRounding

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
def cliqueFlag (S : Finset (Fin n)) (G : Graph n) : ℝ :=
  if G.IsClique (S : Set (Fin n)) then 1 else 0

theorem integral_flag (p : unitInterval) (S : Finset (Fin n)) :
    ∫ G, cliqueFlag S G ∂SimpleGraph.binomialRandom (Fin n) p = (p:ℝ)^S.card.choose 2 := by
  classical
  have he : cliqueFlag S = (containsEdges (cliquePairs S)).indicator (1 : Graph n → ℝ) := by
    ext G; simp [cliqueFlag, contains_cliquePairs,Set.indicator]
  rw [he,integral_indicator_one (measurableSet_containsEdges _),measureReal_def,contains_cliquePairs,prob_fixed_clique]
  simp

theorem integral_flag_pair (p : unitInterval) (S T : Finset (Fin n)) :
    ∫ G, cliqueFlag S G * cliqueFlag T G ∂SimpleGraph.binomialRandom (Fin n) p =
      jointClique p S T := by
  classical
  let B := containsEdges (cliquePairs S) ∩ containsEdges (cliquePairs T)
  have he : (fun G => cliqueFlag S G * cliqueFlag T G) = B.indicator (1 : Graph n → ℝ) := by
    ext G
    simp only [B,contains_cliquePairs,cliqueFlag,Set.indicator,Set.mem_inter_iff,Set.mem_ofPred_eq,Pi.one_apply]
    split_ifs <;> simp_all
  rw [he,integral_indicator_one (B.toFinite.measurableSet)]
  rfl

theorem coverCount_energy (sets : I → Finset (Fin n)) (G : Graph n) :
    energy (coverCount sets G) =
      ∑ i, ∑ j, ((sets i ∩ sets j).card:ℝ) * (cliqueFlag (sets i) G * cliqueFlag (sets j) G) := by
  classical
  let h (i : I) (v : Fin n) : ℝ := (if v ∈ sets i then 1 else 0) * cliqueFlag (sets i) G
  change (∑ v, (∑ i, h i v)^2) = _
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hh (v : Fin n) : h j v * h i v =
      (if v ∈ sets i ∩ sets j then 1 else 0) * (cliqueFlag (sets i) G * cliqueFlag (sets j) G) := by
    by_cases hi : v ∈ sets i <;> by_cases hj : v ∈ sets j <;> simp [h,hi,hj,mul_comm]
  simp_rw [hh]
  rw [← Finset.sum_mul,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem expected_coverCount_energy (p : unitInterval) (sets : I → Finset (Fin n)) :
    (∫ G, energy (coverCount sets G) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∑ i, ∑ j, ((sets i ∩ sets j).card:ℝ) * jointClique p (sets i) (sets j) := by
  classical
  simp_rw [coverCount_energy]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp_rw [integral_const_mul,integral_flag_pair]

open Classical in
def successful (sets : I → Finset (Fin n)) (G : Graph n) : Finset I :=
  Finset.univ.filter fun i => G.IsClique (sets i : Set (Fin n))

open Classical in
theorem coverCount_of_unique (sets : I → Finset (Fin n)) (G : Graph n) (i : I)
    (h : successful sets G = {i}) (v : Fin n) :
    coverCount sets G v = if v ∈ sets i then 1 else 0 := by
  classical
  have hc (j : I) : G.IsClique (sets j : Set (Fin n)) ↔ j = i := by
    have hmem : j ∈ successful sets G ↔ j ∈ ({i} : Finset I) := by rw [h]
    simpa [successful] using hmem
  simp only [coverCount,hc,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end
end CliqueSearch.FourierTruncation
