import CliqueSearch.FourierTruncationMoments

namespace CliqueSearch.FourierTruncation
open MeasureTheory MvPolynomial
open scoped BigOperators
noncomputable section

private local instance graphSingletons (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    have h := SimpleGraph.measurable_edgeSet (MeasurableSet.singleton G.edgeSet)
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using h

def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
abbrev law (n : ℕ) := SimpleGraph.binomialRandom (Fin n) half

variable {n : ℕ} {I : Type*} [Fintype I]

def scores (sets : I → Finset (Fin n)) (D : ℕ) : Score n :=
  fun G v => (4/3:ℝ)*approxCount sets D G v

theorem scores_degree (sets : I → Finset (Fin n)) (D : ℕ) : HasDegree D (scores sets D) := by
  intro v
  obtain ⟨P,hP,hv⟩ := approxCount_degree sets D v
  refine ⟨C (4/3:ℝ)*P, (totalDegree_mul _ _).trans (by simpa using hP),?_⟩
  intro G
  simp [scores,hv]

theorem scores_energy (sets : I → Finset (Fin n)) (D : ℕ) :
    (∫ G, energy (scores sets D G) ∂law n) ≤
      (16/9:ℝ) * ∫ G, energy (coverCount sets G) ∂law n := by
  classical
  have per (G : Graph n) (v : Fin n) : (scores sets D G v)^2 = (16/9:ℝ) * (approxCount sets D G v)^2 := by
    unfold scores; ring
  simp only [energy,per]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (approxCount_contraction sets v D) (by norm_num)

def errorSum (sets : I → Finset (Fin n)) (D : ℕ) (G : Graph n) :=
  ∑ v, (coverCount sets G v - approxCount sets D G v)^2

theorem errorSum_bound (sets : I → Finset (Fin n)) {t s : ℕ}
    (ht : 0 < t) (hs : 1 ≤ s) (hc : ∀ i, (sets i).card.choose 2 ≤ t) :
    (∫ G, errorSum sets (cutoffDegree t s) G ∂law n) ≤
      (s:ℝ)⁻¹^2 * ∫ G, energy (coverCount sets G) ∂law n := by
  classical
  obtain ⟨hd,he⟩ := cutoff_parameters ht hs
  simp only [errorSum,energy]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact (approxCount_error sets v _ t ht hc hd).trans (mul_le_mul_of_nonneg_right he
    (integral_nonneg fun G => sq_nonneg (coverCount sets G v)))

def exactEvent (f : Score n) (s : ℕ) :=
  {G : Graph n | (rounded G (f G)).card = s ∧ success G (f G) s 0}

theorem exact_probability (sets : I → Finset (Fin n)) (D s : ℕ) (hc : ∀ i, (sets i).card = s) :
    (law n).real {G | (successful sets G).card = 1} -
      16 * (∫ G, errorSum sets D G ∂law n) ≤ (law n).real (exactEvent (scores sets D) s) := by
  classical
  let U := {G | (successful sets G).card = 1}
  let A := exactEvent (scores sets D) s
  have hpoint (G : Graph n) :
      U.indicator (1 : Graph n → ℝ) G - 16*errorSum sets D G ≤ A.indicator (1 : Graph n → ℝ) G := by
    have nonneg : 0 ≤ errorSum sets D G := Finset.sum_nonneg fun v _ => sq_nonneg _
    by_cases hu : G ∈ U
    · rw [Set.indicator_of_mem hu,Pi.one_apply]
      by_cases herr : errorSum sets D G ≤ 1/16
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hu
        have hi' : G.IsClique (sets i : Set (Fin n)) := by
          have hm : i ∈ successful sets G := by rw [hi]; simp
          exact (Finset.mem_filter.mp hm).2
        have hround := rounded_truncation G (sets i) hi' (approxCount sets D G)
          (by simpa only [errorSum,coverCount_of_unique sets G i hi] using herr)
        have ha : G ∈ A := by
          change (rounded G (fun v => (4/3:ℝ)*approxCount sets D G v)).card = s ∧ success G (fun v => (4/3:ℝ)*approxCount sets D G v) s 0
          rw [← hc i]
          exact ⟨congrArg Finset.card hround.1,hround.2.2⟩
        rw [Set.indicator_of_mem ha,Pi.one_apply]
        linarith
      · have ha : 0 ≤ A.indicator (1 : Graph n → ℝ) G := Set.indicator_nonneg (fun _ _ => by norm_num) _
        linarith
    · rw [Set.indicator_of_notMem hu]
      have ha : 0 ≤ A.indicator (1 : Graph n → ℝ) G := Set.indicator_nonneg (fun _ _ => by norm_num) _
      linarith
  have h := integral_mono (μ := law n) Integrable.of_finite Integrable.of_finite hpoint
  rwa [integral_sub Integrable.of_finite Integrable.of_finite,integral_indicator_one (U.toFinite.measurableSet),
    integral_indicator_one (A.toFinite.measurableSet),integral_const_mul] at h

end
end CliqueSearch.FourierTruncation
