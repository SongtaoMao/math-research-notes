import CliqueSearch.BlockDetectorBound
import CliqueSearch.AmplificationEnergy
import CliqueSearch.AmplificationGraphMass
import CliqueSearch.RandomCubic
import CliqueSearch.LinearReduction

/-! Block amplification of the high-coordinate event, with constants uniform in
the clique cap, the size of the graph, and the original target k. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory

theorem deterministic_block_amplification (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ) < 1) {b A c : ℝ} (hb : 1/2 < b) (hA : 0 < A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (k : ℝ), 0 < k → ∀ g : Graph n → Point n,
      (∀ G, g G ∈ cappedHull G m) → (∀ G, ‖g G‖^2 ≤ A*k) →
      let η := (SimpleGraph.binomialRandom (Fin n) p).real {G | c*k ≤ ((above b (g G)).card : ℝ)}
      η*k^3 ≤ C*(η+vectorInfluence p g) := by
  let β := (b+1/2)/2
  let star := (β+1/2)/2
  have hβ : 1/2 < β := by dsimp [β]; linarith
  have hβb : β < b := by dsimp [β]; linarith
  have hst : 1/2 < star := by dsimp [star]; linarith
  have hstβ : star < β := by dsimp [star]; linarith
  have hβpos : 0 < β := by linarith
  let t := star/β
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) hβpos.le
  have ht₁ : t < 1 := (div_lt_one hβpos).mpr hstβ
  have hcut : t*β=star := div_mul_cancel₀ _ hβpos.ne'
  let a := c/2*((1-t)/2)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  let L := 2+64*A/(3*(b-β)^2*c)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨K,hK,cubic⟩ := fixed_seed_cubic p hp h1 star hst
  let C := (K/a)^3 * max 1 (2*L)
  have hCp : 0 < C := mul_pos (pow_pos (div_pos hK ha) _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C,hCp,?_⟩
  intro n m k hk g hmem hnorm
  classical
  let : MeasurableSingletonClass (Graph n) := ⟨fun _ => by simp⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let η := μ.real {G | c*k ≤ ((above b (g G)).card : ℝ)}
  have hη : 0 ≤ η := measureReal_nonneg
  have hJ := vectorInfluence_nonnegative p g
  change η*k^3 ≤ C*(η+vectorInfluence p g)
  rcases eq_or_lt_of_le hη with heq|hpos
  · rw [← heq, zero_mul,zero_add]; exact mul_nonneg hCp.le hJ
  have hη1 : η ≤ 1 := (measureReal_mono (μ := μ) (Set.subset_univ _) (measure_ne_top _ _)).trans
    (by simp [μ])
  let B := ⌈1/η⌉₊
  obtain ⟨hB,hB'⟩ := ceil_reciprocal_mass hpos hη1
  let m' := c*k/2
  let r := (b-β)*Real.sqrt m'
  have hm' : 0 < m' := by dsimp [m']; positivity
  have hr : 0 < r := mul_pos (sub_pos.mpr hβb) (Real.sqrt_pos.mpr hm')
  let α : Graph n → unitInterval := fun G => ⟨blockDetector β m' r (g G),blockDetector_mem_Icc hr.le _⟩
  have hdet : η ≤ ∫ G, (α G:ℝ)^2 ∂μ := by
    have hh := detector_second_moment μ g hβpos.le hβb hm'
    have heq : 2*m'=c*k := by dsimp [m']; ring
    rw [heq] at hh
    exact hh
  have hbig : 1 ≤ (B:ℝ)*(∫ G, (α G:ℝ)^2 ∂μ) := by
    apply (show 1 ≤ (B:ℝ)*η by simpa [B,mul_comm] using hB).trans
    exact mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg _)
  let ν := Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))
  let F := fun (G : Graph (B*n)) (u : Fin B → unitInterval) => amplificationScore g α
    (fun j => (blockGraph (amplificationVertices B n) G j,u j))
  have hfmem (G u) : F G u ∈ cappedHull G m := amplificationOutput_mem G _
    (fun j => amplificationWeight_mem_Icc (u j).2.1) _ (fun _ => hmem _)
  have hfmeas (G) : Measurable (F G) := (amplificationUniform_continuous
    (fun j : Fin B => g (blockGraph (amplificationVertices B n) G j))
    (fun j => α (blockGraph (amplificationVertices B n) G j))).measurable
  have bridge := random_cubic_bound p hK.le cubic ν F hfmem hfmeas
  have lower := amplification_graph_expected_count p g α (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht₀,ht₁.le⟩)
    hβpos.le hm'.le (fun G h => (blockDetector_pos_many h).le) hbig
  rw [hcut] at lower
  have e := amplification_vectorInfluence (B:=B) p g α (Real.sqrt_nonneg (A*k)) hr
    (fun G => (Real.le_sqrt (norm_nonneg _) (mul_nonneg hA.le hk.le)).mpr (hnorm G))
    (fun G H => blockDetector_lipschitz hr (g G) (g H))
  change (∫ u, vectorInfluence p (fun G => F G u) ∂ν) ≤
    (2+8*(2*Real.sqrt (A*k))^2/(3*((b-β)*Real.sqrt (c*k/2))^2))*(B:ℝ)*vectorInfluence p g at e
  rw [amplification_constants hA hc hk] at e
  apply amplified_mass_of_cubic hη hB' ha hK.le hk.le hL.le hJ (Nat.cast_nonneg B)
  have hak : a*k = m'*((1-t)/2) := by dsimp [a,m']; ring
  rw [hak]
  apply (lower.trans bridge).trans
  have hn : 0 ≤ ∫ u, vectorInfluence p (fun G => F G u) ∂ν :=
    integral_nonneg (fun u => vectorInfluence_nonnegative p (fun G => F G u))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
    (add_le_add_right e 1) (by norm_num)) hK.le

theorem amplified_count_bound : AmplifiedCountBound := by
  intro p hp h1 b c hb _ hc
  obtain ⟨C,hC,h⟩ := deterministic_block_amplification p hp h1 hb (show (0:ℝ)<2 by norm_num) hc
  refine ⟨C,hC,?_⟩
  intro n k hk g hg
  apply h n (2*k) k (by exact_mod_cast hk) g hg
  intro G
  exact_mod_cast cappedHull_norm_sq_le (hg G)

end CliqueSearch
