import CliqueSearch.AmplifiedScale
import CliqueSearch.LinearBound
import CliqueSearch.FixedScale
import CliqueSearch.Theorem11

/-! From the amplified estimate for a feasible vector to the quantitative bound
for arbitrary randomized score polynomials. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory

/-- The deterministic instance of the amplification lemma needed by the projection,
at norm bound 2k. The constant is uniform in the graph size and in the cap. -/
def AmplifiedCountBound : Prop :=
  ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
  ∀ (b c : ℝ), 1/2 < b → b < 1 → 0 < c → ∃ C : ℝ, 0 < C ∧
  ∀ (n k : ℕ), 1 ≤ k → ∀ g : Graph n → Point n, (∀ G, g G ∈ cappedHull G (2*k)) →
    let η := (SimpleGraph.binomialRandom (Fin n) p).real {G | c*k ≤ ((above b (g G)).card : ℝ)}
    η * (k:ℝ)^3 ≤ C * (η + vectorInfluence p g)

private theorem cover_scales {n s : ℕ} (hs : 0 < s) (p : unitInterval)
    (f : Score n) (τ : ℝ) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | success G (f G) s τ} ≤
    ∑ j ∈ Finset.range (n+1), (SimpleGraph.binomialRandom (Fin n) p).real
      {G | success G (f G) s τ ∧ 2^j*s ≤ (rounded G (f G)).card ∧
        (rounded G (f G)).card < 2*(2^j*s)} := by
  classical
  let : MeasurableSingletonClass (Graph n) := ⟨fun G => by
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using SimpleGraph.measurable_edgeSet
      (MeasurableSet.singleton G.edgeSet)⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have unit_law (A : Set (Graph n × Unit)) :
      (jointLaw n p (Measure.dirac ())).real A = μ.real ((fun G => (G,())) ⁻¹' A) := by
    simp only [jointLaw, measureReal_def, Measure.prod_dirac, μ]
    have hmeas : Measurable (fun G : Graph n => (G, ())) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hmeas A.toFinite.measurableSet]
  have h := success_le_sum_scale hs p (Measure.dirac ()) (deterministic f) τ
  simp only [successProb, unit_law] at h
  simpa [scaleEvent,deterministic,Set.preimage, pow_succ, Nat.mul_comm, Nat.mul_assoc,
    Nat.mul_left_comm] using h

theorem linear_bound_of_amplification (amp : AmplifiedCountBound) : LinearBound := by
  apply linearBound_of_fixedLinearBound
  intro p hp h1 τ hτ hτ'
  obtain ⟨b,hb,hb',hc⟩ := threshold_of_tolerance hτ hτ'
  let c := 1-τ/(4*(1-b)^2)
  obtain ⟨C,hC,ham⟩ := amp p hp h1 b c hb hb' hc
  let K := 8*C+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro n s D hs _ f hf
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let E := (D:ℝ)*(∫ G, energy (f G) ∂μ)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun G => energy_nonneg (f G))
  have hspos : 0 < (s:ℝ) := by exact_mod_cast hs
  let mass := fun (j : ℕ) => μ.real {G | success G (f G) s τ ∧ 2^j*s ≤ (rounded G (f G)).card ∧
      (rounded G (f G)).card < 2*(2^j*s)}
  have per (j : ℕ) : mass j ≤ K * (E/((2:ℝ)^j*s)^3 + 1/((2:ℝ)^j*s)) := by
    let k := 2^j*s
    have hsk : s ≤ k := Nat.le_mul_of_pos_left _ (by positivity)
    let g := projected (2*k) (clipped f)
    let A := {G | c*k ≤ ((above b (g G)).card : ℝ)}
    have hsub : mass j ≤ μ.real A := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro G ⟨h,lo,hi⟩
      exact many_above_cappedProjection hτ hb' h hsk lo hi.le
    have H := ham n k (hs.trans hsk) g (fun G => cappedProjection_mem G _ _)
    have H' : μ.real A * (k:ℝ)^3 ≤ C*(μ.real A+4*E+4*(k:ℝ)^2) := by
      apply H.trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith [show vectorInfluence p g ≤ 4*(E+(k:ℝ)^2) from
        projected_influence_at_scale p hp h1 k f hf]
    have hpA : μ.real A ≤ 1 := by
      calc
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [μ]
    have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hs.trans hsk
    have hh := hsub.trans (amplified_scale_bound measureReal_nonneg hpA hkr hC.le hE H')
    simpa [k,K,Nat.cast_mul,Nat.cast_pow] using hh
  have H := sum_amplified_scales (n+1) mass (A:=E/s) (K:=K) hspos
    (div_nonneg hE hspos.le) hK.le (cover_scales hs p f τ)
    (fun j _ => by simpa only [div_mul_cancel₀ E hspos.ne'] using per j)
  convert H using 1
  dsimp [E,μ]
  field_simp

end CliqueSearch
