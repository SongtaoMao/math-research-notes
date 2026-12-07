import CliqueSearch.Model
import CliqueSearch.Lower
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The preliminary cube-root bound, the matching upper bound, and the events for dyadic output sizes. The linear bound in Theorem 1.1 is stated in CliqueSearch.LinearBound. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
universe u
namespace CliqueSearch

/-- The constant is uniform over the graph size, degree, norm factor, and independent seed law. -/
def LowerBound : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
  ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ C : ℝ, 0 < C ∧
  ∀ (n s D : ℕ), 1 ≤ s → s ≤ n → ∀ Γ : ℝ, 0 ≤ Γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : RandomScore n Ω), ScoreMeasurable f → HasSeedDegree D f →
    meanEnergy p ν f ≤ ENNReal.ofReal (Γ * s) →
    successProb p ν f s τ ≤ C * (((Γ * D) / (s : ℝ)^2) ^ (1 / 3 : ℝ) +
      (s : ℝ) ^ (-(1 / 3) : ℝ))

/-- A single norm factor works for all p, ε and target sequences. -/
def UpperBound : Prop :=
  ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
  ∀ ε : ℝ, 0 < ε → ε < 2 → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    (∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ (2 - ε) * Real.logb (1 / (p : ℝ)) n) →
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ f : Score n,
      HasDegree (6 * (s n).choose 2) f ∧
      meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ₀ * s n) ∧
      1 - successProb p (Measure.dirac ()) (deterministic f) (s n) 0 ≤ B / Real.log n

/-- The preliminary lower bound together with the deterministic construction. -/
def PaperTheorem11 : Prop := LowerBound.{u} ∧ UpperBound

/-- Success with rounded size in [2^j s, 2^(j+1) s). -/
def scaleEvent {n : ℕ} {Ω : Type*} (f : RandomScore n Ω) (s : ℕ) (τ : ℝ) (j : ℕ) :
    Set (Graph n × Ω) :=
  {x | success x.1 (f x.1 x.2) s τ ∧
      2^j * s ≤ (rounded x.1 (f x.1 x.2)).card ∧
      (rounded x.1 (f x.1 x.2)).card < 2^(j+1) * s}

theorem success_le_sum_scale {n s : ℕ} (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : RandomScore n Ω) (τ : ℝ) :
    successProb p ν f s τ ≤
      ∑ j ∈ Finset.range (n+1), (jointLaw n p ν).real (scaleEvent f s τ j) := by
  classical
  let μ := jointLaw n p ν
  have : IsProbabilityMeasure μ := by dsimp [μ, jointLaw]; infer_instance
  have cover : {x : Graph n × Ω | success x.1 (f x.1 x.2) s τ} ⊆
      ⋃ j ∈ Finset.range (n+1), scaleEvent f s τ j := by
    intro x hx
    let k := (rounded x.1 (f x.1 x.2)).card
    have hk : s ≤ k := hx.1
    have hkn : k ≤ n := by simpa [k] using (rounded x.1 (f x.1 x.2)).card_le_univ
    let j := Nat.log 2 (k/s)
    have hj : j ≤ n := (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans hkn)
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), hx, ?_, ?_⟩⟩
    · exact (Nat.le_div_iff_mul_le hs).mp (Nat.pow_log_le_self 2 (by
        have : 1 ≤ k / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hk)
        omega))
    · exact (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_succ_log_self (b := 2) (by decide) (k/s))
  exact (measureReal_mono (μ := μ) cover (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)

/-- The analytic input needed on each individual size range. -/
def ScaleEstimate : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
  ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ K : ℝ, 0 < K ∧
  ∀ (n s D : ℕ), 1 ≤ s → s ≤ n → ∀ Γ : ℝ, 0 ≤ Γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : RandomScore n Ω), ScoreMeasurable f → HasSeedDegree D f →
    meanEnergy p ν f ≤ ENNReal.ofReal (Γ * s) →
    ∀ j : ℕ, (jointLaw n p ν).real (scaleEvent f s τ j) ≤
      K * (((Γ * D) * s) ^ (1/3 : ℝ) / ((2 : ℝ)^j * s) +
      ((2 : ℝ)^j * s) ^ (-(1/3) : ℝ))

theorem lowerBound_of_scaleEstimate (h : ScaleEstimate.{u}) : LowerBound.{u} := by
  intro p hp hp' τ hτ hτ'
  obtain ⟨K,hK,h⟩ := h p hp hp' τ hτ hτ'
  have hc : 0 < dyadicConstant := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  refine ⟨K * dyadicConstant, mul_pos hK hc, ?_⟩
  intro n s D hs hsn Γ hΓ Ω m ν prob f hm hd he
  let mass := fun j => (jointLaw n p ν).real (scaleEvent f s τ j)
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  exact lower_of_dyadic_bounds (n+1) mass _ (Γ * D) (s : ℝ) K hs'
    (mul_nonneg hΓ (Nat.cast_nonneg _)) hK.le (success_le_sum_scale hs p ν f τ)
    (fun j _ => h n s D hs hsn Γ hΓ Ω ν f hm hd he j)

end CliqueSearch
