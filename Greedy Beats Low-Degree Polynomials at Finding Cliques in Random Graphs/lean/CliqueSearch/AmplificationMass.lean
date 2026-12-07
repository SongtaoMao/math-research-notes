import CliqueSearch.AmplificationGraph
import CliqueSearch.AmplificationDetector
import CliqueSearch.AmplificationFirstBlock

/-! A positive fraction of the target number of coordinates survive in expectation. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

private theorem measurable_blend_coord {Ω : Type*} [MeasurableSpace Ω] {B d : ℕ}
    (w : Fin B → Ω → ℝ) (x : Fin B → Ω → Point d) (v : Fin d)
    (hw : ∀ j, Measurable (w j)) (hx : ∀ j, Measurable (fun z => x j z v)) :
    Measurable (fun z => blendBlocks (List.ofFn fun j => (w j z,x j z)) 0 v) := by
  induction B with
  | zero => exact measurable_const
  | succ B ih =>
    simp only [List.ofFn_succ]
    change Measurable (fun z => w 0 z * x 0 z v + (1-w 0 z) *
      blendBlocks (List.ofFn fun j : Fin B => (w j.succ z,x j.succ z)) 0 v)
    exact ((hw 0).mul (hx 0)).add ((measurable_const.sub (hw 0)).mul
      (ih (fun j => w j.succ) (fun j => x j.succ) (fun j => hw j.succ) (fun j => hx j.succ)))

def amplificationScore {Ω : Type*} {B n : ℕ} (g : Ω → Point n) (α : Ω → unitInterval)
    (z : Fin B → Ω × unitInterval) : Point (B*n) :=
  amplificationOutput (fun j => amplificationWeight (α (z j).1) (z j).2) (fun j => g (z j).1)

theorem amplificationScore_coord_measurable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {B n : ℕ} (g : Ω → Point n) (α : Ω → unitInterval)
    (v : Fin (B*n)) : Measurable (fun z => amplificationScore g α z v) := by
  apply measurable_blend_coord
  · intro j
    have h : Measurable (fun z : Fin B → Ω × unitInterval => (α (z j).1 : ℝ)) :=
      ((measurable_of_finite fun x : Ω => (α x : ℝ)).comp measurable_fst).comp (measurable_pi_apply j)
    have h' : Measurable (fun z : Fin B → Ω × unitInterval => ((z j).2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply j))
    unfold amplificationWeight
    fun_prop
  · intro j
    exact (measurable_of_finite (fun x : Ω => embedAmplificationBlock j (g x) v)).comp
      (measurable_fst.comp (measurable_pi_apply j))

theorem amplification_expected_count {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {B n : ℕ}
    (g : Ω → Point n) (α : Ω → unitInterval) {β t m : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hα : ∀ z, 0 < (α z : ℝ) → m ≤ ((Finset.univ.filter fun v => β < g z v).card : ℝ))
    (hB : 1 ≤ (B : ℝ) * ∫ z, (α z : ℝ)^2 ∂μ) :
    m*((1-t)/2) ≤ ∫ z : Fin B → Ω × unitInterval,
      ((above (t*β) (amplificationScore g α z)).card : ℝ)
        ∂Measure.pi (fun _ => μ.prod (volume : Measure unitInterval)) := by
  classical
  let P := Measure.pi (fun _ : Fin B => μ.prod (volume : Measure unitInterval))
  let w := fun z : Ω × unitInterval => amplificationWeight (α z.1) z.2
  let event := ⋃ b : Fin B, firstAmplifiedBlock {z | ¬0 < w z} {z | t < w z} b
  let count := fun z : Fin B → Ω × unitInterval => ((above (t*β) (amplificationScore g α z)).card : ℝ)
  have good : event ⊆ {z | m ≤ count z} := by
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    have large : t < w (z j) := hj.1
    have pos := ht.1.trans_lt large
    have ha : 0 < (α (z j).1 : ℝ) := by
      by_contra! h
      have hzero := le_antisymm h (α (z j).1).2.1
      have hp := (amplificationWeight_pos_iff (z j).2.2.1).mp pos
      rw [hzero,zero_pow (by decide)] at hp
      exact (not_lt.mpr (z j).2.2.1) hp
    apply (hα _ ha).trans
    dsimp only [count]
    exact_mod_cast (show (Finset.univ.filter fun v => β < g (z j).1 v).card ≤
      (above (t*β) (amplificationScore g α z)).card from by
      apply Finset.card_le_card_of_injOn (blockVertex (amplificationVertices B n) j)
      · intro i hi
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change t*β ≤ amplificationOutput (fun l => w (z l)) (fun l => g (z l).1) (finProdFinEquiv (j,i))
        rw [amplificationOutput_first_coordinate _ _ _ _ (fun b hb =>
          le_antisymm (le_of_not_gt (hj.2 b hb)) (amplificationWeight_mem_Icc (z b).2.2.1).1)]
        exact mul_le_mul large.le (Finset.mem_filter.mp hi).2.le hβ (ht.1.trans large.le)
      · exact (blockVertex (amplificationVertices B n) j).injective.injOn)
  have bound : (1-t)/2 ≤ P.real event := firstBlock_probability_lower μ α B ht hB
  have mass := bound.trans (measureReal_mono (μ:=P) good (measure_ne_top _ _))
  exact (mul_le_mul_of_nonneg_left mass hm).trans (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ => Nat.cast_nonneg _)
    (above_count_integrable P _ _ (amplificationScore_coord_measurable g α)) m)

end CliqueSearch
