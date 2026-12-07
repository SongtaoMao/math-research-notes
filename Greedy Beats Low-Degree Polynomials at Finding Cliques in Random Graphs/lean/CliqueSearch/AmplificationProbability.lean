import CliqueSearch.AmplificationWeight
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact probability of obtaining a sufficiently large weight at the first
active block. The seed used in one block is uniform on the unit interval. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace CliqueSearch

theorem amplificationWeight_uniform_tail (a : unitInterval) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (volume : Measure unitInterval).real {u | t < amplificationWeight a (u:ℝ)} =
      (1-t) * (a:ℝ)^2 := by
  have hp : (a:ℝ)^2 ≤ 1 := by
    nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr a.2.2)]
  let cut : unitInterval := ⟨(1-t)*(a:ℝ)^2,
    mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _),
    mul_le_one₀ (by linarith) (sq_nonneg _) hp⟩
  have eq : {u : unitInterval | t < amplificationWeight a (u:ℝ)} = Set.Iio cut := by
    ext u
    exact amplificationWeight_gt_iff u.2.1 ht
  rw [eq, measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal cut.2.1]

theorem amplificationWeight_uniform_variation (a b : unitInterval) :
    (∫ u : unitInterval, (amplificationWeight a u-amplificationWeight b u)^2) ≤
      (4/3 : ℝ)*((a:ℝ)-b)^2 := by
  let f := fun t : ℝ => (amplificationWeight a t-amplificationWeight b t)^2
  calc
    _ = ∫ u in Set.Icc (0:ℝ) 1, f u :=
      integral_subtype_comap (μ:=volume) (s:=Set.Icc (0:ℝ) 1) measurableSet_Icc f
    _ = ∫ u in (0:ℝ)..1, f u := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    _ ≤ _ := amplificationWeight_mean_sq_le a.2 b.2

/-- Positive weight at threshold t when a block with detector α has its own
independent uniform seed. This identity also treats atoms at α = 0,1. -/
theorem amplificationWeight_activation {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Ω → unitInterval) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (μ.prod (volume : Measure unitInterval)).real
      {z | t < amplificationWeight (α z.1) z.2} =
      (1-t) * ∫ x, (α x : ℝ)^2 ∂μ := by
  let A := {z : Ω × unitInterval | t < amplificationWeight (α z.1) z.2}
  have hm : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    dsimp [amplificationWeight]
    have ma : Measurable (fun x : Ω × unitInterval => (α x.1 : ℝ)) :=
      (measurable_of_finite (fun x : Ω => (α x : ℝ))).comp measurable_fst
    fun_prop
  change (μ.prod (volume : Measure unitInterval)).real A = _
  rw [← integral_indicator_one hm]
  let oneA := A.indicator (1 : Ω × unitInterval → ℝ)
  have hi : Integrable oneA (μ.prod volume) := (integrable_const (1:ℝ)).indicator hm
  rw [integral_prod oneA hi]
  have fiber (x : Ω) : (∫ u : unitInterval, oneA (x,u)) = volume.real (Prod.mk x ⁻¹' A) := by
    have eq : (fun u : unitInterval => oneA (x,u)) =
        (Prod.mk x ⁻¹' A).indicator (1 : unitInterval → ℝ) := by
      funext u; by_cases h : (x,u) ∈ A <;> simp [oneA, Set.indicator, h]
    rw [eq]
    exact integral_indicator_one (hm.preimage (measurable_const.prodMk measurable_id))
  simp_rw [fiber]
  simp_rw [show ∀ x, (volume : Measure unitInterval).real (Prod.mk x ⁻¹' A) =
    (1-t)*(α x : ℝ)^2 from fun x => amplificationWeight_uniform_tail (α x) ht ht']
  exact integral_const_mul _ _

/-- Product event: all coordinates before j are inactive, and j meets the
specified threshold. -/
def firstAmplifiedBlock {Ω : Type*} {B : ℕ} (inactive large : Set Ω) (b : Fin B) :
    Set (Fin B → Ω) := {z | z b ∈ large ∧ ∀ j < b, z j ∈ inactive}

private theorem firstAmplifiedBlock_box {Ω : Type*} {B : ℕ} (A H : Set Ω) (b : Fin B) :
    firstAmplifiedBlock A H b =
    ((insert b (Finset.Iio b) : Finset _) : Set _).pi (fun j => if j=b then H else A) := by
  ext z
  constructor
  · rintro ⟨hb,hprev⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using hb
    · have hjb : j < b := Finset.mem_Iio.mp hj
      simpa [hjb.ne] using hprev j hjb
  · intro h
    exact ⟨by simpa using h b (Finset.mem_insert_self _ _),
      fun j hj => by simpa [hj.ne] using h j (Finset.mem_insert_of_mem (Finset.mem_Iio.mpr hj))⟩

theorem prob_firstAmplifiedBlock {Ω : Type*} [MeasurableSpace Ω] {B : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A H : Set Ω) (b : Fin B) :
    (Measure.pi (fun _ : Fin B => μ)).real (firstAmplifiedBlock A H b) =
      μ.real H * (μ.real A)^b.val := by
  classical
  let box := fun j : Fin B => if j=b then H else A
  have prod : (∏ j ∈ Finset.Iio b, μ (box j)) = μ A ^ b.val := by
    have same : ∀ j ∈ Finset.Iio b, μ (box j) = μ A := fun j hj => by
      simp [box,(Finset.mem_Iio.mp hj).ne]
    rw [Finset.prod_congr rfl same, Finset.prod_const,Fin.card_Iio]
  rw [measureReal_def,firstAmplifiedBlock_box,Measure.pi_pi_finset]
  change (∏ j ∈ insert b (Finset.Iio b), μ (box j)).toReal = _
  rw [Finset.prod_insert (by simp : b ∉ Finset.Iio b), prod,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp [box, measureReal_def]

theorem prob_some_firstAmplifiedBlock {Ω : Type*} [MeasurableSpace Ω] (B : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A H : Set Ω}
    (ha : MeasurableSet A) (hh : MeasurableSet H) (hdisj : Disjoint A H) :
    (Measure.pi (fun _ : Fin B => μ)).real (⋃ b : Fin B, firstAmplifiedBlock A H b) =
      μ.real H * ∑ j ∈ Finset.range B, (μ.real A)^j := by
  have hd : Pairwise (Function.onFun Disjoint (@firstAmplifiedBlock Ω B A H)) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro z hb hc
    rcases lt_or_gt_of_ne hbc with h | h
    · exact Set.disjoint_left.mp hdisj (hc.2 b h) hb.1
    · exact Set.disjoint_left.mp hdisj (hb.2 c h) hc.1
  have hmeas (b : Fin B) : MeasurableSet (firstAmplifiedBlock A H b) := by
    rw [firstAmplifiedBlock_box]
    apply MeasurableSet.pi (Set.to_countable _)
    intro j _
    split <;> assumption
  rw [measureReal_iUnion_fintype hd hmeas, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => prob_firstAmplifiedBlock μ A H b

end CliqueSearch
