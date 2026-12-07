import CliqueSearch.BlockLaw
import CliqueSearch.Upper
noncomputable section
namespace CliqueSearch
open MeasureTheory

theorem budget_empty_prefix {Ω : Type*} [MeasurableSpace Ω] {B : ℕ}
    (ν : Measure Ω) (μ : Measure ℕ) [IsProbabilityMeasure μ] (Z : Fin B → Ω → ℕ)
    (law : MeasurePreserving (fun w i => Z i w) ν (Measure.pi fun _ : Fin B => μ)) (b : Fin B) :
    ν.real {w | (∑ i ∈ Finset.Iio b, Z i) w = 0} = (μ.real {0})^b.val := by
  classical
  let box := ((Finset.Iio b : Finset (Fin B)) : Set (Fin B)).pi (fun _ => ({0} : Set ℕ))
  have H : {w | (∑ i ∈ Finset.Iio b, Z i) w = 0} = (fun w i => Z i w) ⁻¹' box := by
    ext w
    simp [box,Set.pi,Finset.sum_apply]
  rw [H, measureReal_def,← Measure.map_apply law.measurable (MeasurableSet.of_discrete : MeasurableSet box),
    law.map_eq,show box = _ from rfl, Measure.pi_pi_finset]
  simp [measureReal_def]

end CliqueSearch
