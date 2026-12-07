import PlantedColoring.MainTheorem

import PlantedColoring.CatalogueCalibration

import PlantedColoring.PerGraphMoment

/-! The lower bound and its weak-refutation consequence for the actual finite graph model. -/

noncomputable section
open Filter
open scoped Topology
namespace PlantedColoring.Paper
open GraphLaw Calibration MainTheorem DegreeBound Fourier

/-- Theorem 1.1. A single family of laws on colorable graphs works for every
admissible degree sequence, uniformly over the stated interval of colors. -/
theorem theorem_one_one {ε : ℝ} (hε : 0 < ε) (_hupper : ε < 1/12) :
    Conclusion ε := by
  let cut := ⌈4 / ε⌉₊
  have hc : 4 ≤ ε * ((cut+1 : ℕ) : ℝ) := by
    have hceil : (4 / ε : ℝ) ≤ (cut : ℝ) := Nat.le_ceil _
    have h := (div_le_iff₀ hε).mp hceil
    push_cast
    nlinarith
  apply assemble (Catalogue.orders cut) (Catalogue.templates cut) (Catalogue.sample cut) hε
    (CatalogueCalibration.calibrate cut hε)
  intro R hR D hD
  obtain ⟨A,hA,hest⟩ := PerGraphMoment.catalogue_estimate hε cut hc R hR D hD
  refine ⟨A,hA,?_⟩
  filter_upwards [hest,Regime.palette hε] with n hn hp
  intro k hk β hb hz F hF
  have hq := (hp k hk).1
  let _ : NeZero (k/2) := ⟨Nat.ne_of_gt hq⟩
  have heq : paletteSize k = k/2 := max_eq_right (by omega)
  convert hn k hk β hb hz F hF using 3
  simp [heq]

/-- Weak refutation is impossible throughout the full upper range of
color counts, at every admissible degree. -/
theorem no_weak_refutation {δ : ℝ} (hδ : 0 < δ) (k D : ℕ → ℕ) (hD : admissible D)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ (c : (n : ℕ) → Finset (Edge (Fin n)) → ℝ) (B : ℝ), ∀ᶠ n in atTop,
        uniform (expansion (degreeFamily (D n)) (c n)) = 0 ∧
        uniform (fun x => (expansion (degreeFamily (D n)) (c n) x)^2) ≤ B ∧
        ∀ x, (graph x).Colorable (k n) → 1 ≤ expansion (degreeFamily (D n)) (c n) x :=
  extend_to_larger_colors (fun _ => theorem_one_one) hδ k D hD hk

end PlantedColoring.Paper
