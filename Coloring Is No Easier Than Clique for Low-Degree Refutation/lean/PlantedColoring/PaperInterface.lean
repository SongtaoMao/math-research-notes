import PlantedColoring.PolynomialBridge
import PlantedColoring.SingleIndependentSet
import PlantedColoring.GraphEncoding

/-! The tests in the two main results on the same space of graphs. -/
noncomputable section
open Filter MvPolynomial Finset
open scoped BigOperators
namespace PlantedColoring.PaperInterface
open Fourier PolynomialBridge GraphEncoding

/-- Quantitative second-moment bound for every centered polynomial of degree at most D. -/
theorem centered_projection {E : Type*} [Fintype E] [DecidableEq E]
    (P : Law E) (D : ℕ) (p : MvPolynomial E ℝ) (hd : p.totalDegree ≤ D)
    (hc : uniform (evaluate p) = 0) :
    (mean P (evaluate p))^2 ≤ uniform (fun x => (evaluate p x)^2) *
      (uniform (fun x => (projected P D x)^2)-1) := by
  have hx : expansion (degreeFamily D) (coefficients p) = evaluate p :=
    funext (polynomial_expansion p D hd)
  have hz := erase_constant_of_centered D (coefficients p) (by rw [hx]; exact hc)
  have he : expansion (nonconstantFamily D) (coefficients p) = evaluate p := hz.symm.trans hx
  rw [projected_energy,add_sub_cancel_left]
  simpa only [he] using (centered_mean_bound P (nonconstantFamily D) (coefficients p)
    (Finset.notMem_erase _ _)).2

open IndependentSets (Vertices edgeValue certificate singleCertificate radius)

/-- Read a rational polynomial on the very same labeled edge signs as the lower bound. -/
def score {n : ℕ} (p : MvPolynomial (Vertices n) ℚ) (x : Cube (GraphLaw.Edge (Fin n))) : ℝ :=
  eval (edgeValue (encode x)) p

theorem null_score {n : ℕ} (p : MvPolynomial (Vertices n) ℚ) :
    uniform (fun x => (score p x)^2) =
      (IndependentSets.nullMean n (fun G => (eval (edgeValue G) p)^2):ℝ) := by
  have h := same_expectation (fun G => (eval (edgeValue G) p)^2)
  push_cast at h
  exact h

/-- Proposition 4.1 and its single-independent-set variant use one null graph law. -/
theorem strong_on_cube {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      (∀ x, (GraphLaw.graph x).Colorable k → 1 ≤ score (certificate n k (radius k)) x) ∧
      uniform (fun x => (score (certificate n k (radius k)) x)^2) < τ ∧
      (∀ x (S : Vertices n), (GraphLaw.graph x).IsIndepSet (↑S : Set (Fin n)) → n/k ≤ S.card →
        1 ≤ score (singleCertificate n k (radius k)) x) ∧
      uniform (fun x => (score (singleCertificate n k (radius k)) x)^2) < τ := by
  filter_upwards [IndependentSets.uniform_strong hγ hτ] with n hn
  intro k hl hu
  obtain ⟨hf,hf2,hg,hg2⟩ := hn k hl hu
  refine ⟨?_,(null_score _).trans_lt hf2,?_,(null_score _).trans_lt hg2⟩
  · intro x h
    unfold score
    exact_mod_cast hf (encode x) ((same_graph x).symm ▸ h)
  · intro x S h hs
    unfold score
    exact_mod_cast hg (encode x) S ((IndependentSets.indepSet_iff_disjoint _ _).mp
      ((same_graph x).symm ▸ h)) hs

end PlantedColoring.PaperInterface
