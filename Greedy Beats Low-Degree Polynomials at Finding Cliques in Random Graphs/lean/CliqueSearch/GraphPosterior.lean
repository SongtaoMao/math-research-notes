import CliqueSearch.Conditional
import CliqueSearch.EdgeCharge
import CliqueSearch.Bias

/-! # Posterior events on the incident edges of one vertex -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch
open BiasedCube

def incidentEdges {n : ℕ} (i : Fin n) : Finset (Edge n) :=
  Finset.univ.filter fun e => i ∈ e.1

def posteriorEvent {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i : Fin n)
    (x : Edge n → Bool) : Bool :=
  decide (a ≤ revealed p (incidentEdges i) (fun y => f (graphOfBits y) i) x)

def posteriorMass {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i : Fin n) : ℝ :=
  mean p (event (posteriorEvent p a f i))

def offCharge {n : ℕ} (p : ℝ) (f : Graph n → Point n) (i : Fin n) : ℝ :=
  ∑ d ∈ Finset.univ \ incidentEdges i, edgeInfluence p d (fun x => f (graphOfBits x) i)

end CliqueSearch
