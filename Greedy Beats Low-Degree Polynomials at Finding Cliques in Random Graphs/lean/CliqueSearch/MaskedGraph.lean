import CliqueSearch.Mask
import CliqueSearch.EndpointRows

/-! Restrict a clique score to the vertices of an induced random subgraph.
The other vertices have zero score, so all graphs can use the original labels. -/
noncomputable section
open scoped BigOperators
namespace CliqueSearch
open BiasedCube

def interiorEdges {n : ℕ} (m : Fin n → Bool) : Finset (Edge n) :=
  Finset.univ.filter fun e => ∀ i ∈ e.1.toFinset, m i = true

def maskPoint {n : ℕ} (m : Fin n → Bool) : Point n →ₗ[ℝ] Point n where
  toFun v := WithLp.toLp 2 (fun i => if m i then v i else 0)
  map_add' v w := by ext i; by_cases h : m i = true <;> simp [h]
  map_smul' c v := by ext i; by_cases h : m i = true <;> simp [h]

@[simp] theorem maskPoint_apply {n : ℕ} (m : Fin n → Bool) (v : Point n) (i : Fin n) :
    maskPoint m v i = if m i then v i else 0 := rfl

/-- The exterior bits are fixed at y; only edges with both endpoints in the mask
come from the new graph. -/
def maskedScore {n : ℕ} (m : Fin n → Bool) (y : Edge n → Bool)
    (f : Graph n → Point n) (G : Graph n) : Point n :=
  maskPoint m (f (graphOfBits (retain (interiorEdges m) (graphBits G) y)))

@[simp] theorem maskedScore_bits {n : ℕ} (m : Fin n → Bool) (y : Edge n → Bool)
    (f : Graph n → Point n) (x : Edge n → Bool) (i : Fin n) :
    maskedScore m y f (graphOfBits x) i =
      if m i then f (graphOfBits (retain (interiorEdges m) x y)) i else 0 := by
  have hx : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv x
  simp only [maskedScore, maskPoint_apply, hx]

theorem maskedScore_mem {n k : ℕ} (m : Fin n → Bool) (y : Edge n → Bool)
    (f : Graph n → Point n) (hf : ∀ G, f G ∈ cappedHull G k) (G : Graph n) :
    maskedScore m y f G ∈ cappedHull G k := by
  let H := graphOfBits (retain (interiorEdges m) (graphBits G) y)
  apply (convexHull_min (t := maskPoint m ⁻¹' cappedHull G k) ?_
    ((convex_convexHull ℝ _).linear_preimage (maskPoint m))) (hf H)
  rintro _ ⟨S, ⟨hS, hcard⟩, rfl⟩
  let T := S.filter (fun i => m i = true)
  have hind : maskPoint m (cliqueVector S) = cliqueVector T := by
    ext i
    by_cases hm : m i = true <;> simp [T, cliqueVector, hm, maskPoint]
  change maskPoint m (cliqueVector S) ∈ cappedHull G k
  rw [hind]
  apply cliqueVector_mem _ ((Finset.card_filter_le _ _).trans hcard)
  intro i hi j hj hij
  obtain ⟨hi, hmi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hmj⟩ := Finset.mem_filter.mp hj
  let e := edgeBetween i j hij
  have hin : e ∈ interiorEdges m := by
    simp [e,edgeBetween,interiorEdges,hmi,hmj]
  have hadj : e.1 ∈ H.edgeSet := hS hi hj hij
  have hh := (mem_graphOfBits _ e).mp hadj
  exact (graphBits_true G e).mp (by simpa [retain,hin] using hh)

namespace BiasedCube
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Mixing two independent samples by a fixed set of coordinates preserves
the biased product law. -/
theorem mean_retain {p : ℝ} (hp : 0 < p) (h1 : p < 1) (B : Finset E)
    (f : (E → Bool) → ℝ) :
    mean p (fun y => mean p (fun x => f (retain B x y))) = mean p f := by
  have hxy (x y : E → Bool) : retain B x y = retain (Finset.univ \ B) y x := by
    funext e
    by_cases h : e ∈ B <;> simp [retain,h]
  simp_rw [hxy]
  change mean p (revealed p (Finset.univ \ B) f) = mean p f
  simpa [coeff, character] using coeff_revealed hp h1 (Finset.univ \ B) f ∅

theorem mean_constant (p c : ℝ) : mean p (fun _ : E → Bool => c) = c := by
  have h := expect_mul (E := E) p c (fun _ => 1)
  simpa [mean_one] using h

/-- Averaging a coordinate derivative over the frozen exterior recovers the
original derivative exactly for retained coordinates and zero for the others. -/
theorem mean_frozen_edge {p : ℝ} (hp : 0 < p) (h1 : p < 1) (B : Finset E)
    (e : E) (f : (E → Bool) → ℝ) :
    mean p (fun y => edgeInfluence p e (fun x => f (retain B x y))) =
      if e ∈ B then edgeInfluence p e f else 0 := by
  have hup {b : Bool} (x y : E → Bool) : retain B (Function.update x e b) y =
      if e ∈ B then Function.update (retain B x y) e b else retain B x y := by
    funext i
    by_cases he : e ∈ B <;> by_cases hi : i ∈ B <;> by_cases h : i=e <;>
      simp_all [retain,Function.update]
  by_cases he : e ∈ B
  · simp only [if_pos he,edgeInfluence,delta,hup]
    rw [expect_mul]
    congr 1
    exact mean_retain hp h1 B (fun z => (delta e f z)^2)
  · simp [he,edgeInfluence,delta,hup,mean_constant]

end BiasedCube
end CliqueSearch
