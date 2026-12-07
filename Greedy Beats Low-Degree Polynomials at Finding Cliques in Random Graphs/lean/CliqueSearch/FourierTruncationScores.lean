import CliqueSearch.FourierTruncationPolynomial
import CliqueSearch.FourierTruncationCutoff
import CliqueSearch.GraphCube
import CliqueSearch.Overlap

/-! Deterministic graph scores from a fixed list of candidate cliques.
Each candidate contributes one at every one of its vertices when all its
edges are present. The output is the truncated polynomial for this count. -/

namespace CliqueSearch.FourierTruncation
open BiasedCube MvPolynomial MeasureTheory
open scoped BigOperators
noncomputable section

def edgeSupport {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  (cliquePairs S).subtype (fun e => ¬e.IsDiag)

@[simp] theorem mem_edgeSupport {n : ℕ} (S : Finset (Fin n)) (e : Edge n) :
    e ∈ edgeSupport S ↔ e.1 ∈ cliquePairs S := by classical simp [edgeSupport]

@[simp] theorem card_edgeSupport {n : ℕ} (S : Finset (Fin n)) :
    (edgeSupport S).card = S.card.choose 2 := by
  classical
  have f := Finset.card_subtype (s := cliquePairs S) (p := fun e => ¬e.IsDiag)
  rw [edgeSupport,f]
  rw [Finset.filter_true_of_mem (fun e he => cliquePairs_nondiag he),card_cliquePairs]

open Classical in
private theorem prod_bits_eq_clique {n : ℕ} (S : Finset (Fin n)) (x : Edge n → Bool) :
    (∏ e ∈ edgeSupport S, bit (x e)) = if (graphOfBits x).IsClique (S : Set (Fin n)) then 1 else 0 := by
  classical
  have hc : (graphOfBits x).IsClique (S : Set (Fin n)) ↔ ∀ e ∈ edgeSupport S, x e = true := by
    change (graphOfBits x) ∈ {G : Graph n | G.IsClique (S : Set (Fin n))} ↔ _
    rw [← contains_cliquePairs]
    constructor
    · intro h e he
      exact (mem_graphOfBits x e).1 (h _ ((mem_edgeSupport _ _).1 he))
    · intro h e he
      let d : Edge n := ⟨e,cliquePairs_nondiag he⟩
      exact (mem_graphOfBits x d).2 (h d ((mem_edgeSupport _ _).2 he))
  split_ifs with h
  · exact Finset.prod_eq_one fun e he => by simp [bit,(hc.mp h e he)]
  · have hn := mt hc.mpr h
    push Not at hn
    obtain ⟨e,he,hx⟩ := hn
    exact Finset.prod_eq_zero he (by simp [bit,hx])

variable {n : ℕ} {I : Type*} [Fintype I]

open Classical in
def coverCount (sets : I → Finset (Fin n)) (G : Graph n) (v : Fin n) : ℝ :=
  ∑ i, (if v ∈ sets i then (1:ℝ) else 0) *
    (if G.IsClique (sets i : Set (Fin n)) then 1 else 0)

private def vertexWeights (sets : I → Finset (Fin n)) (v : Fin n) (i : I) : ℝ :=
  (if v ∈ sets i then (1:ℝ) else 0) * (2:ℝ)^(-((edgeSupport (sets i)).card : ℤ))

def candidateCoefficients (sets : I → Finset (Fin n)) (v : Fin n) : Finset (Edge n) → ℝ :=
  amplitude (fun i => edgeSupport (sets i)) (vertexWeights sets v)

theorem full_count_walsh (sets : I → Finset (Fin n)) (v : Fin n) (x : Edge n → Bool) :
    coverCount sets (graphOfBits x) v = walsh (candidateCoefficients sets v) x := by
  classical
  unfold candidateCoefficients
  conv_rhs => enter [1,2]; rw [show vertexWeights sets v = (fun i => (if v ∈ sets i then (1:ℝ) else 0) * (2:ℝ)^(-((edgeSupport (sets i)).card : ℤ))) by funext i; simp [vertexWeights]]
  simpa only [coverCount,prod_bits_eq_clique] using
    weighted_clique_expansion (fun i => edgeSupport (sets i)) (fun i => if v ∈ sets i then (1:ℝ) else 0) x

def approxCount (sets : I → Finset (Fin n)) (D : ℕ) : Score n := fun G v =>
  eval (edgeValue G) (truncatedPolynomial D (candidateCoefficients sets v))

theorem approxCount_degree (sets : I → Finset (Fin n)) (D : ℕ) :
    HasDegree D (approxCount sets D) := fun v =>
  ⟨_, truncatedPolynomial_degree D (candidateCoefficients sets v), fun _ => rfl⟩

theorem approxCount_error (sets : I → Finset (Fin n)) (v : Fin n) (D t : ℕ)
    (ht : 0 < t) (hc : ∀ i, (sets i).card.choose 2 ≤ t) (hD : (t:ℝ)/2 ≤ D) :
    let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    (∫ G, (coverCount sets G v - approxCount sets D G v)^2 ∂SimpleGraph.binomialRandom (Fin n) p) ≤
      Real.exp (-2 * ((D:ℝ) - t/2)^2/t) *
        ∫ G, (coverCount sets G v)^2 ∂SimpleGraph.binomialRandom (Fin n) p := by
  classical
  dsimp only
  rw [integral_eq_cube_mean,integral_eq_cube_mean]
  simp_rw [full_count_walsh,approxCount,funext (edgeValue_graphOfBits _),eval_truncatedPolynomial]
  exact walsh_error_le (fun i => edgeSupport (sets i)) (vertexWeights sets v)
    (fun i => by dsimp [vertexWeights]; split_ifs <;> positivity) D t ht (by simpa using hc) hD

theorem approxCount_contraction (sets : I → Finset (Fin n)) (v : Fin n) (D : ℕ) :
    let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    (∫ G, (approxCount sets D G v)^2 ∂SimpleGraph.binomialRandom (Fin n) p) ≤
      ∫ G, (coverCount sets G v)^2 ∂SimpleGraph.binomialRandom (Fin n) p := by
  classical
  dsimp only
  rw [integral_eq_cube_mean,integral_eq_cube_mean]
  simp_rw [full_count_walsh,approxCount,funext (edgeValue_graphOfBits _),eval_truncatedPolynomial]
  rw [walsh_energy,walsh_energy]
  apply Finset.sum_le_sum
  intro A _
  by_cases h : A.card ≤ D <;> simp [cutoff,h,sq_nonneg]

end
end CliqueSearch.FourierTruncation
