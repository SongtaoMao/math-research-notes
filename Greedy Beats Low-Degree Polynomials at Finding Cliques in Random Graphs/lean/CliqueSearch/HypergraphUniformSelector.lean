import CliqueSearch.HypergraphCapacity
import CliqueSearch.Gate
import CliqueSearch.HypergraphOverlap

/-! Polynomial realization of the ordinary hypergraph block selector. -/
noncomputable section
namespace CliqueSearch.Hypergraph.Uniform
open CliqueSearch.Hypergraph MvPolynomial Classical
open scoped BigOperators

def edgeValue {r n : ℕ} (g : UniformGraph r n) (e : UniformEdge (Fin n) r) : ℝ :=
  if g e then 1 else 0

def monomial {n : ℕ} (r : ℕ) (S : Finset (Fin n)) : MvPolynomial (UniformEdge (Fin n) r) ℝ :=
  ∏ e ∈ inducedEdges S r, (1-X e)

theorem monomial_degree {n : ℕ} (r : ℕ) (S : Finset (Fin n)) :
    (monomial r S).totalDegree ≤ S.card.choose r := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _e ∈ inducedEdges S r, 1 := Finset.sum_le_sum fun e _ => (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

theorem eval_monomial {r n : ℕ} (G : UniformGraph r n) (S : Finset (Fin n)) :
    eval (edgeValue G) (monomial r S) = if G ∈ absentOn (inducedEdges S r) then 1 else 0 := by
  classical
  simp only [monomial,map_prod,map_sub,map_one,eval_X]
  by_cases h : G ∈ absentOn (inducedEdges S r)
  · rw [if_pos h]
    exact Finset.prod_eq_one fun e he => by simp [edgeValue,h e he]
  · rw [if_neg h]
    simp only [absentOn,Set.mem_ofPred_eq,not_forall] at h
    obtain ⟨e,he,hh⟩ := h
    exact Finset.prod_eq_zero he (by simp [edgeValue,Bool.eq_true_of_not_eq_false hh])

def countPoly {n : ℕ} (r : ℕ) (A : Finset (Finset (Fin n))) : MvPolynomial (UniformEdge (Fin n) r) ℝ :=
  ∑ S ∈ A, monomial r S

open Classical in
def counted {r n : ℕ} (G : UniformGraph r n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter (fun S => G ∈ absentOn (inducedEdges S r))

theorem eval_countPoly {r n : ℕ} (G : UniformGraph r n) (A : Finset (Finset (Fin n))) :
    eval (edgeValue G) (countPoly r A) = ((counted G A).card : ℝ) := by
  classical
  simp [countPoly, map_sum, eval_monomial, counted, Finset.sum_boole]

theorem countPoly_degree {n s : ℕ} (r : ℕ) {A : Finset (Finset (Fin n))}
    (h : ∀ S ∈ A, S.card = s) :
    (countPoly r A).totalDegree ≤ s.choose r := by
  apply totalDegree_finsetSum_le
  intro S hS
  simpa [h S hS] using monomial_degree r S

open Classical in
def prefixPoly {n B : ℕ} (r : ℕ) (A : Fin B → Finset (Finset (Fin n))) (b : Fin B) :
    MvPolynomial (UniformEdge (Fin n) r) ℝ := ∑ j ∈ Finset.univ.filter (· < b), countPoly r (A j)

open Classical in
/-- Each vertex takes the weight of its unique block, times its candidate count. -/
def scorePoly {n B : ℕ} (r : ℕ) (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (v : Fin n) : MvPolynomial (UniformEdge (Fin n) r) ℝ :=
  let b := owner v
  countPoly r ((A b).filter (v ∈ ·)) * weightPoly (prefixPoly r A b) (b.val * rate)

theorem scorePoly_degree {n B s : ℕ} (r : ℕ) (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (h : ∀ b S, S ∈ A b → S.card = s) (v : Fin n) :
    (scorePoly r A owner rate v).totalDegree ≤ 6*s.choose r := by
  classical
  have hp : (prefixPoly r A (owner v)).totalDegree ≤ s.choose r :=
    totalDegree_finsetSum_le (fun j _ => countPoly_degree r (h j))
  have hu : (countPoly r ((A (owner v)).filter (v ∈ ·))).totalDegree ≤ s.choose r :=
    countPoly_degree r (fun S hS => h _ _ (Finset.mem_filter.mp hS).1)
  have hw := weightPoly_degree _ ((owner v).val * rate) hp
  unfold scorePoly
  exact (totalDegree_mul _ _).trans (by omega)

/-- The score vector determined by a fixed choice of retained sets. -/
def blockScore {r n B : ℕ} (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (G : UniformGraph r n) (v : Fin n) : ℝ :=
  eval (edgeValue G) (scorePoly r A owner rate v)

private theorem counted_filter_vertex {r n : ℕ} (G : UniformGraph r n) (A : Finset (Finset (Fin n)))
    (v : Fin n) :
    counted G (A.filter (v ∈ ·)) = (counted G A).filter (v ∈ ·) := by
  classical
  ext S
  simp [counted, and_right_comm]

open Classical in
/-- On the event that the first occupied block has a unique retained clique, the
    polynomial selects that clique and gives every other vertex a nonpositive score. -/
theorem blockScore_selects {r n B : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (rate : ℝ) (G : UniformGraph r n) (b : Fin B) (S : Finset (Fin n))
    (hblocks : ∀ j T, T ∈ A j → ∀ v ∈ T, owner v = j)
    (hbefore : ∀ j < b, counted G (A j) = ∅)
    (hone : counted G (A b) = {S}) :
    (∀ v ∈ S, blockScore A owner rate G v = 1) ∧
    (∀ v ∉ S, blockScore A owner rate G v ≤ 0) := by
  classical
  have hmem : S ∈ counted G (A b) := by simp [hone]
  have retained := (Finset.mem_filter.mp hmem).1
  have prefixZero (c : Fin B) (hc : c ≤ b) :
      eval (edgeValue G) (prefixPoly r A c) = 0 := by
    simp only [prefixPoly, map_sum, eval_countPoly]
    apply Finset.sum_eq_zero
    intro j hj
    have hjb := lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hc
    simp [hbefore _ hjb]
  have prefixPos (c : Fin B) (hc : b < c) :
      1 ≤ eval (edgeValue G) (prefixPoly r A c) := by
    simp only [prefixPoly, map_sum, eval_countPoly]
    have hbmem : b ∈ Finset.univ.filter (· < c) := by simp [hc]
    have hsum := Finset.single_le_sum (f := fun j => ((counted G (A j)).card : ℝ))
      (fun j _ => Nat.cast_nonneg _) hbmem
    simpa [hone] using hsum
  constructor
  · intro v hv
    have ho := hblocks b S retained v hv
    simp [blockScore, scorePoly, ho, eval_countPoly, counted_filter_vertex, hone, Finset.filter_singleton, hv,
      eval_weightPoly_zero _ _ _ (prefixZero b le_rfl)]
  · intro v hv
    rcases lt_trichotomy (owner v) b with h | h | h
    · simp [blockScore, scorePoly, eval_countPoly, counted_filter_vertex, hbefore _ h]
    · simp [blockScore, scorePoly, h, eval_countPoly, counted_filter_vertex, hone, Finset.filter_singleton, hv]
    · change eval (edgeValue G) (_ * _) ≤ 0
      rw [map_mul, eval_countPoly]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (eval_weightPoly_nonpos _ _ _ (prefixPos _ h))

theorem blockScore_energy_le {r n B s : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (rate : ℝ) (G : UniformGraph r n)
    (hs : ∀ b S, S ∈ A b → S.card = s) :
    energy (blockScore A owner rate G) ≤ s * ∑ b : Fin B, ((counted G (A b)).card : ℝ)^2 *
      (blockWeight (1+b.val*rate) (eval (edgeValue G) (prefixPoly r A b)))^2 := by
  classical
  let W := fun b : Fin B => blockWeight (1+b.val*rate) (eval (edgeValue G) (prefixPoly r A b))
  let U := fun b (v : Fin n) => (((counted G (A b)).filter (v ∈ ·)).card : ℝ)
  have hscore (v : Fin n) : blockScore A owner rate G v = U (owner v) v * W (owner v) := by
    simp [U, W, blockScore, scorePoly, eval_weightPoly, eval_countPoly, counted,
      Finset.filter_filter, and_comm]
  have hu (b) : ∑ v : Fin n, (U b v)^2 ≤ s*((counted G (A b)).card : ℝ)^2 :=
    vertex_count_energy _ (fun S h => hs b S (Finset.mem_filter.mp h).1)
  calc
    _ = ∑ v : Fin n, (U (owner v) v)^2*(W (owner v))^2 := by simp [energy, hscore, mul_pow]
    _ ≤ ∑ v : Fin n, ∑ b : Fin B, (U b v)^2*(W b)^2 := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
        mul_nonneg (sq_nonneg (U b v)) (sq_nonneg (W b))) (Finset.mem_univ (owner v))
    _ = ∑ b : Fin B, (∑ v : Fin n, (U b v)^2)*(W b)^2 := by
      rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ b : Fin B, (s*((counted G (A b)).card : ℝ)^2)*(W b)^2 :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hu b) (sq_nonneg _))
    _ = _ := by simp [W, Finset.mul_sum, mul_assoc]

end CliqueSearch.Hypergraph.Uniform
