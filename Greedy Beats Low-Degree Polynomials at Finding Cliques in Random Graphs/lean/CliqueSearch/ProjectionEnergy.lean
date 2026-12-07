import CliqueSearch.Deletion
import CliqueSearch.EdgeCharge
import CliqueSearch.CliqueNumber

/-! Total influence of the projection onto the graph-dependent capped clique hull. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Sym2
namespace CliqueSearch
open BiasedCube

theorem present_average {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ)
    (e : E) (h : (E → Bool) → ℝ) :
    p * mean p (fun x => h (Function.update x e true)) =
      mean p (fun x => if x e then h x else 0) := by
  rw [mean_split p e, mean_split p e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hbit (b : Bool) : paste e y b e = b := by simp [paste]
  simp only [Fintype.sum_bool, hbit, update_paste, weight, ↓reduceIte, Bool.false_eq_true,
    mul_zero, add_zero]
  ring

theorem graphOfBits_delete {n : ℕ} (x : Edge n → Bool) (e : Edge n) :
    graphOfBits (Function.update x e false) = (graphOfBits x).deleteEdges {e.1} := by
  apply (graphCubeEquiv n).injective
  change graphBits (graphOfBits _) = graphBits _
  rw [show ∀ y : Edge n → Bool, graphBits (graphOfBits y) = y from (graphCubeEquiv n).right_inv]
  funext d
  apply Bool.eq_iff_iff.mpr
  by_cases he : d = e
  · subst d
    simp [SimpleGraph.edgeSet_deleteEdges]
  · have hd : d.1 ≠ e.1 := fun h => he (Subtype.ext h)
    simp [Function.update_of_ne he, SimpleGraph.edgeSet_deleteEdges, hd]

def vectorInfluence {n : ℕ} (p : ℝ) (v : Graph n → Point n) : ℝ :=
  ∑ e : Edge n, p*(1-p) * mean p (fun x =>
    ‖v (graphOfBits (Function.update x e true)) - v (graphOfBits (Function.update x e false))‖^2)

theorem vectorInfluence_coordinates {n : ℕ} (p : ℝ) (v : Graph n → Point n) :
    vectorInfluence p v = ∑ i, ∑ e, edgeInfluence p e (fun x => v (graphOfBits x) i) := by
  unfold vectorInfluence edgeInfluence delta
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, expect_finsum, Finset.mul_sum]

def projected {n : ℕ} (m : ℕ) (v : Graph n → Point n) (G : Graph n) : Point n :=
  cappedProjection G m (v G)

/-- Average the deletion inequality over all present edges, using a single clique
mixture per graph for the entire sum. -/
theorem projection_influence_clique_number {n : ℕ} (p : unitInterval) (m : ℕ) (v : Graph n → Point n)
    (hv : ∀ G i, v G i ≤ 1) :
    vectorInfluence (p:ℝ) (projected m v) ≤ vectorInfluence (p:ℝ) v +
      2*(1-(p:ℝ))*(∫ G, (((min m (restrictedCliqueNum G Finset.univ)).choose 2:ℕ):ℝ)
        ∂SimpleGraph.binomialRandom (Fin n) p) := by
  classical
  let M (x : Edge n → Bool) := (exists_cliqueMixture (cappedProjection_mem (graphOfBits x) m
    (v (graphOfBits x)))).some
  let r (x : Edge n → Bool) (e : Sym2 (Fin n)) :=
    ∑ j, if e ∈ cliquePairs ((M x).sets j) then (M x).weight j else 0
  let cost (f : Graph n → Point n) (e : Edge n) (x : Edge n → Bool) :=
    ‖f (graphOfBits x) - f (graphOfBits (Function.update x e false))‖^2
  have hd (x : Edge n → Bool) (e : Edge n) :
      cost (projected m v) e x ≤ cost v e x + 2*r x e.1 := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using he
      simp only [cost, projected, graphOfBits_delete]
      let H := (graphOfBits x).deleteEdges {s(a,b)}
      have h := (M x).projection_delete (graphOfBits x) a b (v (graphOfBits x)) (v H) (hv H a)
      simpa [CliqueMixture.pairMass, r, mk_mem_cliquePairs, hab, mul_ite] using h
  have hr (x : Edge n → Bool) (e : Sym2 (Fin n)) : 0 ≤ r x e :=
    Finset.sum_nonneg fun j _ => by split <;> simp [(M x).nonneg]
  let Mmax := fun x : Edge n → Bool => min m (restrictedCliqueNum (graphOfBits x) Finset.univ)
  have cap (x : Edge n → Bool) :
      (∑ e : Edge n, if x e then r x e.1 else 0) ≤ (((Mmax x).choose 2 : ℕ):ℝ) := by
    calc
      _ ≤ ∑ e : Edge n, r x e.1 := Finset.sum_le_sum fun e _ => by cases x e <;> simp [hr]
      _ ≤ ∑ e : Sym2 (Fin n), r x e := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun e : Sym2 (Fin n) => ¬e.IsDiag)
          (fun e => by simp) (r x)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hr x e)
      _ = _ := (M x).sum_edgeMass
      _ ≤ ∑ j, (M x).weight j * (((Mmax x).choose 2:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ ((M x).nonneg j)
        exact_mod_cast Nat.choose_le_choose 2 (le_min ((M x).feasible j).2
          (clique_card_le_restricted (Finset.subset_univ _) ((M x).feasible j).1))
      _ = _ := by rw [← Finset.sum_mul,(M x).normalized,one_mul]
  have repr (f : Graph n → Point n) :
      vectorInfluence (p:ℝ) f = (1-(p:ℝ)) * mean (p:ℝ) (fun x =>
        ∑ e : Edge n, if x e then cost f e x else 0) := by
    rw [expect_finsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← present_average]
    simp only [cost, Function.update_idem]
    ring
  rw [repr, repr]
  have hmean := expect_le p.2.1 p.2.2 (f := fun x => ∑ e, if x e then cost (projected m v) e x else 0)
    (g := fun x => (∑ e, if x e then cost v e x else 0) + 2*(((Mmax x).choose 2 : ℕ):ℝ)) (fun x => by
      calc
        _ ≤ ∑ e : Edge n, ((if x e then cost v e x else 0) + 2*(if x e then r x e.1 else 0)) := by
          apply Finset.sum_le_sum
          intro e _
          cases x e <;> simp [hd]
        _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [cap x])
  have addMean (f h : (Edge n → Bool) → ℝ) :
      mean (p:ℝ) (fun x => f x+2*h x) = mean (p:ℝ) f+2*mean (p:ℝ) h := by
    rw [← expect_mul]; simp only [mean,mul_add,Finset.sum_add_distrib]
  rw [addMean] at hmean
  rw [integral_eq_cube_mean]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr p.2.2)
    _ = _ := by dsimp [Mmax]; ring

/-- Uniform cap used for the dyadic size estimate. -/
theorem projection_influence_le {n : ℕ} (p : unitInterval) (m : ℕ) (v : Graph n → Point n)
    (hv : ∀ G i, v G i ≤ 1) :
    vectorInfluence (p:ℝ) (projected m v) ≤ vectorInfluence (p:ℝ) v +
      2*(1-(p:ℝ))*((m.choose 2 : ℕ):ℝ) := by
  apply (projection_influence_clique_number p m v hv).trans
  apply add_le_add_right
  have h (G : Graph n) : (((min m (restrictedCliqueNum G Finset.univ)).choose 2:ℕ):ℝ) ≤
      ((m.choose 2:ℕ):ℝ) := by exact_mod_cast Nat.choose_le_choose 2 (min_le_left _ _)
  let : MeasurableSingletonClass (Graph n) := ⟨fun G => by
    simpa [Set.preimage,SimpleGraph.edgeSet_inj] using SimpleGraph.measurable_edgeSet
      (MeasurableSet.singleton G.edgeSet)⟩
  have hi := integral_mono (μ:=SimpleGraph.binomialRandom (Fin n) p)
    Integrable.of_finite (integrable_const _) h
  exact mul_le_mul_of_nonneg_left (by simpa using hi) (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.2))

def clipped {n : ℕ} (f : Score n) (G : Graph n) : Point n :=
  WithLp.toLp 2 (fun i => clip (f G i))

theorem clip_sq_change (x y : ℝ) : (clip x-clip y)^2 ≤ 4*(x-y)^2 := by
  have hmax : |max 0 (2*x-1) - max 0 (2*y-1)| ≤ |2*x-1-(2*y-1)| := by
    simpa using abs_max_sub_max_le_max (0:ℝ) (2*x-1) 0 (2*y-1)
  have hmin : |clip x - clip y| ≤ |max 0 (2*x-1) - max 0 (2*y-1)| := by
    simpa [clip] using abs_min_sub_min_le_max (1:ℝ) (max 0 (2*x-1)) 1 (max 0 (2*y-1))
  have h := sq_le_sq.mpr (hmin.trans hmax)
  linarith only [h, show (2*x-1-(2*y-1))^2 = 4*(x-y)^2 by ring]

theorem clipped_influence_le {n D : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ) < 1) (f : Score n) (hf : HasDegree D f) :
    vectorInfluence (p:ℝ) (clipped f) ≤ 4 * ((D:ℝ) * ∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p) := by
  have pq := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  rw [vectorInfluence_coordinates]
  calc
    _ ≤ ∑ i, ∑ e, 4 * edgeInfluence (p:ℝ) e (fun x => f (graphOfBits x) i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro e _
      unfold edgeInfluence
      rw [mul_left_comm (4:ℝ), ← expect_mul (p:ℝ) 4]
      apply mul_le_mul_of_nonneg_left _ pq
      apply expect_le p.2.1 p.2.2
      intro x
      exact clip_sq_change (f (graphOfBits (Function.update x e true)) i)
        (f (graphOfBits (Function.update x e false)) i)
    _ = 4 * ∑ i, fourierInfluence (p:ℝ) (fun x => f (graphOfBits x) i) := by
      simp only [← Finset.mul_sum, total_edgeInfluence_eq hp h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (graph_totalInfluence_le_degree hf p hp h1) (by norm_num)

/-- Equation (15) before averaging over the independent seed. -/
theorem projected_influence_at_scale {n D : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ) < 1) (k : ℕ) (f : Score n) (hf : HasDegree D f) :
    vectorInfluence (p:ℝ) (projected (2*k) (clipped f)) ≤
      4 * ((D:ℝ) * (∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p) + (k:ℝ)^2) := by
  have h := projection_influence_le p (2*k) (clipped f)
    (fun G i => show clip (f G i) ≤ 1 from min_le_left _ _)
  have hchoose : 2 * ((((2*k).choose 2) : ℕ):ℝ) ≤ 4*(k:ℝ)^2 := by
    have hc := Nat.choose_two_right (2*k)
    have hm : 2 * (2*k).choose 2 ≤ (2*k)*(2*k) := by
      rw [hc]
      exact (Nat.mul_div_le (2*k*((2*k)-1)) 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast (by nlinarith [hm] : 2 * (2*k).choose 2 ≤ 4*k^2)
  have hq := mul_le_mul_of_nonneg_right (by linarith [p.2.1] : 2*(1-(p:ℝ)) ≤ 2)
    (Nat.cast_nonneg ((2*k).choose 2) (α := ℝ))
  linarith [clipped_influence_le p hp h1 f hf]

end CliqueSearch
