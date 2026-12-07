import CliqueSearch.CliqueHull
import CliqueSearch.Overlap
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Deleting one endpoint in each affected clique gives a comparison point in
the smaller hull, using the same distribution on cliques for every edge. -/
noncomputable section
open scoped BigOperators Sym2
namespace CliqueSearch

structure CliqueMixture {n : ℕ} (G : Graph n) (m : ℕ) (g : Point n) where
  index : Type
  [finiteIndex : Fintype index]
  weight : index → ℝ
  sets : index → Finset (Fin n)
  nonneg : ∀ j, 0 ≤ weight j
  normalized : ∑ j, weight j = 1
  feasible : ∀ j, G.IsClique (sets j : Set _) ∧ (sets j).card ≤ m
  represents : ∑ j, weight j • cliqueVector (sets j) = g

attribute [instance] CliqueMixture.finiteIndex

theorem exists_cliqueMixture {n m : ℕ} {G : Graph n} {g : Point n}
    (hg : g ∈ cappedHull G m) : Nonempty (CliqueMixture G m g) := by
  obtain ⟨ι, inst, w, z, hw, hw1, hz, heq⟩ := mem_convexHull_iff_exists_fintype.mp hg
  choose S hS hv using hz
  exact ⟨{ index := ι, finiteIndex := inst, weight := w, sets := S,
           nonneg := hw, normalized := hw1, feasible := hS,
           represents := by simpa only [hv] using heq }⟩

def removeEndpoint {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if b ∈ S then S.erase a else S

theorem removeEndpoint_subset {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    removeEndpoint a b S ⊆ S := by
  unfold removeEndpoint
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

theorem removeEndpoint_clique {n : ℕ} {G : Graph n} {S : Finset (Fin n)}
    (a b : Fin n) (hS : G.IsClique (S : Set _)) :
    (G.deleteEdges {s(a,b)}).IsClique (removeEndpoint a b S : Set _) := by
  intro i hi j hj hij
  have hi' := removeEndpoint_subset a b S hi
  have hj' := removeEndpoint_subset a b S hj
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hS hi' hj' hij, ?_⟩
  intro h
  have he : s(i,j) = s(a,b) := h
  rcases Sym2.eq_iff.mp he with he | he
  · obtain ⟨rfl,rfl⟩ := he
    simp [removeEndpoint, hj'] at hi
  · obtain ⟨rfl,rfl⟩ := he
    simp [removeEndpoint, hi'] at hj

theorem cliqueVector_remove {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    cliqueVector (removeEndpoint a b S) =
    cliqueVector S - (if a ∈ S ∧ b ∈ S then (1:ℝ) else 0) • EuclideanSpace.single a 1 := by
  ext i
  by_cases hb : b ∈ S <;> by_cases ha : a ∈ S <;> by_cases hi : i = a <;>
    simp [cliqueVector, removeEndpoint, hb, ha, hi, PiLp.sub_apply]

def CliqueMixture.pairMass {n m : ℕ} {G : Graph n} {g : Point n}
    (M : CliqueMixture G m g) (a b : Fin n) :=
  ∑ j, M.weight j * (if a ∈ M.sets j ∧ b ∈ M.sets j then (1:ℝ) else 0)

theorem CliqueMixture.corrected_mem {n m : ℕ} {G : Graph n} {g : Point n}
    (M : CliqueMixture G m g) (a b : Fin n) :
    g - M.pairMass a b • EuclideanSpace.single a 1 ∈ cappedHull (G.deleteEdges {s(a,b)}) m := by
  refine mem_convexHull_of_exists_fintype M.weight (fun j => cliqueVector (removeEndpoint a b (M.sets j)))
    M.nonneg M.normalized (fun j => ⟨_, ⟨removeEndpoint_clique a b (M.feasible j).1,
      (Finset.card_le_card (removeEndpoint_subset a b _)).trans (M.feasible j).2⟩,rfl⟩) ?_
  simp only [cliqueVector_remove, smul_sub, Finset.sum_sub_distrib, M.represents,
    smul_smul, ← Finset.sum_smul, CliqueMixture.pairMass]

/-- Adding the masses of all affected edges counts exactly the unordered pairs in
the clique drawn from this one mixture. -/
theorem CliqueMixture.sum_edgeMass {n m : ℕ} {G : Graph n} {g : Point n}
    (M : CliqueMixture G m g) :
    (∑ e : Sym2 (Fin n), ∑ j, if e ∈ cliquePairs (M.sets j) then M.weight j else 0)
      = ∑ j, M.weight j * (((M.sets j).card.choose 2 : ℕ) : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

theorem CliqueMixture.edgeMass_budget {n m : ℕ} {G : Graph n} {g : Point n}
    (M : CliqueMixture G m g) :
    (∑ e : Sym2 (Fin n), ∑ j, if e ∈ cliquePairs (M.sets j) then M.weight j else 0)
      ≤ ((m.choose 2 : ℕ) : ℝ) := by
  rw [M.sum_edgeMass]
  calc
    _ ≤ ∑ j, M.weight j * ((m.choose 2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (M.nonneg j)
      exact_mod_cast Nat.choose_le_choose 2 (M.feasible j).2
    _ = _ := by rw [← Finset.sum_mul, M.normalized, one_mul]

theorem hull_mono_graph {n m : ℕ} {G H : Graph n} (h : G ≤ H) :
    cappedHull G m ⊆ cappedHull H m := by
  apply convexHull_mono
  rintro _ ⟨S, ⟨hS, hcard⟩, rfl⟩
  exact ⟨S, ⟨SimpleGraph.IsClique.mono h hS, hcard⟩, rfl⟩

theorem hull_coord_nonneg {n m : ℕ} {G : Graph n} {g : Point n}
    (hg : g ∈ cappedHull G m) (a : Fin n) : 0 ≤ g a := by
  apply (convexHull_min (t := {v : Point n | 0 ≤ v a}) ?_ ?_) hg
  · rintro _ ⟨S, _, rfl⟩
    change 0 ≤ if a ∈ S then (1:ℝ) else 0
    split <;> norm_num
  · intro x hx y hy u v hu hv _
    change 0 ≤ u * x a + v * y a
    exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

theorem CliqueMixture.projection_delete {n m : ℕ} (G : Graph n) (a b : Fin n)
    (v₀ v₁ : Point n) (hv : v₁ a ≤ 1) (M : CliqueMixture G m (cappedProjection G m v₀)) :
    ‖cappedProjection G m v₀ - cappedProjection (G.deleteEdges {s(a,b)}) m v₁‖^2
      ≤ ‖v₀-v₁‖^2 + 2*M.pairMass a b := by
  let G₁ := G.deleteEdges {s(a,b)}
  have hg₁ := cappedProjection_mem G₁ m v₁
  have hr : 0 ≤ M.pairMass a b := Finset.sum_nonneg fun j _ =>
    mul_nonneg (M.nonneg j) (by split <;> norm_num)
  apply projection_move (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (cappedProjection_mem G m v₀) hg₁ (hull_mono_graph (G.deleteEdges_le _)) (M.corrected_mem a b)
    (exists_capped_projection G m v₀).choose_spec.2 (exists_capped_projection G₁ m v₁).choose_spec.2
  have hcoord : (v₁ - cappedProjection G₁ m v₁) a ≤ 1 :=
    sub_le_self _ (hull_coord_nonneg hg₁ a) |>.trans hv
  simpa [PiLp.inner_apply, RCLike.inner_apply, PiLp.smul_apply, PiLp.single_apply,
    EuclideanSpace.single, G₁] using mul_le_mul_of_nonneg_left hcoord hr

end CliqueSearch
