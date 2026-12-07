import CliqueSearch.Model
import CliqueSearch.Projection
import CliqueSearch.Rounding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology

/-! The convex hull of the indicators of cliques of size at most a given cap. -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace CliqueSearch

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cliqueVector {n : ℕ} (S : Finset (Fin n)) : Point n :=
  WithLp.toLp 2 fun i => if i ∈ S then 1 else 0

def cappedHull {n : ℕ} (G : Graph n) (m : ℕ) : Set (Point n) :=
  convexHull ℝ (cliqueVector '' {S : Finset (Fin n) | G.IsClique (S : Set _) ∧ S.card ≤ m})

theorem cliqueVector_mem {n m : ℕ} {G : Graph n} {S : Finset (Fin n)}
    (hS : G.IsClique (S : Set _)) (hm : S.card ≤ m) : cliqueVector S ∈ cappedHull G m :=
  subset_convexHull ℝ _ ⟨S, ⟨hS, hm⟩, rfl⟩

theorem hull_nonedge {n m : ℕ} {G : Graph n} {g : Point n} (hg : g ∈ cappedHull G m)
    {i j : Fin n} (hij : i ≠ j) (he : ¬ G.Adj i j) : g i + g j ≤ 1 := by
  apply (convexHull_min (t := {v : Point n | v i + v j ≤ 1}) ?_ ?_) hg
  · rintro _ ⟨S, ⟨hS, _⟩, rfl⟩
    change (if i ∈ S then (1:ℝ) else 0) + (if j ∈ S then 1 else 0) ≤ 1
    by_cases hi : i ∈ S
    · have hj : j ∉ S := fun h => he (hS hi h hij)
      simp [hi, hj]
    · split_ifs <;> simp_all
  · intro x hx y hy a b ha hb hab
    change a*(x i) + b*(y i) + (a*(x j) + b*(y j)) ≤ 1
    change x i + x j ≤ 1 at hx
    change y i + y j ≤ 1 at hy
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy)]

theorem exists_capped_projection {n : ℕ} (G : Graph n) (m : ℕ) (v : Point n) :
    ∃ g ∈ cappedHull G m, ‖v-g‖ = ⨅ x : cappedHull G m, ‖v-(x : Point n)‖ := by
  have hne : (cappedHull G m).Nonempty :=
    ⟨cliqueVector ∅, cliqueVector_mem (by simp) (by simp)⟩
  apply exists_norm_eq_iInf_of_complete_convex hne _ (convex_convexHull ℝ _) v
  exact (((Set.toFinite _).image cliqueVector).isClosed_convexHull ℝ).isComplete

def cappedProjection {n : ℕ} (G : Graph n) (m : ℕ) (v : Point n) : Point n :=
  (exists_capped_projection G m v).choose

theorem cappedProjection_mem {n : ℕ} (G : Graph n) (m : ℕ) (v : Point n) :
    cappedProjection G m v ∈ cappedHull G m := (exists_capped_projection G m v).choose_spec.1

theorem cappedProjection_test {n : ℕ} (G : Graph n) (m : ℕ) (v : Point n)
    {S : Finset (Fin n)} (hS : G.IsClique (S : Set _)) (hm : S.card ≤ m) :
    ∑ i, (v i - cappedProjection G m v i) *
      ((if i ∈ S then 1 else 0) - cappedProjection G m v i) ≤ 0 := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _)
    (cappedProjection_mem G m v)).mp (exists_capped_projection G m v).choose_spec.2
    (cliqueVector S) (cliqueVector_mem hS hm)
  simpa [PiLp.inner_apply, RCLike.inner_apply, PiLp.sub_apply, cliqueVector, mul_comm] using h

/-- A success in this size range leaves a positive fraction of the rounded vertices
above the threshold after projecting onto the actual graph-dependent convex hull. -/
theorem many_above_cappedProjection {n s k m : ℕ} {G : Graph n} {y : Fin n → ℝ}
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : b < 1) (hs : success G y s τ)
    (hsk : s ≤ k) (hlo : k ≤ (rounded G y).card) (hhi : (rounded G y).card ≤ m) :
    (1-τ/(4*(1-b)^2))*(k : ℝ) ≤ ((above b
      (fun i => cappedProjection G m (WithLp.toLp 2 (fun j => clip (y j))) i)).card : ℝ) :=
  many_above_of_success hτ hb hs hsk hlo
    (cappedProjection_test G m (WithLp.toLp 2 fun i => clip (y i)) (rounded_isClique G y) hhi)

end CliqueSearch
