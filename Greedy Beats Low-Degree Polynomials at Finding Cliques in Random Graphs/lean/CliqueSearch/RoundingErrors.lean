import CliqueSearch.Deletion
/-! Projection and counting for any clique used to repair a proposed set. -/
noncomputable section
namespace CliqueSearch
open scoped BigOperators RealInnerProductSpace

theorem cappedProjection_coord_le {n : ℕ} (G : Graph n) (m : ℕ) (v : Point n)
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) : cappedProjection G m v i ≤ v i := by
  classical
  let g := cappedProjection G m v
  obtain ⟨M⟩ := exists_cliqueMixture (cappedProjection_mem G m v)
  have hsum := congrArg (fun z : Point n => z i) M.represents
  have hmass : M.pairMass i i = g i := by
    simpa [CliqueMixture.pairMass,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,cliqueVector,g] using hsum
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _)
    (cappedProjection_mem G m v)).mp (exists_capped_projection G m v).choose_spec.2
    _ (hull_mono_graph (G.deleteEdges_le _) (M.corrected_mem i i))
  change ⟪v-g, g-M.pairMass i i • EuclideanSpace.single i 1-g⟫ ≤ 0 at h
  rw [show g-M.pairMass i i • EuclideanSpace.single i 1-g = -(M.pairMass i i • EuclideanSpace.single i 1) by abel, inner_neg_right,real_inner_smul_right,hmass] at h
  have hi : ⟪v-g, EuclideanSpace.single i 1⟫ = v i-g i := by
    simp [PiLp.inner_apply,RCLike.inner_apply,EuclideanSpace.single, PiLp.single_apply,PiLp.sub_apply]
  rw [hi] at h
  by_contra! hbad
  have hn : 0 < g i := lt_of_le_of_lt (hv i) hbad
  nlinarith [mul_pos hn (sub_pos.mpr hbad)]

theorem below_projection_of_clique {n m : ℕ} (G : Graph n) (f : Fin n → ℝ)
    (S : Finset (Fin n)) (hs : G.IsClique (S : Set _)) (hm : S.card ≤ m)
    {b : ℝ} (hb₀ : 1/2 < b) (hb₁ : b < 1) :
    let g := cappedProjection G m (WithLp.toLp 2 fun i => clip (f i))
    ((S.filter fun i => g i < b).card : ℝ) ≤
      (((S \ high f).card:ℝ) + (((high f ∪ middle f) \ S).card:ℝ))/(4*(1-b)^2) := by
  classical
  let v : Point n := WithLp.toLp 2 (fun i => clip (f i))
  let g := cappedProjection G m v
  let E := S \ high f
  let A := (high f ∪ middle f) \ S
  let B := S.filter fun i => g i < b
  have hv (i) : 0 ≤ v i ∧ v i ≤ 1 := by simp [v,clip]
  have hg (i) : g i ≤ v i := cappedProjection_coord_le G m v (fun j => (hv j).1) i
  have hon (i) (h : i ∈ high f) : v i = 1 := by
    have hx := (Finset.mem_filter.mp h).2
    exact min_eq_left (le_trans (by linarith : 1 ≤ 2*f i-1) (le_max_right _ _))
  have hoff (i) (h : i ∉ high f ∪ middle f) : v i = 0 := by
    simp only [Finset.mem_union, high,middle,Finset.mem_filter,Finset.mem_univ,true_and] at h
    have ht : 2*f i-1 ≤ 0 := by by_contra! h'; exact h (or_iff_not_imp_left.mpr (fun h₁ => ⟨by linarith,lt_of_not_ge h₁⟩))
    simp [v,clip,max_eq_left ht]
  let c := 4*(1-b)^2
  have hc : c ≤ 1 := by
    have ht := mul_nonneg (show 0 ≤ b-1/2 by linarith) (show 0 ≤ 3/2-b by linarith)
    dsimp [c]; nlinarith
  have hpoint (i) :
      ((if i ∈ B then c else 0)-(if i ∈ E then 1 else 0)-(if i ∈ A then 1 else 0)) ≤
        4*((v i-g i)*((if i ∈ S then 1 else 0)-g i)) := by
    by_cases hi : i ∈ S
    · have hprod := mul_nonneg (sub_nonneg.mpr (hg i)) (sub_nonneg.mpr ((hg i).trans (hv i).2))
      by_cases hh : i ∈ high f
      · by_cases hl : g i < b
        · simp [B,E,A,hi,hh,hl,hon i hh,c, sq]
          nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ 2-b-g i by linarith)]
        · simp [B,E,A,hi,hh,hl,hon i hh,mul_self_nonneg]
      · by_cases hl : g i < b <;> simp [B,E,A,hi,hh,hl] <;> linarith
    · by_cases h : i ∈ high f ∪ middle f
      · simp only [B,E,A,Finset.mem_filter,Finset.mem_sdiff,hi,h,not_false_eq_true,and_true,
          false_and,if_false,if_true,zero_sub,sub_zero]
        nlinarith [sq_nonneg (g i-v i/2),
          mul_nonneg (sub_nonneg.mpr (hv i).2) (show 0 ≤ 1+v i by linarith [(hv i).1])]
      · simp [B,E,A,hi,h,hoff i h,mul_self_nonneg]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpoint i)
  have hproj := cappedProjection_test G m v hs hm
  change ∑ i, (v i-g i)*((if i ∈ S then 1 else 0)-g i) ≤ 0 at hproj
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at hsum
  apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hb₁)))).mpr
  change (B.card:ℝ)*c ≤ (E.card:ℝ)+(A.card:ℝ)
  linarith

end CliqueSearch
