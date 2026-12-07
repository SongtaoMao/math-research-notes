import CliqueSearch.Buckets

/-! Vertices with comparatively likely row events cannot carry most of the mass. -/
namespace CliqueSearch
noncomputable section
open scoped BigOperators

/-- A quantitative threshold after which C log(1+M) is at most aM/8. -/
private theorem large_log_bound {a C M : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hM : 1 ≤ M) (hbig : (32*C/a)^2 ≤ M) :
    C*Real.log (1+M) ≤ a*M/8 := by
  have hroot : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hr := Real.sq_sqrt (by linarith : 0 ≤ M)
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1+M)
  have hl : Real.log (1+M) ≤ 2*Real.sqrt (1+M) := by
    have hpos : 0 < 1+M := by linarith
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hpos)
    rw [Real.log_sqrt hpos.le] at h
    linarith
  have hscale : Real.sqrt (1+M) ≤ 2*Real.sqrt M := by
    nlinarith [sq_nonneg (Real.sqrt (1+M) - 2*Real.sqrt M), Real.sqrt_nonneg (1+M)]
  have hbig' : 32*C/a ≤ Real.sqrt M := by
    exact (Real.le_sqrt (by positivity) (by linarith)).mpr hbig
  have hprod := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hbig') hroot
  nlinarith [mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hscale (by norm_num))) hC.le,
    congrArg (fun t : ℝ => a*t) hr]

/-- A consequence of the expected clique-number bound for every vertex subset.
The rare set excludes zero masses, so taking logarithms never introduces a
spurious level. -/
theorem mass_below_exp {V : Type*} [DecidableEq V] (B : Finset V) (u : V → ℝ)
    {a C M η : ℝ} (ha : 0 < a) (hC : 0 < C) (hη : 0 < η) (hηa : 8*C*η ≤ a)
    (hu : ∀ i ∈ B, 0 ≤ u i) (hsum : ∑ i ∈ B, u i = M)
    (hcap : ∀ S ⊆ B, a*(∑ i ∈ S, u i) ≤ C*Real.log (1+(S.card:ℝ)))
    (hM : 1 ≤ M) (hbig : (32*C/a)^2 ≤ M) :
    3*M/4 ≤ ∑ i ∈ B.filter (fun i => 0 < u i ∧ u i < Real.exp (-(η*M))), u i := by
  classical
  let z := η*M
  let H := B.filter fun i => Real.exp (-z) ≤ u i
  let T := B.filter fun i => 0 < u i ∧ u i < Real.exp (-z)
  have hz : 0 ≤ z := mul_nonneg hη.le (by linarith)
  have hex1 : 1 ≤ Real.exp z := Real.one_le_exp hz
  have hcard : (H.card : ℝ) * Real.exp (-z) ≤ M := calc
    _ = ∑ _i ∈ H, Real.exp (-z) := by simp
    _ ≤ ∑ i ∈ H, u i := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ M := hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hu i hi)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)] at hcard
  have hlog : Real.log (1+(H.card:ℝ)) ≤ Real.log (1+M) + z := by
    rw [← Real.log_exp z, ← Real.log_mul (by linarith : 1+M ≠ 0) (Real.exp_pos z).ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hc := hcap H (Finset.filter_subset _ _)
  have hsmall := large_log_bound ha hC hM hbig
  have hh : ∑ i ∈ H, u i ≤ M/4 := by
    have he := mul_le_mul_of_nonneg_right hηa (by linarith : 0 ≤ M)
    have hh' := mul_le_mul_of_nonneg_left hlog hC.le
    dsimp only [z] at hh'
    exact (mul_le_mul_iff_right₀ ha).mp (by nlinarith only [he,hh',hc,hsmall])
  have hsplit : (∑ i ∈ H, u i) + ∑ i ∈ T, u i = M := by
    rw [← hsum]
    simp only [H,T,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    by_cases h : Real.exp (-z) ≤ u i
    · simp [h, not_lt.mpr h]
    · by_cases hz' : 0 < u i
      · simp [h, hz', lt_of_not_ge h]
      · have eq : u i = 0 := le_antisymm (le_of_not_gt hz') (hu i hi)
        simp [eq]
  change 3*M/4 ≤ ∑ i ∈ T, u i
  linarith

/-- A positive mass below the cutoff has logarithmic rarity greater than ηM. -/
theorem log_rarity_of_lt {z u : ℝ} (hu : 0 < u) (h : u < Real.exp (-z)) :
    z < Real.log (1/u) := by
  rw [one_div, Real.log_inv]
  linarith [Real.log_lt_log hu h, Real.log_exp (-z)]

end
end CliqueSearch
