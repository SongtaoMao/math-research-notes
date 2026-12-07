import PlantedColoring.DiagramMoments

import PlantedColoring.DegreeBound

/-! Add the cumulant bounds over the actual finite set of partitions. -/
noncomputable section
open scoped BigOperators Classical
namespace PlantedColoring.BlockBounds
open DiagramMoments
variable {J : Type*} [Fintype J] [Nonempty J]

/-- Both kinds of large blocks have the required exponent when the palette
is at least n^(1/2+3ε/4). Here L and Q are log n and log q. -/
theorem block_exponent (s b : ℕ) {L Q ε : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hQ : (1/2+3*ε/4)*L ≤ Q) (hupper : Q ≤ L)
    (hblock : 2 ≤ b ∨ (b = 1 ∧ 4 ≤ ε*s)) :
    (2-(b:ℝ)-(s:ℝ))*Q ≤ -(1+ε)*(s:ℝ)*L/2 := by
  have hq0 : 0 ≤ Q := le_trans (mul_nonneg (by linarith) hL) hQ
  have hs : (0:ℝ) ≤ s := by positivity
  have h1 := mul_le_mul_of_nonneg_left hQ hs
  rcases hblock with hb | ⟨rfl,hb⟩
  · have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hq0,
      mul_nonneg (mul_nonneg he hs) hL]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) hL]

omit [Nonempty J] in
private theorem partition_sum (π : Partition J) (a : J → ℝ) :
    (∑ b ∈ π.parts, ∑ j ∈ b, a j) = ∑ j, a j := by
  simpa only [id_eq, π.biUnion_parts] using
    (Finset.sum_biUnion (f := a) π.supIndep.pairwiseDisjoint).symm

/-- The exponential factor for each edge and each vertex is multiplied only
once in every partition. The number of partitions costs at most d^d. -/
theorem partition_bound (edge vert : J → ℕ) (d v : ℕ)
    (hedge : ∀ j, 0 < edge j) (hd : ∑ j, edge j = d) (hv : ∑ j, vert j = v)
    (u : Finset J → ℝ) {C a : ℝ} (hC : 1 ≤ C)
    (hu : ∀ B : Finset J, B.Nonempty → |u B| ≤
      Real.exp ((∑ j ∈ B, (edge j : ℝ)) * (C * Real.log (C*d)) -
        (∑ j ∈ B, (vert j : ℝ))*a)) :
    |∑ π : Partition J, ∏ B ∈ π.parts, u B| ≤
        Real.exp (((C+1)*(d:ℝ))*Real.log ((C+1)*d) - (v:ℝ)*a) := by
  classical
  have hcard : Fintype.card J ≤ d := by
    rw [← hd]
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset J)) =>
      show 1 ≤ edge j from hedge j)
  have hdpos : 0 < d := Fintype.card_pos.trans_le hcard
  have hdr : 1 ≤ (d:ℝ) := by exact_mod_cast hdpos
  have hcpos : 0 < C*d := by positivity
  let a₀ := (d:ℝ)*(C*Real.log (C*d)) - (v:ℝ)*a
  have hp (π : Partition J) : |∏ B ∈ π.parts, u B| ≤ Real.exp a₀ := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ B ∈ π.parts, Real.exp ((∑ j ∈ B, (edge j : ℝ))*(C*Real.log (C*d))-
        (∑ j ∈ B, (vert j : ℝ))*a) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun B hB => hu B (π.nonempty_of_mem_parts hB))
      _ = Real.exp a₀ := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          partition_sum, partition_sum]
        simp [a₀, ← Nat.cast_sum, hd, hv]
  have hnumber : Fintype.card (Partition J) ≤ d^d :=
    (partition_count (J := J)).trans ((Nat.pow_le_pow_left hcard _).trans
      (Nat.pow_le_pow_right hdpos hcard))
  calc
    _ ≤ ∑ π : Partition J, |∏ B ∈ π.parts, u B| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π : Partition J, Real.exp a₀ := Finset.sum_le_sum fun π _ => hp π
    _ = (Fintype.card (Partition J):ℝ)*Real.exp a₀ := by simp
    _ ≤ (d:ℝ)^d * Real.exp a₀ := by gcongr; exact_mod_cast hnumber
    _ = Real.exp ((d:ℝ)*Real.log d + a₀) := by
      rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp (((C+1)*(d:ℝ))*Real.log ((C+1)*d) - (v:ℝ)*a) := by
      apply Real.exp_le_exp.mpr
      have hr := Real.log_le_log hcpos (show C*(d:ℝ) ≤ (C+1)*d by nlinarith)
      have hr' := Real.log_le_log (by positivity : 0 < (d:ℝ))
        (show (d:ℝ) ≤ (C+1)*d by nlinarith)
      dsimp [a₀]
      nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ C*(d:ℝ) by positivity),
        mul_le_mul_of_nonneg_left hr' (show 0 ≤ (d:ℝ) by positivity)]

/-- Throughout the degree range, the exponentially small clipping error is
smaller than the vertex penalty, uniformly in the number of vertices. -/
theorem clipping_below_penalty {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ v : ℕ, (v:ℝ) ≤ 2*(Real.log n)^2 →
      Real.exp (-(n:ℝ)^η) ≤ Real.exp (-(1+ε)*(v:ℝ)*Real.log n/2) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop 3 hη).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0 < 1/(1+ε) by positivity)
  filter_upwards [hl,Filter.eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro v hv
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hnr : 0 ≤ (n:ℝ)^η := Real.rpow_nonneg (by positivity) _
  change ‖Real.log n ^ (3:ℝ)‖ ≤ 1/(1+ε) * ‖(n:ℝ)^η‖ at hn
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hl0 _), Real.norm_of_nonneg hnr] at hn
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hn
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_right hv (mul_nonneg (by positivity : 0 ≤ 1+ε) hl0)
  nlinarith

end PlantedColoring.BlockBounds
