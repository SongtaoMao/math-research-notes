import PlantedColoring.RowDecomposition

import PlantedColoring.Hypercontractivity

import PlantedColoring.Calibration

import PlantedColoring.Regime

/-! Uniform zeros of the actual clipped graph moment map. All analytic
estimates are obtained from the finite raw row bounds and Boolean clipping. -/
noncomputable section
open scoped BigOperators Topology Classical
open Filter Finset
namespace PlantedColoring.ConcreteCalibration
open GraphLaw (Edge)
open Calibration Regime LeadingPatterns RowDecomposition PatternCount MomentMap
open Hypercontractivity (rawMoment actual_clipping_uniform)

private theorem scaled_clip_small (V : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^V * Real.exp (-(n:ℝ)^δ) ≤ 1/2 := by
  have hc : 0 < 1/((V:ℝ)+2) := by positivity
  have h := (isLittleO_log_rpow_atTop hδ).bound hc
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually h, eventually_ge_atTop 2] with n hb hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : (0:ℝ)<n := by linarith
  have hl := Real.log_nonneg hn1
  change ‖Real.log n‖ ≤ 1/((V:ℝ)+2) * ‖(n:ℝ)^δ‖ at hb
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _), one_div_mul_eq_div] at hb
  have hprod := (le_div_iff₀ (by positivity : 0 < (V:ℝ)+2)).mp hb
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  calc
    _ = Real.exp ((V:ℝ)*Real.log n - (n:ℝ)^δ) := by
      rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos hnp V), Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num

private theorem uniform_errors {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ k, inRange ε n k →
      K * (1/((k/2:ℕ):ℝ) + (n:ℝ)/((k/2:ℕ):ℝ)^2) ≤ 1/2 := by
  let z := 1/2+3*ε/4
  have hz : 0 < z := by dsimp [z]; linarith
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := ((tendsto_rpow_atTop hz).comp hnat).inv_tendsto_atTop
  have hr := (tendsto_rpow_neg_atTop hε).comp hnat
  have hh : Tendsto (fun n : ℕ => K*((((n:ℝ)^z)⁻¹)+(n:ℝ)^(-ε))) atTop (𝓝 0) := by
    simpa using (hi.add hr).const_mul K
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    palette hε, eventually_ge_atTop 1] with n hn hp hn1
  intro k hk
  obtain ⟨hq,_,hql,_,hρ⟩ := hp k hk
  apply le_trans _ hn.le
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add (by
    rw [one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _) hql) hρ

/-- The sampled edges represent the catalogue types uniquely. The structural
rank input concerns only actual finite diagrams; the conclusion is an exact
zero for the actual clipped moments, uniformly over the color interval. -/
theorem calibrate {h : ℕ} (ord : Fin h → ℕ)
    (pattern : (i : Fin h) → Finset (Edge (Fin (ord i)))) (sample : (n : ℕ) → Fin h → Finset (Edge (Fin n)))
    (hs : Spans ord pattern) (hv : ∀ i, 2 ≤ ord i) (hne : ∀ i, (pattern i).Nonempty)
    (hmono : Monotone ord) (V ell : ℕ) (hV : ∀ i, ord i ≤ V)
    (hell : 1 ≤ ell) (hedges : ∀ i, (pattern i).card ≤ ell)
    (hstruct : ∀ᶠ n in atTop, ∀ i,
      (sample n i).card = (pattern i).card ∧
      (∀ t, sample n i ∈ families ord pattern n t ↔ t=i) ∧
      HasRank (families ord pattern n) (sample n i) ord)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Params h, (∀ i, 0 < R i) ∧
      ∀ᶠ n in atTop, ∀ k, inRange ε n k → ∃ β ∈ Set.Icc (-R) R,
        normalized ord pattern (k/2) (sample n) β = 0 := by
  classical
  let d (i : Fin h) := (pattern i).card
  let a (i : Fin h) : ℝ := (d i:ℝ)*(1/2:ℝ)^(d i-1)/2
  let B (i : Fin h) (s : ℝ) := countFactor h V (d i) * (max 1 s)^(d i)
  have ha (i : Fin h) : 0 < a i := by
    have hd : 0 < d i := card_pos.mpr (hne i)
    dsimp only [a]; positivity
  apply zeros_of_triangular_bounds a ha B (inRange ε)
    (fun n k => normalized ord pattern (k/2) (sample n))
    (fun n k => normalized_continuous ord pattern (k/2) (sample n))
  intro R T hR hT hprev
  let large := 1 + ∑ j, R j
  have hbig : 1 ≤ large := by dsimp [large]; linarith [sum_nonneg (s := univ) fun i _ => (hR i).le]
  have bound (x : Params h) (hx : x ∈ Set.Icc (-R) R) (j : Fin h) : |x j| ≤ R j :=
    abs_le.mpr ⟨hx.1 j,hx.2 j⟩
  have hbigx (x : Params h) (hx : x ∈ Set.Icc (-R) R) (j : Fin h) : |x j| ≤ large := by
    have hle := single_le_sum (fun j (_ : j ∈ univ) => (hR j).le) (mem_univ j)
    exact (bound x hx j).trans (by dsimp [large]; linarith)
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδ : 0 < (2*(ell:ℝ))⁻¹ := by positivity
  have hclip := actual_clipping_uniform ord pattern hv ell hell hedges (by linarith : 0 ≤ large)
  have hpal := (tendsto_rpow_atTop (show 0 < 1/2 + 3*ε/4 by linarith)).comp hnat
  have halog := Real.tendsto_log_atTop.comp hnat
  have heach (i : Fin h) : ∀ᶠ n in atTop, ∀ k, inRange ε n k → ∀ x ∈ Set.Icc (-R) R,
      ∃ slope, a i ≤ slope ∧ |normalized ord pattern (k/2) (sample n) x i - slope*x i| ≤ B i (T i)+1 := by
    let K := ((d i*V+1:ℕ):ℝ)*(countFactor h V (d i)*large^(d i))
    have hK : 0 ≤ K := by dsimp [K,countFactor]; positivity
    filter_upwards [hstruct, palette hε, uniform_errors hε K hK, hclip,scaled_clip_small V hδ,
        hpal.eventually_ge_atTop (2*(d i:ℝ)),halog.eventually_ge_atTop ((d i:ℝ)+1),eventually_ge_atTop 1]
      with n hst hp hu hc hsclip hqmin hlog hn
    intro k hk x hx
    obtain ⟨hcard,htype,hrank⟩ := hst i
    have hq := (hp k hk).1
    have hnp : (0:ℝ)<n := by exact_mod_cast hn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hqR : (0:ℝ)<(k/2:ℕ) := by exact_mod_cast hq
    have hqlo := (hp k hk).2.2.1
    have hqup := (hp k hk).2.2.2.1
    have hρ : (n:ℝ)/((k/2:ℕ):ℝ)^2 ≤ 1 := ((hp k hk).2.2.2.2).trans
      ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -ε ≤ 0)).trans_eq (Real.rpow_zero _))
    have hq2 : n ≤ (k/2)^2 := by
      have hh := (div_le_iff₀ (pow_pos hqR _)).mp hρ
      exact_mod_cast (show (n:ℝ) ≤ ((k/2:ℕ):ℝ)^2 by simpa using hh)
    have hvS := copy_order ord pattern hs ((htype i).mpr rfl)
    have hneS := card_pos.mp (hcard ▸ card_pos.mpr (hne i))
    have hslope : 2*(sample n i).card ≤ k/2 := by
      rw [hcard]; exact_mod_cast hqmin.trans hqlo
    let slope := ((sample n i).card:ℝ)*(1/2:ℝ)^((sample n i).card-1)*properMass (sample n i) (k/2)
    refine ⟨slope,by simpa [a,d,slope,hcard] using row_diagonal_lower (sample n i) hq hslope,?_⟩
    have hsmall (j : Fin h) (hji : ord j < (edgeVertices (sample n i)).card) :
        |x j| ≤ max 1 (T i) := by
      rw [←hvS] at hji
      exact (bound x hx j).trans ((hprev i j (lt_of_not_ge (fun hge => hji.not_ge (hmono hge)))).trans
        (le_max_right _ _))
    have hraw := row_error ord pattern (sample n i) hs hneS V hV (fun t => (hv t).trans' (by decide))
      i htype hrank (k/2) hq hρ x (max 1 (T i)) large (le_max_left _ _) hbig hsmall (hbigx x hx)
    have herr : |((k/2:ℕ):ℝ)^(ord i-1) * rawMoment ord pattern (k/2) (sample n i) x - slope*x i| ≤
        B i (T i) + 1/2 := by
      rw [← hvS] at hraw
      apply hraw.trans
      rw [hcard]
      exact add_le_add_right (hu k hk) _
    have hlogS : ((sample n i).card:ℝ) ≤ (Real.log n)^2 := by
      rw [hcard]; dsimp at hlog; nlinarith [sq_nonneg (Real.log n-1)]
    have he := hc (k/2) hq2 x (hbigx x hx) (sample n i) hlogS
    have hpow : ((k/2:ℕ):ℝ)^(ord i-1) ≤ (n:ℝ)^V :=
      (pow_le_pow_left₀ hqR.le (by exact_mod_cast hqup) _).trans
        (pow_le_pow_right₀ hn1 (by have := hV i; omega))
    have hscale : |((k/2:ℕ):ℝ)^(ord i-1) * clippedMoment ord pattern (q := k/2) (sample n i) x -
        ((k/2:ℕ):ℝ)^(ord i-1) * rawMoment ord pattern (k/2) (sample n i) x| ≤ 1/2 := by
      rw [← mul_sub,abs_mul,abs_sub_comm,abs_of_nonneg (pow_nonneg hqR.le _)]
      exact (mul_le_mul hpow he (abs_nonneg _) (by positivity)).trans hsclip
    change |((k/2:ℕ):ℝ)^(ord i-1) * clippedMoment ord pattern (q := k/2) (sample n i) x - slope*x i| ≤ _
    exact (abs_sub_le _ (((k/2:ℕ):ℝ)^(ord i-1) * rawMoment ord pattern (k/2) (sample n i) x) _).trans
      ((add_le_add hscale herr).trans (by ring_nf; rfl))
  filter_upwards [eventually_all.mpr heach] with n hn
  intro k hk x hx i
  exact hn i k hk x hx

end PlantedColoring.ConcreteCalibration
