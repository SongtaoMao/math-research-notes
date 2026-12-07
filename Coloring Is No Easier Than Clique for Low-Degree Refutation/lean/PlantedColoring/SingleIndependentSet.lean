import PlantedColoring.CertificateDegree

/-! A single independent set is enough to certify the normalized count in §4. -/
noncomputable section
open Filter Finset MvPolynomial
open scoped BigOperators Topology
namespace PlantedColoring.IndependentSets

def singleCertificate (n k r : ℕ) : MvPolynomial (Vertices n) ℚ :=
  C (((n/k).choose r : ℚ)⁻¹) * countPolynomial n r

theorem single_eq_scaled {n k r : ℕ} (hk : 0 < k) :
    singleCertificate n k r = C (k:ℚ) * certificate n k r := by
  have hq : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold singleCertificate certificate threshold
  rw [← mul_assoc, ← map_mul]
  congr 2
  push_cast
  rw [mul_inv]
  field_simp

theorem single_eval {n k r : ℕ} (G : EdgeSet n) :
    eval (edgeValue G) (singleCertificate n k r) = (count r G : ℚ) / (n/k).choose r := by
  simp [singleCertificate,eval_countPolynomial,div_eq_inv_mul]

/-- Every r-subset of an independent set is counted. -/
theorem count_ge_of_independent {n r : ℕ} {G : EdgeSet n} {S : Vertices n}
    (hS : Disjoint G (pairs S)) : S.card.choose r ≤ count r G := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro T hT
  obtain ⟨hTS,hcard⟩ := mem_powersetCard.mp hT
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,
    hS.mono_right (powersetCard_mono hTS)⟩

theorem single_sound {n k r : ℕ} (hr : r ≤ n / k) {G : EdgeSet n}
    {S : Vertices n} (hS : Disjoint G (pairs S)) (hs : n/k ≤ S.card) :
    1 ≤ eval (edgeValue G) (singleCertificate n k r) := by
  rw [single_eval, one_le_div (by exact_mod_cast Nat.choose_pos hr)]
  exact_mod_cast (Nat.choose_le_choose r hs).trans (count_ge_of_independent hS)

theorem single_degree {n k r : ℕ} (hr : r ≤ n/k) :
    (singleCertificate n k r).totalDegree = r.choose 2 := by
  by_cases hP : countPolynomial n r = 0
  · simpa [singleCertificate,hP] using countPolynomial_degree_exact (hr.trans (Nat.div_le_self ..))
  · have hC : (C (((n/k).choose r : ℚ)⁻¹) : MvPolynomial (Vertices n) ℚ) ≠ 0 := by
      simp [Nat.ne_of_gt (Nat.choose_pos hr)]
    rw [singleCertificate, totalDegree_mul_of_isDomain hC hP,totalDegree_C,zero_add,
      countPolynomial_degree_exact (hr.trans (Nat.div_le_self ..))]

theorem single_null_scaling {n k r : ℕ} (hk : 0 < k) :
    nullMean n (fun G => (eval (edgeValue G) (singleCertificate n k r))^2) =
    (k:ℚ)^2 * nullMean n (fun G => (eval (edgeValue G) (certificate n k r))^2) := by
  simp only [single_eq_scaled hk, map_mul, eval_C, mul_pow, nullMean, ← Finset.mul_sum]
  ring

/-- A uniform numerical version of the O(k⁻²) estimate. -/
theorem single_second_le {n k : ℕ} (hk : 0 < k) (hsize : 4*k*(radius k)^2 ≤ n) :
    nullMean n (fun G => (eval (edgeValue G) (singleCertificate n k (radius k)))^2)
      ≤ 2 / (k:ℚ)^2 := by
  obtain ⟨hr,hl,hu⟩ := radius_bounds hk
  rw [single_null_scaling hk]
  apply (mul_le_mul_of_nonneg_left (exponential_certificate_bound hk hr hsize hl hu) (sq_nonneg _)).trans
  generalize ht : radius k = t at *
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have hlow : 4*(k:ℚ)^2 ≤ (2:ℚ)^m * 2 := by exact_mod_cast (by simpa [pow_succ] using hl)
  have hs := pow_le_pow_left₀ (by positivity) hlow 2
  simp only [Nat.succ_sub_one, div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show (4:ℚ)^m = ((2:ℚ)^m)^2 by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num]
  nlinarith only [hs]

/-- Counts individual edge tests in direct enumeration of all subsets. -/
theorem direct_cost_quasipolynomial {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (hl : 1 ≤ Real.log n) :
    ((∑ S ∈ sizeSets n (radius k), (pairs S).card : ℕ) : ℝ) ≤
      (n:ℝ)^((logConstant+2)*Real.log n) := by
  obtain ⟨hcount,hcost⟩ := direct_factor_count n (radius k)
  rw [hcount]
  calc
    _ ≤ (n:ℝ)^(radius k+2) := by exact_mod_cast hcost
    _ = (n:ℝ)^((radius k+2:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      push_cast
      nlinarith only [radius_le_log hn hk hl, hl]

/-- Soundness, exact degree and quantitative null second moment hold
simultaneously for all colors in the polynomial range. -/
theorem single_uniform {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      (∀ (G : EdgeSet n) (S : Vertices n), Disjoint G (pairs S) → n/k ≤ S.card →
        1 ≤ eval (edgeValue G) (singleCertificate n k (radius k))) ∧
      (singleCertificate n k (radius k)).totalDegree = (radius k).choose 2 ∧
      nullMean n (fun G => (eval (edgeValue G) (singleCertificate n k (radius k)))^2)
        ≤ 2 / (k:ℚ)^2 := by
  filter_upwards [eventually_radius_size hγ,eventually_ge_atTop 1] with n hs hn
  intro k hlo hhi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le hlo
  have hsize := hs k hhi
  have hkr : k * radius k ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_pow (a := radius k) (by decide : 0 < 2))
    nlinarith
  have hrad := (Nat.le_div_iff_mul_le hk).mpr (show radius k*k ≤ n by simpa [Nat.mul_comm] using hkr)
  exact ⟨fun _ _ hd hc => single_sound hrad hd hc, single_degree hrad, single_second_le hk hsize⟩

/-- The floor in s=floor(n/k) increases the binomial ratio.
This bound has no finite-size error. -/
theorem choose_floor_lower {n k : ℕ} (hk : 0 < k) (r : ℕ) :
    k^r * (n/k).choose r ≤ n.choose r := by
  let s := n/k
  have hks : k*s ≤ n := by simpa [s,mul_comm] using Nat.div_mul_le_self n k
  have hdesc (m : ℕ) : k^m*s.descFactorial m ≤ n.descFactorial m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hd : k*(s-m) ≤ n-m := by
        by_cases hms : m ≤ s
        · have hm : m ≤ k*m := by simpa using Nat.mul_le_mul_right m hk
          have hsum := Nat.sub_add_cancel hms
          have hle : k*(s-m)+m ≤ n := by nlinarith only [hks,hm,congrArg (fun z => k*z) hsum]
          omega
        · simp [Nat.sub_eq_zero_of_le (by omega : s ≤ m)]
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      calc
        _ = (k*(s-m))*(k^m*s.descFactorial m) := by ring
        _ ≤ _ := Nat.mul_le_mul hd ih
  have h := hdesc r
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left (by simpa [s,mul_left_comm,mul_assoc] using h :
    r.factorial*(k^r*(n/k).choose r) ≤ r.factorial*n.choose r) (Nat.factorial_pos _)

/-- The exact first moment, with the same uniform normalization as the second moment. -/
theorem null_first_count {n r : ℕ} (hr : r ≤ n) :
    nullMean n (fun G => (count r G : ℚ)) = n.choose r / (2:ℚ)^(r.choose 2) := by
  have htot : (∑ G ∈ (allEdges n).powerset, (count r G : ℚ)) =
      (n.choose r:ℚ)*2^(n.choose 2-r.choose 2) := by exact_mod_cast first_moment_total n r
  have he := Nat.sub_add_cancel (Nat.choose_le_choose 2 hr)
  unfold nullMean
  rw [htot, ← he, pow_add]
  rw [he]
  field_simp

theorem null_first_certificate {n k r : ℕ} (hr : r ≤ n) :
    nullMean n (fun G => eval (edgeValue G) (certificate n k r)) =
      (n.choose r : ℚ)/((2:ℚ)^r.choose 2 * threshold n k r) := by
  have hp (G : EdgeSet n) : eval (edgeValue G) (certificate n k r) =
      (count r G : ℚ) / threshold n k r := by simp [certificate,eval_countPolynomial,div_eq_inv_mul]
  simp_rw [hp]
  calc
    _ = nullMean n (fun G => (count r G : ℚ)) / threshold n k r := by
      simp only [nullMean,← Finset.sum_div]
      ring
    _ = _ := by rw [null_first_count hr,div_div]

/-- A radius below (2−η) log₂ k gives a normalized mean at least
k^(η(r−1)/2). The floor in the color-class size only improves the bound. -/
theorem below_threshold_mean {n k r : ℕ} {η : ℝ}
    (hk : 0 < k) (hr : 2 ≤ r) (hrs : r ≤ n/k)
    (hcap : (r:ℝ) ≤ (2-η)*Real.logb 2 k) :
    (k:ℝ)^(η*((r:ℝ)-1)/2) ≤
      (nullMean n (fun G => eval (edgeValue G) (certificate n k r)) : ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb,← mul_div_assoc] at hcap
  have hab := (le_div_iff₀ h2).mp hcap
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hcomb : 2 * ((m+1).choose 2 : ℝ) = (m+1:ℝ)*m := by
    have hnat : 2*(m+1).choose 2 = (m+1)*m := by
      simpa [mul_comm] using Nat.choose_succ_right_eq (m+1) 1
    exact_mod_cast hnat
  have hpower : (2:ℝ)^((m+1).choose 2) ≤ (k:ℝ)^((1-η/2)*m) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow hk']
    push_cast at hab
    nlinarith only [mul_le_mul_of_nonneg_right hab (by positivity : (0:ℝ) ≤ m),
      congrArg (fun z : ℝ => z*Real.log 2) hcomb]
  have hprod : (k:ℝ)^(η*m/2) * (2:ℝ)^((m+1).choose 2) ≤ (k:ℝ)^m := by
    apply (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq
    rw [← Real.rpow_add hk',show η*(m:ℝ)/2+(1-η/2)*m = m by ring,Real.rpow_natCast]
  have hB : 0 < threshold n k (m+1) := Nat.mul_pos hk (Nat.choose_pos hrs)
  rw [null_first_certificate (hrs.trans (Nat.div_le_self ..))]
  push_cast
  rw [add_sub_cancel_right]
  apply (le_div_iff₀ (mul_pos (by positivity) (by exact_mod_cast hB))).mpr
  calc
    _ = ((k:ℝ)^(η*m/2) * (2:ℝ)^((m+1).choose 2)) *
        ((k:ℝ)*((n/k).choose (m+1):ℝ)) := by simp [threshold]; ring
    _ ≤ (k:ℝ)^m*((k:ℝ)*((n/k).choose (m+1):ℝ)) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (k:ℝ)^(m+1)*((n/k).choose (m+1):ℝ) := by rw [pow_succ]; ring
    _ ≤ _ := by exact_mod_cast choose_floor_lower hk (m+1)

/-- An explicit relative error for the ratio of binomial coefficients. -/
theorem choose_floor_upper {n k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hsize : 2*k*r^2 ≤ n) :
    (n.choose r : ℚ) ≤ (1+2*((k:ℚ)*r^2/n)) * ((k:ℚ)^r * ((n/k).choose r : ℚ)) := by
  let x : ℚ := k*r^2/n
  have hn : 0 < n := (by positivity : 0 < 2*k*r^2).trans_le hsize
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1/2 := by
    apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
    have h : (2:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsize
    linarith
  have h := binomial_ratio_sharp hk hr hsize
  change (1-x)*(n.choose r:ℚ) ≤ _ at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+2*x))
  have h1 : 1 ≤ (1+2*x)*(1-x) := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n.choose r:ℚ))

/-- Second moment relative to its squared first moment. -/
theorem overlap_second_upper {n r A : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hA : 2^(r-1) ≤ A^2) (hρ : (A:ℚ)*r^2/n ≤ 1/2) :
    nullMean n (fun G => (count r G:ℚ)^2) ≤
    (1+2*((A:ℚ)*r^2/n)) * (nullMean n (fun G => (count r G:ℚ)))^2 := by
  let x : ℚ := A*r^2/n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hg : (∑ j ∈ range (r+1),x^j) ≤ 1+2*x := by
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith [mul_le_mul_of_nonneg_right (geom_bound x hx hρ r) hx]
  rw [null_first_count hr,null_second_moment, div_pow, ← mul_div_assoc]
  rw [show 2*r.choose 2 = r.choose 2*2 by omega, pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _S ∈ sizeSets n r, (n.choose r:ℚ)*(1+2*x) :=
      sum_le_sum fun S hS => (row_geometric hS hn hr hA).trans (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = _ := by simp [sizeSets,card_powersetCard,x]; ring

/-- Finite version of the paper's (1+o(1)) times 4^(1-r) estimate. -/
theorem normalized_second_sharp {n k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hsize : 4*k*r^2 ≤ n) (hlower : 4*k^2 ≤ 2^r) (hupper : 2^(r-1) ≤ (2*k)^2) :
    nullMean n (fun G => (eval (edgeValue G) (certificate n k r))^2) ≤
      (1+14*((k:ℚ)*r^2/n)) * (1/4:ℚ)^(r-1) := by
  let x : ℚ := k*r^2/n
  have hkr : k*r ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_pow (by decide : 0 < 2) : r ≤ r^2)
    nlinarith
  have hn := (Nat.mul_pos hk hr).trans_le hkr
  have hn' : (0:ℚ)<n := by exact_mod_cast hn
  have hrs : r ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hkr)
  have hrn := hrs.trans (Nat.div_le_self ..)
  have hB : 0 < threshold n k r := Nat.mul_pos hk (Nat.choose_pos hrs)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1/4 := by
    apply (div_le_iff₀ hn').mpr
    have h : (4:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsize
    linarith
  have h2x : ((2*k:ℕ):ℚ)*r^2/n = 2*x := by simp [x]; ring
  have hov := overlap_second_upper hn hrn hupper (by rw [h2x]; linarith)
  rw [h2x, null_first_count hrn] at hov
  have heq (G : EdgeSet n) : eval (edgeValue G) (certificate n k r) =
      (count r G : ℚ) / threshold n k r := by simp [certificate,eval_countPolynomial,div_eq_inv_mul]
  simp_rw [heq]
  have hnorm : nullMean n (fun G => ((count r G:ℚ) / (threshold n k r:ℚ))^2) =
      nullMean n (fun G => (count r G:ℚ)^2) / (threshold n k r:ℚ)^2 := by
    simp only [div_pow,nullMean, ← sum_div]; ring
  rw [hnorm]
  apply (div_le_div_of_nonneg_right hov (sq_nonneg _)).trans
  have hchoose := choose_floor_upper hk hr (show 2*k*r^2 ≤ n by nlinarith)
  change (n.choose r:ℚ) ≤ (1+2*x)*_ at hchoose
  have hcoef : (1+2*(2*x))*(1+2*x)^2 ≤ 1+14*x := by
    have hsub : (1+2*x)^2 ≤ 1+5*x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
    have hh := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1+2*(2*x))
    nlinarith only [hh,mul_nonneg hx (sub_nonneg.mpr hx')]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hcomb : 2*(t+1).choose 2 = (t+1)*t := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (t+1) 1
  have hpower : (4:ℚ)^t*(k:ℚ)^(2*t) ≤ (2:ℚ)^(2*(t+1).choose 2) := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 4*(k:ℚ)^2)
      (by exact_mod_cast hlower : (4:ℚ)*(k:ℚ)^2 ≤ 2^(t+1)) t
    simpa [mul_pow, ← pow_mul,hcomb] using hh
  change _ ≤ (1+14*x)*(1/4:ℚ)^t
  rw [show (1+14*x)*(1/4:ℚ)^t = (1+14*x)/4^t by simp [div_eq_mul_inv]]
  conv_lhs => rw [div_pow, ← mul_div_assoc, div_div]
  have hBq : (0:ℚ) < threshold n k (t+1) := by exact_mod_cast hB
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (1+2*(2*x)) * ((1+2*x)*((k:ℚ)^(t+1)*((n/k).choose (t+1):ℚ)))^2*4^t := by gcongr
    _ = ((1+2*(2*x))*(1+2*x)^2) * ((4:ℚ)^t*(k:ℚ)^(2*t)) * (threshold n k (t+1):ℚ)^2 := by
      simp only [threshold,Nat.cast_mul,pow_succ,mul_comm 2 t,pow_mul]; ring
    _ ≤ (1+14*x)*(2:ℚ)^(2*(t+1).choose 2)*(threshold n k (t+1):ℚ)^2 := by gcongr
    _ = _ := by rw [mul_comm 2 ((t+1).choose 2),pow_mul]; ring

/-- Uniform relative control of the normalized coloring certificate. -/
theorem normalized_second_uniform {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      (nullMean n (fun G => (eval (edgeValue G) (certificate n k (radius k)))^2) : ℝ) ≤
      (1+δ)*(1/4:ℝ)^(radius k-1) := by
  have hh := eventually_radius_factor hγ (show 0 < 14/δ by positivity)
  filter_upwards [hh, eventually_radius_size hγ, eventually_ge_atTop 1] with n hn hs hn1
  intro k hlo hhi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hk : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le hlo
  obtain ⟨hr,hl,hu⟩ := radius_bounds hk
  have h := (Rat.cast_le (K := ℝ)).mpr (normalized_second_sharp hk hr (hs k hhi) hl hu)
  push_cast at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_le_add_iff_left]
  rw [← mul_div_assoc, div_le_iff₀ hn']
  have he := hn k hhi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hδ] at he
  linarith

/-- Uniform strong separation, stated with a common cutoff in n for all
admissible k, for both the coloring certificate and the single-set certificate. -/
theorem uniform_strong {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      (∀ G : EdgeSet n, (graph G).Colorable k →
        1 ≤ eval (edgeValue G) (certificate n k (radius k))) ∧
      (nullMean n (fun G => (eval (edgeValue G) (certificate n k (radius k)))^2) : ℝ) < τ ∧
      (∀ (G : EdgeSet n) (S : Vertices n), Disjoint G (pairs S) → n/k ≤ S.card →
        1 ≤ eval (edgeValue G) (singleCertificate n k (radius k))) ∧
      (nullMean n (fun G => (eval (edgeValue G) (singleCertificate n k (radius k)))^2) : ℝ) < τ := by
  have hlim := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [single_uniform hγ, eventually_radius_size hγ,
    hlim.eventually_ge_atTop (4/τ), eventually_ge_atTop 1] with n hsingle hs hlarge hn
  intro k hl hu
  obtain ⟨hsound,_,hupper⟩ := hsingle k hl hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le hl
  obtain ⟨hr,_,_⟩ := radius_bounds hk
  have hsize := hs k hu
  have hkr : k*radius k ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_pow (a := radius k) (by decide : 0 < 2))
    nlinarith
  have hrad : radius k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hkr)
  have hpos := Nat.mul_pos hk (Nat.choose_pos hrad)
  have hstrong := (normalized_certificate n k _ hr hpos).2.1
  have hcast := (Rat.cast_le (K := ℝ)).mpr hupper
  push_cast at hcast
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 4 ≤ (k:ℝ)*τ := (div_le_iff₀ hτ).mp (hlarge.trans hl)
  have hkt : 2/(k:ℝ)^2 < τ := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg (le_trans (by norm_num) hk') hτ.le)]
  have hf : 0 ≤ nullMean n (fun G => (eval (edgeValue G) (certificate n k (radius k)))^2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hle : nullMean n (fun G => (eval (edgeValue G) (certificate n k (radius k)))^2) ≤
      nullMean n (fun G => (eval (edgeValue G) (singleCertificate n k (radius k)))^2) := by
    rw [single_null_scaling hk]
    exact le_mul_of_one_le_left hf (one_le_pow₀ (by exact_mod_cast hk))
  exact ⟨hstrong, ((Rat.cast_le (K := ℝ)).mpr hle).trans_lt (hcast.trans_lt hkt),hsound,hcast.trans_lt hkt⟩

/-- Both multiplicative error factors appearing in the proof tend to one
uniformly in the color interval. -/
theorem count_ratios_uniform {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      let r := radius k
      let br : ℝ := n.choose r / ((k:ℝ)^r * ((n/k).choose r : ℝ))
      let μ : ℝ := nullMean n (fun G => (count r G:ℚ))
      let second : ℝ := nullMean n (fun G => (count r G:ℚ)^2)
      1 ≤ br ∧ br ≤ 1+δ ∧ 1 ≤ second / μ^2 ∧ second / μ^2 ≤ 1+δ := by
  have hh := eventually_radius_factor hγ (show 0 < 4/δ by positivity)
  filter_upwards [hh, eventually_radius_size hγ, eventually_ge_atTop 1] with n hn hs hn1
  intro k hlo hhi
  dsimp only
  let r := radius k
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hnq : (0:ℚ) < n := by exact_mod_cast hn1
  have hk : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le hlo
  obtain ⟨hr,_,hu⟩ := radius_bounds hk
  have hsize := hs k hhi
  have hkr : k*r ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_pow (a := r) (by decide : 0 < 2))
    change 4*k*r^2 ≤ n at hsize
    nlinarith
  have hrs : r ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hkr)
  have hrn := hrs.trans (Nat.div_le_self ..)
  have hmod : 4*((k:ℝ)*r^2/n) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    have he := hn k hhi
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hδ] at he
    change 4*(k:ℝ)*r^2 ≤ n*δ at he
    linarith
  have hδ2 : 2*((k:ℝ)*r^2/n) ≤ δ := by nlinarith [show 0 ≤ (k:ℝ)*r^2/n by positivity]
  have hpos : 0 < (k:ℝ)^r * ((n/k).choose r : ℝ) := by
    exact mul_pos (pow_pos (by exact_mod_cast hk) _) (by exact_mod_cast Nat.choose_pos hrs)
  have hchoose := (Rat.cast_le (K := ℝ)).mpr (choose_floor_upper hk hr (show 2*k*r^2 ≤ n by
    change 4*k*r^2 ≤ n at hsize; nlinarith))
  push_cast at hchoose
  constructor
  · apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using (show (k:ℝ)^r*((n/k).choose r:ℝ) ≤ n.choose r by exact_mod_cast choose_floor_lower hk r)
  constructor
  · exact (div_le_iff₀ hpos).mpr (hchoose.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le))
  have hq : ((2*k:ℕ):ℚ)*r^2/n ≤ 1/2 := by
    apply (div_le_iff₀ hnq).mpr
    have he : (4:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsize
    push_cast;linarith
  have hov := (Rat.cast_le (K := ℝ)).mpr (overlap_second_upper hn1 hrn hu hq)
  push_cast at hov
  have hmu : (0:ℝ) < (nullMean n (fun G => (count r G:ℚ)) : ℝ) := by
    rw [null_first_count hrn]; push_cast
    exact div_pos (by exact_mod_cast Nat.choose_pos hrn) (by positivity)
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hmu)).mpr
    rw [one_mul]
    have lower : (nullMean n (fun G => (count r G:ℚ)))^2 ≤ nullMean n (fun G => (count r G:ℚ)^2) := by
      rw [null_first_count hrn,null_second_moment,div_pow,show 2*r.choose 2 = r.choose 2*2 by omega,pow_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        (n.choose r:ℚ)^2 = ∑ _S ∈ sizeSets n r, ∑ _T ∈ sizeSets n r, (1:ℚ) := by
          simp [sizeSets, card_powersetCard]; ring
        _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)
    exact_mod_cast lower
  · apply (div_le_iff₀ (sq_pos_of_pos hmu)).mpr
    apply hov.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      1+2*(2*(k:ℝ)*r^2/n) = 1+4*((k:ℝ)*r^2/n) := by ring
      _ ≤ 1+δ := by linarith only [hmod]

/-- Identify the integer logarithm used in the construction with the
radius written in the paper. -/
theorem radius_eq_ceil {k : ℕ} (hk : 0 < k) :
    radius k = ⌈2*Real.logb 2 k+2⌉₊ := by
  rw [radius,← Real.natCeil_logb_natCast]
  congr 1
  push_cast
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow]
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h4]
  ring

/-- A single cutoff suffices for the quadratic logarithmic degree bounds
of both displayed certificates. -/
theorem degree_uniform {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^γ ≤ k → (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      let r := radius k
      (certificate n k r).totalDegree = r.choose 2 ∧
      (singleCertificate n k r).totalDegree = r.choose 2 ∧
      ((γ/(2*Real.log 2))*Real.log n)^2 ≤ (r.choose 2 : ℝ) ∧
      (r.choose 2 : ℝ) ≤ (logConstant*Real.log n)^2 := by
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_radius_size hγ, hlim.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n hs hl hn
  intro k hlo hhi
  let r := radius k
  dsimp only
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have hk : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le hlo
  have hsize := hs k hhi
  have hkr : k*r ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_pow (a := r) (by decide : 0 < 2))
    change 4*k*r^2 ≤ n at hsize
    nlinarith
  have hrs : r ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hkr)
  have hB := Nat.mul_pos hk (Nat.choose_pos hrs)
  have hdeg := certificate_degree_exact (show threshold n k r ≠ 0 from hB.ne')
  have hkn : k ≤ n := by
    have hh : (n:ℝ)^(1-γ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show 1-γ ≤ 1 by linarith)
    exact_mod_cast hhi.trans hh
  have hdegup := certificate_degree_log hn hkn hl
  change ((certificate n k r).totalDegree:ℝ) ≤ _ at hdegup
  rw [hdeg] at hdegup
  refine ⟨hdeg,single_degree hrs,?_,hdegup⟩
  have hbase : (n:ℝ)^γ ≤ (2:ℝ)^r := by
    apply hlo.trans
    exact_mod_cast ((show k ≤ 4*k^2 by nlinarith [Nat.le_pow (a := k) (by decide : 0<2)]).trans
      (radius_bounds hk).2.1)
  have hlower := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hbase
  rw [Real.log_rpow hn',Real.log_pow] at hlower
  have hconst : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ γ/(2*Real.log 2)*Real.log n := by positivity
  have hhalf : γ/(2*Real.log 2)*Real.log n ≤ (r:ℝ)/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hlower]
  have hr : 2 ≤ r := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    nlinarith [Nat.one_le_pow 2 k hk]
  have hchoose : (r:ℝ)^2 ≤ 4*(r.choose 2:ℝ) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hnat : 2*(t+1).choose 2 = (t+1)*t := by
      simpa [mul_comm] using Nat.choose_succ_right_eq (t+1) 1
    have he : 2*((t+1).choose 2:ℝ) = (t+1:ℝ)*t := by exact_mod_cast hnat
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    rw [ht]; push_cast
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr ht1) (by positivity : 0 ≤ (t:ℝ)+1)]
  nlinarith only [pow_le_pow_left₀ hnonneg hhalf 2,hchoose]

/-- The certificate's edge-disjointness condition is precisely graph-theoretic
independence in mathlib's simple graph. -/
theorem indepSet_iff_disjoint {n : ℕ} (G : EdgeSet n) (S : Vertices n) :
    (graph G).IsIndepSet (↑S : Set (Fin n)) ↔ Disjoint G (pairs S) := by
  rw [SimpleGraph.isIndepSet_iff, Finset.disjoint_left]
  constructor
  · intro hi e he hp
    obtain ⟨hes,htwo⟩ := mem_powersetCard.mp hp
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp htwo
    exact hi (hes (by simp : x ∈ ({x,y}:Vertices n)))
      (hes (by simp : y ∈ ({x,y}:Vertices n))) hxy ⟨hxy,he⟩
  · intro hd x hx y hy hxy hxyG
    exact hd hxyG.2 (mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff,show x ∈ S from hx,show y ∈ S from hy],Finset.card_pair hxy⟩)

end PlantedColoring.IndependentSets
