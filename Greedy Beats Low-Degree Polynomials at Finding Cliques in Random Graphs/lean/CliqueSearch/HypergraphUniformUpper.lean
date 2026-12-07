import CliqueSearch.HypergraphFiniteUpper
import CliqueSearch.HypergraphTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Choosing the block parameters for the ordinary uniform hypergraph. -/
noncomputable section
namespace CliqueSearch.Hypergraph.Uniform
open MeasureTheory Filter MvPolynomial
open scoped Topology

private theorem block_parameters {p δ K : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hK : 1 ≤ K)
    (s h : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsl : ∀ᶠ n : ℕ in atTop,(s n:ℝ) ≤ K*Real.log n)
    (hbudget : ∀ᶠ n : ℕ in atTop,1 ≤ p^(h n)*((n:ℝ)^(1-δ))^(s n)) :
    ∀ᶠ n : ℕ in atTop, ∃ (B m : ℕ) (q : ℝ),
      0 < B ∧ B*m ≤ n ∧ 0 < s n ∧ s n ≤ m ∧
      0 < 1/Real.log n ∧ 1/Real.log n ≤ 1/2 ∧ 1 ≤ (B:ℝ)*(1/Real.log n)^2 ∧
      1 ≤ q ∧ 1 ≤ p^(h n)*q^(s n) ∧ 10*(s n:ℝ)*s n*q ≤ (m:ℝ)/2 := by
  have hK2 : 0 < 42*K^2 := by positivity
  have rate := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hd).def (inv_pos.mpr hK2)
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hsl,hbudget, hs.eventually_ge_atTop 1, eventually_ge_atTop 1, hlog,
    tendsto_natCast_atTop_atTop.eventually rate] with n hsl hbud hspos hn hl rate
  let L := Real.log (n:ℝ)
  let q := (n:ℝ)^(1-δ)
  let B := ⌈L^2⌉₊
  let m := ⌈20*(s n:ℝ)^2*q⌉₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl' : 2 ≤ L := hl
  have hq : 1 ≤ q := Real.one_le_rpow hn' (sub_nonneg.mpr hd'.le)
  have hq' : 0 ≤ q := by linarith
  have hs' : 1 ≤ (s n:ℝ) := by exact_mod_cast hspos
  have hsL : (s n:ℝ) ≤ K*L := hsl
  have hB : L^2 ≤ (B:ℝ) := Nat.le_ceil _
  have hm : 20*(s n:ℝ)^2*q ≤ (m:ℝ) := Nat.le_ceil _
  have hB' : (B:ℝ) ≤ 2*L^2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^2)).le.trans (by nlinarith)
  have hg : 1 ≤ (s n:ℝ)^2*q := one_le_mul_of_one_le_of_one_le (by nlinarith) hq
  have hm' : (m:ℝ) ≤ 21*(s n:ℝ)^2*q :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*(s n:ℝ)^2*q)).le.trans (by linarith)
  have hLpow : 42*K^2*L^4 ≤ (n:ℝ)^δ := by
    have hrate : L^4 ≤ (42*K^2)⁻¹*(n:ℝ)^δ := by
      simpa only [Real.norm_eq_abs,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
        abs_of_nonneg (by positivity : 0 ≤ (Real.log (n:ℝ))^4),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),L] using rate
    calc
      (42*K^2)*L^4 ≤ (42*K^2)*((42*K^2)⁻¹*(n:ℝ)^δ) := mul_le_mul_of_nonneg_left hrate hK2.le
      _ = (n:ℝ)^δ := by rw [←mul_assoc,mul_inv_cancel₀ hK2.ne',one_mul]
  have hBm : (B:ℝ)*m ≤ n := by
    calc
      _ ≤ (2*L^2)*(21*(s n:ℝ)^2*q) := mul_le_mul hB' hm' (Nat.cast_nonneg _) (by positivity)
      _ ≤ (42*K^2*L^4)*q := by
        have hsSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hsL 2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hsSq) (show 0 ≤ 42*L^2*q by positivity)]
      _ ≤ (n:ℝ)^δ * q := mul_le_mul_of_nonneg_right hLpow hq'
      _ = _ := by rw [show q = (n:ℝ)^(1-δ) from rfl, ← Real.rpow_add (by linarith : 0 < (n:ℝ))]
                  simp
  refine ⟨B,m,q,?_,by exact_mod_cast hBm,hspos,?_,?_,?_,?_,hq,hbud,?_⟩
  · have : 0 < (B:ℝ) := by nlinarith
    exact_mod_cast this
  · have hsq := mul_le_mul_of_nonneg_left hq (sq_nonneg (s n:ℝ))
    have : (s n:ℝ) ≤ m := by nlinarith only [hm,hs',hsq, mul_nonneg (Nat.cast_nonneg (s n) : (0:ℝ) ≤ s n) (sub_nonneg.mpr hs')]
    exact_mod_cast this
  · exact one_div_pos.mpr (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) hl'
  · change 1 ≤ (B:ℝ) * (1/L)^2
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity : 0 < L^2)]
    simpa using hB
  · linarith only [hm]

/-- The ordinary uniform construction, throughout the range where the
per-vertex entropy exceeds the cost of the required absent edges. Here p
denotes the probability of presence. -/
theorem ordinary_independent_sets (j : ℕ) (hj : 2 ≤ j) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (slack : ∀ᶠ n : ℕ in atTop,
      (-Real.log (1-(p:ℝ)))*((s n).choose j:ℝ) ≤ (1-δ)*(s n:ℝ)*Real.log n) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ P : Fin n → MvPolynomial (UniformEdge (Fin n) j) ℝ,
        (∀ v,(P v).totalDegree ≤ 6*(s n).choose j) ∧
        let f := fun (g : UniformGraph j n) v => eval (edgeValue g) (P v)
        (∫ g,energy (f g) ∂edgeLaw (UniformEdge (Fin n) j) p) ≤ Γ*s n ∧
        (edgeLaw (UniformEdge (Fin n) j) p).real {g | ¬exactSuccess g (f g) (s n)} ≤
          8/Real.log n := by
  let q := unitInterval.symm p
  let L := -Real.log (q:ℝ)
  have hq : 0 < (q:ℝ) := sub_pos.mpr hp'
  have hq' : (q:ℝ) < 1 := by change 1-(p:ℝ)<1;linarith
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq hq')
  let A := (2:ℝ)^j*j.factorial
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hsmall : ∀ᶠ n : ℕ in atTop,(s n:ℝ) ≤ (1+A/L)*Real.log n := by
    filter_upwards [slack,hs.eventually_ge_atTop (2*j),eventually_ge_atTop 1] with n h hbig hn
    have hs1 : 1 ≤ (s n:ℝ) := by exact_mod_cast (show 1 ≤ s n by omega)
    have hs0 : 0 < (s n:ℝ) := by linarith
    have hln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hpow : (s n:ℝ)^2 ≤ (s n:ℝ)^j := pow_le_pow_right₀ hs1 hj
    have hsub := hpow.trans (choose_lower_half _ _ hbig)
    change L*((s n).choose j:ℝ) ≤ (1-δ)*(s n:ℝ)*Real.log n at h
    have weak : L*((s n).choose j:ℝ) ≤ (s n:ℝ)*Real.log n := by
      nlinarith only [h,mul_nonneg hd.le (mul_nonneg hs0.le hln)]
    have hh : (s n:ℝ)*L ≤ A*Real.log n := by
      apply le_of_mul_le_mul_left (a := (s n:ℝ)) _ hs0
      change (s n:ℝ)^2 ≤ A*((s n).choose j:ℝ) at hsub
      nlinarith only [mul_le_mul_of_nonneg_left hsub hL.le,mul_le_mul_of_nonneg_left weak hA]
    have hh' := (le_div_iff₀ hL).mpr hh
    calc
      _ ≤ A*Real.log n/L := hh'
      _ ≤ (1+A/L)*Real.log n := by rw [add_mul,one_mul,div_mul_eq_mul_div];linarith
  have hbud : ∀ᶠ n : ℕ in atTop,
      1 ≤ (q:ℝ)^((s n).choose j)*((n:ℝ)^(1-δ))^(s n) := by
    filter_upwards [slack,eventually_ge_atTop 1] with n h hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (Real.log_nonneg_iff (mul_pos (pow_pos hq _) (pow_pos (Real.rpow_pos_of_pos hpos _) _))).mp
    rw [Real.log_mul (pow_ne_zero _ hq.ne') (pow_ne_zero _ (Real.rpow_pos_of_pos hpos _).ne'),
      Real.log_pow,Real.log_pow,Real.log_rpow hpos]
    change (-Real.log (q:ℝ))*((s n).choose j:ℝ) ≤ (1-δ)*(s n:ℝ)*Real.log n at h
    linarith
  obtain ⟨Γ,hΓ,build⟩ := finite_upper_bound
  refine ⟨Γ,hΓ,?_⟩
  have hK : 1 ≤ 1+A/L := by linarith [div_nonneg hA hL.le]
  filter_upwards [block_parameters hd hd' hK s (fun n => (s n).choose j) hs hsmall hbud] with n hh
  obtain ⟨B,m,z,hB,hBm,hsn,hsm,hr,hr',hBr,hz,hbudget,hsize⟩ := hh
  have had := retention_admissible j q hsn (r:=1/Real.log n) (by linarith) hz hbudget hsize
  obtain ⟨P,hP,hc,hf⟩ := build j n B m (s n) q (1/Real.log n) z (by omega) hB hBm hsn hsm
    hr hr' hBr (zero_le_one.trans hz) hbudget hsize had
  have eq : vacantLaw j n q = edgeLaw (UniformEdge (Fin n) j) p := by
    change edgeLaw _ (unitInterval.symm (unitInterval.symm p)) = _
    simp
  rw [eq] at hc hf
  refine ⟨P,hP,hc,?_⟩
  simpa only [mul_one_div] using hf


/-- The construction applies at every fixed fraction of the leading
maximum size. The same fraction already provides slack in the budget. -/
theorem slack_of_fixed_fraction {j s n : ℕ} (hj : 2 ≤ j) {p δ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hδ : 0 < δ) (hδ' : δ < 1) (hn : 1 ≤ n)
    (hs : (s:ℝ) ≤ (1-δ)*((j.factorial:ℝ)*Real.logb (1/p) n)^(((j-1:ℕ):ℝ)⁻¹)) :
    (-Real.log p)*(s.choose j:ℝ) ≤ (1-δ)*(s:ℝ)*Real.log n := by
  let L := -Real.log p
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hp hp')
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  let X := (j.factorial:ℝ)*(Real.log n/L)
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog hL.le)
  have hf : 0 < (j.factorial:ℝ) := by positivity
  have hs' : (s:ℝ) ≤ (1-δ)*X^(((j-1:ℕ):ℝ)⁻¹) := by
    simpa [X,L,Real.logb,one_div,Real.log_inv] using hs
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg s) hs' (j-1)
  rw [mul_pow,Real.rpow_inv_natCast_pow hX (by omega : j-1 ≠ 0)] at hpow
  have hδpow : (1-δ)^(j-1) ≤ 1-δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by linarith : 0 ≤ 1-δ)
      (by linarith : 1-δ ≤ 1) (by omega : 1 ≤ j-1)
  have hp'': (s:ℝ)^j ≤ ((1-δ)*X)*(s:ℝ) := by
    rw [show j = (j-1)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_right hδpow hX)) (Nat.cast_nonneg _)
  have hch := (le_div_iff₀ hf).mp (Nat.choose_le_pow_div (α:=ℝ) j s)
  have h : (s.choose j:ℝ)*(j.factorial:ℝ) ≤ ((1-δ)*X)*(s:ℝ) := hch.trans hp''
  change L*(s.choose j:ℝ) ≤ _
  apply le_of_mul_le_mul_right (a := (j.factorial:ℝ)) _ hf
  have hX' : X*L = (j.factorial:ℝ)*Real.log n := by dsimp [X];field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h hL.le,congrArg (fun b : ℝ => (1-δ)*(s:ℝ)*b) hX']


/-- Explicit degree of order (log n)^(r/(r-1)) below the leading maximum
size. Both constants are chosen before n varies. -/
theorem ordinary_fixed_fraction_upper (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hfrac : ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (1-δ)*
      ((r.factorial:ℝ)*Real.logb (1/(1-(p:ℝ))) n)^(((r-1:ℕ):ℝ)⁻¹)) :
    ∃ Γ C : ℝ, 0 < Γ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ P : Fin n → MvPolynomial (UniformEdge (Fin n) r) ℝ,
        (∀ v,((P v).totalDegree:ℝ) ≤ C*(Real.log n)^((r:ℝ)/((r-1:ℕ):ℝ))) ∧
        let f := fun (g : UniformGraph r n) v => eval (edgeValue g) (P v)
        (∫ g,energy (f g) ∂edgeLaw (UniformEdge (Fin n) r) p) ≤ Γ*s n ∧
        (edgeLaw (UniformEdge (Fin n) r) p).real {g | ¬exactSuccess g (f g) (s n)} ≤ 8/Real.log n := by
  let q := 1-(p:ℝ)
  let β := ((r-1:ℕ):ℝ)⁻¹
  have hq : 0 < q := sub_pos.mpr hp'
  have hq' : q < 1 := by dsimp [q];linarith
  let A := (r.factorial:ℝ)/(-Real.log q)
  have hA : 0 < A := div_pos (by positivity) (neg_pos.mpr (Real.log_neg hq hq'))
  have slack : ∀ᶠ n : ℕ in atTop, (-Real.log q)*((s n).choose r:ℝ) ≤ (1-δ)*(s n:ℝ)*Real.log n := by
    filter_upwards [hfrac,eventually_ge_atTop 1] with n h hn
    exact slack_of_fixed_fraction hr hq hq' hd hd' hn h
  obtain ⟨Γ,hΓ,event⟩ := ordinary_independent_sets r hr p hp hp' δ hd hd' s hs slack
  refine ⟨Γ,6*A^(β*(r:ℝ)),hΓ,by positivity,?_⟩
  filter_upwards [event,hfrac,eventually_ge_atTop 1] with n he hf hn
  obtain ⟨P,hP,hcost,hgood⟩ := he
  refine ⟨P,?_,hcost,hgood⟩
  intro v
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hs' : (s n:ℝ) ≤ (A*Real.log n)^β := by
    have heq : (r.factorial:ℝ)*Real.logb (1/q) n = A*Real.log n := by
      dsimp [A,Real.logb];rw [one_div,Real.log_inv];ring
    change (s n:ℝ) ≤ (1-δ)*((r.factorial:ℝ)*Real.logb (1/q) n)^β at hf
    rw [heq] at hf
    linarith [mul_nonneg hd.le (Real.rpow_nonneg (mul_nonneg hA.le hl) β)]
  have hdeg : ((P v).totalDegree:ℝ) ≤ 6*((s n).choose r:ℝ) := by exact_mod_cast hP v
  have hc : ((s n).choose r:ℝ) ≤ (s n:ℝ)^r := by exact_mod_cast Nat.choose_le_pow (s n) r
  have heq : (r:ℝ)/((r-1:ℕ):ℝ) = β*(r:ℝ) := by dsimp [β];ring
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hs' r
  rw [←Real.rpow_mul_natCast (mul_nonneg hA.le hl),Real.mul_rpow hA.le hl] at hh
  rw [heq]
  linarith

end CliqueSearch.Hypergraph.Uniform
