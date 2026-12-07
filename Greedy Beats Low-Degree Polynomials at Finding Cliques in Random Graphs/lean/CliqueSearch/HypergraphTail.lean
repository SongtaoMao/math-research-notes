import CliqueSearch.HypergraphPartiteLower
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Quantitative first moment bounds for ordinary hypergraphs. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube
open scoped BigOperators

/-- If t is well above r, its r-subsets number at least (t/2)^r / r!. -/
theorem choose_lower_half (t r : ℕ) (hr : 2*r ≤ t) :
    (t:ℝ)^r ≤ 2^r*(r.factorial:ℝ)*(t.choose r:ℝ) := by
  have h : (t:ℝ) ≤ 2*((t+1-r : ℕ):ℝ) := by exact_mod_cast (show t ≤ 2*(t+1-r) by omega)
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h r
  rw [mul_pow] at h'
  have hc := (div_le_iff₀ (by positivity : (0:ℝ) < r.factorial)).mp (Nat.pow_le_choose (α:=ℝ) r t)
  exact h'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (2:ℝ)^r by positivity)])

/-- The exact first moment has an exponential tail once the number of edges
in a candidate dominates its vertex entropy. The threshold is of order
(log (2+b))^(1/(r-1)). -/
theorem choose_tail_exp (b t r : ℕ) (hr : 2*r ≤ t) (hr' : 0 < r)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (h : (2:ℝ)^r*r.factorial*(1+Real.log (2+b)) ≤ (-Real.log q)*(t:ℝ)^(r-1)) :
    (b.choose t:ℝ)*q^(t.choose r) ≤ Real.exp (-(t:ℝ)) := by
  have hchoose : (b.choose t:ℝ) ≤ ((2:ℝ)+b)^t :=
    (show (b.choose t:ℝ) ≤ (b:ℝ)^t by exact_mod_cast Nat.choose_le_pow b t).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
  have hq₀ := (Real.log_neg hq hq').le
  have hc := choose_lower_half t r hr
  have hs : (t:ℝ)^(r-1)*t = (t:ℝ)^r := by
    rw [← pow_succ, Nat.sub_add_cancel hr']
  have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t : (0:ℝ) ≤ _)
  rw [mul_assoc (-Real.log q),hs] at hh
  have hh' : (t:ℝ)*(1+Real.log (2+b)) ≤ (-Real.log q)*(t.choose r) := by
    apply (le_of_mul_le_mul_left (a := (2:ℝ)^r*r.factorial) ?_ (by positivity))
    nlinarith only [hh,mul_le_mul_of_nonneg_left hc (neg_nonneg.mpr hq₀)]
  calc
    _ ≤ ((2:ℝ)+b)^t*q^(t.choose r) := mul_le_mul_of_nonneg_right hchoose (pow_nonneg hq.le _)
    _ = Real.exp ((t:ℝ)*Real.log (2+b)+(t.choose r:ℝ)*Real.log q) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity),Real.exp_log hq]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)


/-- Multiply the probability bound at half the target by the full target.
Above the first-moment threshold the resulting right side is at most four. -/
theorem success_size_from_tail (s : ℕ) (π L : ℝ) (hπ : π ≤ 1) (hL : 0 ≤ L)
    (h : ∀ t ≤ s, L ≤ (t:ℝ) → π ≤ Real.exp (-(t:ℝ)) + (1:ℝ)/((s-t+1 : ℕ):ℝ)) :
    s*π ≤ 4 + 2*L := by
  let t := s/2
  have ts : t ≤ s := Nat.div_le_self _ _
  have ss : (s:ℝ) ≤ 2*t+1 := by exact_mod_cast (show s ≤ 2*t+1 by dsimp [t]; omega)
  by_cases ht : L ≤ (t:ℝ)
  · have he : (s:ℝ)*Real.exp (-(t:ℝ)) ≤ 2 := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (t:ℝ)]
    have hf : (s:ℝ)*((1:ℝ)/((s-t+1:ℕ):ℝ)) ≤ 2 := by
      rw [← mul_div_assoc,mul_one]
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show s ≤ 2*(s-t+1) by dsimp [t]; omega)
    have hi := mul_le_mul_of_nonneg_left (h t ts ht) (Nat.cast_nonneg s : (0:ℝ) ≤ _)
    linarith only [mul_add (s:ℝ) (Real.exp (-(t:ℝ))) ((1:ℝ)/((s-t+1:ℕ):ℝ)),hi,he,hf,hL]
  · have hi := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg s : (0:ℝ) ≤ _)
    linarith

/-- Quantitative expected successful size at a fixed seed in the ordinary
model, prior to simplifying the entry from the deterministic label count. -/
theorem uniform_success_size {V : Type*} [Fintype V] (r s D : ℕ) (hr : 2 ≤ r)
    (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (P : V → MvPolynomial (UniformEdge V r) ℝ) (hd : ∀ i, (P i).totalDegree ≤ D) :
    let f := fun i (g : UniformEdge V r → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P i)
    let W := ∑ i, ∫ g, f i g ^ 2 ∂edgeLaw (UniformEdge V r) p
    let C := ((noiseRadius p)⁻¹ ^ 4)^D
    let q := 1-(p:ℝ)
    let β := ((r-1:ℕ):ℝ)⁻¹
    (s:ℝ)*(edgeLaw (UniformEdge V r) p).real (uniformSuccess r s f) ≤
      4+2*(2*r+(((2:ℝ)^r*r.factorial/(-Real.log q))*
        (1+Real.log (2+C*W*(1+W))))^β) := by
  classical
  intro f W C q β
  have hq : 0 < q := sub_pos.mpr hp'
  have hq' : q < 1 := by dsimp [q]; linarith
  have hlog := neg_pos.mpr (Real.log_neg hq hq')
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => integral_nonneg fun g => sq_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨B,hB,hout⟩ := high_outside_labels p hp hp' D P hd
  change (B.card:ℝ) ≤ C*W*(1+W) at hB
  let a := ((2:ℝ)^r*r.factorial/(-Real.log q))*(1+Real.log (2+C*W*(1+W)))
  have hL : 0 ≤ Real.log (2+C*W*(1+W)) := Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hC hW) (show 0 ≤ 1+W by linarith)])
  have ha : 0 ≤ a := mul_nonneg (div_nonneg (by positivity) hlog.le) (by linarith)
  apply success_size_from_tail _ _ (2*r+a^β) measureReal_le_one (by positivity)
  intro t ht hbig
  have hr' : 2*r ≤ t := by
    exact_mod_cast (show (2:ℝ)*r ≤ t by linarith [Real.rpow_nonneg ha β])
  have hpow : a ≤ (t:ℝ)^(r-1) := by
    have hrt : a^β ≤ (t:ℝ) := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    have := pow_le_pow_left₀ (Real.rpow_nonneg ha _) hrt (r-1)
    rwa [Real.rpow_inv_natCast_pow ha (by omega : r-1 ≠ 0)] at this
  have hlogB := Real.log_le_log (by positivity : 0 < 2+(B.card:ℝ))
    (add_le_add_right hB 2)
  have hcut : (2:ℝ)^r*r.factorial*(1+Real.log (2+B.card)) ≤ (-Real.log q)*(t:ℝ)^(r-1) := by
    have ha' : (2:ℝ)^r*r.factorial*(1+Real.log (2+C*W*(1+W))) ≤
        (t:ℝ)^(r-1)*(-Real.log q) := by
      apply (div_le_iff₀ hlog).mp
      simpa [a,div_mul_eq_mul_div] using hpow
    nlinarith only [ha',mul_le_mul_of_nonneg_left hlogB (show 0 ≤ (2:ℝ)^r*r.factorial by positivity)]
  apply (uniform_success_split r s t p B f ht).trans
  exact add_le_add (choose_tail_exp _ _ _ hr' (by omega) q hq hq' hcut)
    (div_le_div_of_nonneg_right hout (Nat.cast_nonneg _))

end CliqueSearch.Hypergraph
