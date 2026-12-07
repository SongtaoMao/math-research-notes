import PlantedColoring.IndependentSets

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! All candidate independent sets contribute the same highest degree after
identifying the edge variables. Thus this term survives their sum. -/
noncomputable section
open scoped BigOperators Topology
open Finset MvPolynomial Filter
namespace PlantedColoring.IndependentSets

private abbrev u : MvPolynomial Unit ℚ := 1 - X ()

private theorem degree_u : u.totalDegree = 1 := by
  apply le_antisymm
  · simpa [u] using (totalDegree_sub (1 : MvPolynomial Unit ℚ) (X ()))
  · have h := totalDegree_sub (1 : MvPolynomial Unit ℚ) u
    simpa [u] using h

private theorem u_ne : u ≠ 0 := fun h => by simpa [h] using degree_u

private theorem degree_u_pow (d : ℕ) : (u^d).totalDegree = d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ u_ne) u_ne, ih, degree_u]

theorem countPolynomial_degree_exact {n r : ℕ} (hr : r ≤ n) :
    (countPolynomial n r).totalDegree = r.choose 2 := by
  apply le_antisymm (degree_countPolynomial n r)
  let f : Vertices n → Unit := fun _ => ()
  have h : rename f (countPolynomial n r) = C (n.choose r : ℚ) * u^(r.choose 2) := by
    rw [countPolynomial, map_sum]
    calc
      _ = ∑ _S ∈ sizeSets n r, u^(r.choose 2) := by
        apply sum_congr rfl
        intro S hS
        simp [map_prod, map_sub, f, u, pairs, (mem_powersetCard.mp hS).2]
      _ = _ := by simp [sizeSets, nsmul_eq_mul]
  have hcoeff : (C (n.choose r : ℚ) : MvPolynomial Unit ℚ) ≠ 0 := by
    simp [Nat.ne_of_gt (Nat.choose_pos hr)]
  have hl := totalDegree_rename_le f (countPolynomial n r)
  rwa [h, totalDegree_mul_of_isDomain hcoeff (pow_ne_zero _ u_ne), totalDegree_C, zero_add,
    degree_u_pow] at hl

theorem certificate_degree_exact {n k r : ℕ} (hB : threshold n k r ≠ 0) :
    (certificate n k r).totalDegree = r.choose 2 := by
  have hr : r ≤ n/k := by
    by_contra! h
    exact hB (by simp [threshold, Nat.choose_eq_zero_of_lt h])
  have hC : (MvPolynomial.C (threshold n k r : ℚ)⁻¹ : MvPolynomial (Vertices n) ℚ) ≠ 0 := by
    simp [hB]
  by_cases hP : countPolynomial n r = 0
  · simpa [certificate, hP] using countPolynomial_degree_exact (hr.trans (Nat.div_le_self ..))
  · rw [certificate, totalDegree_mul_of_isDomain hC hP, totalDegree_C, zero_add,
      countPolynomial_degree_exact (hr.trans (Nat.div_le_self ..))]

private theorem choose_two_lower (r : ℕ) (hr : 2 ≤ r) :
    (r:ℝ)^2 ≤ 4 * (r.choose 2 : ℕ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ t ht ih =>
    rw [show (t+1).choose 2 = t.choose 1 + t.choose 2 from Nat.choose_succ_succ .., Nat.choose_one_right]
    push_cast
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith

/-- The certificate in the paper really has order log² n under the stated
color regime. Both displayed constants are independent of n and k. -/
theorem degree_log_squared (k : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hreg : ∀ᶠ n : ℕ in atTop, (n:ℝ)^γ ≤ k n ∧ (k n:ℝ) ≤ (n:ℝ)^(1-γ)) :
    ∀ᶠ n : ℕ in atTop,
      ((γ/(2*Real.log 2))*Real.log n)^2 ≤ (certificate n (k n) (radius (k n))).totalDegree ∧
      ((certificate n (k n) (radius (k n))).totalDegree : ℝ) ≤
      ((4/Real.log 2+1)*Real.log n)^2 := by
  have hconst : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hreg, (strong_separation k hγ hreg).1, eventually_ge_atTop 2,
    hlim.eventually_ge_atTop 1] with n hreg' hsep hn hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0:ℝ) < n := by linarith
  have hkpos : 0 < k n := by exact_mod_cast (Real.rpow_pos_of_pos hnpos γ).trans_le hreg'.1
  have hB : threshold n (k n) (radius (k n)) ≠ 0 := by
    intro hz
    let col : (graph (∅ : EdgeSet n)).Coloring (Fin (k n)) :=
      SimpleGraph.Coloring.mk (fun _ => ⟨0,hkpos⟩) (by intro i j hij; exact (Finset.notMem_empty _ hij.2).elim)
    have h1 := hsep ∅ ⟨col⟩
    norm_num [certificate,hz] at h1
  have hkn : k n ≤ n := by
    have hh : (n:ℝ)^(1-γ) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1-γ ≤ 1 by linarith)
    exact_mod_cast hreg'.2.trans hh
  refine ⟨?_,certificate_degree_log hn hkn hl⟩
  have hk4 : k n ≤ 4*(k n)^2 := by nlinarith [Nat.le_pow (by decide : 0 < 2) (a := k n)]
  have hkpow : k n ≤ 2^(radius (k n)) := hk4.trans (Nat.le_pow_clog (by decide) _)
  have hbase : (n:ℝ)^γ ≤ (2:ℝ)^(radius (k n)) := hreg'.1.trans (by exact_mod_cast hkpow)
  have hlower := Real.log_le_log (Real.rpow_pos_of_pos hnpos _) hbase
  rw [Real.log_rpow hnpos, Real.log_pow] at hlower
  have hr : 2 ≤ radius (k n) := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    nlinarith [Nat.one_le_pow 2 (k n) hkpos]
  have hnonneg : 0 ≤ (γ/(2*Real.log 2))*Real.log n := by positivity
  have hhalf : (γ/(2*Real.log 2))*Real.log n ≤ (radius (k n):ℝ)/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hlower]
  have hs := pow_le_pow_left₀ hnonneg hhalf 2
  rw [certificate_degree_exact hB]
  nlinarith [choose_two_lower (radius (k n)) hr]

end PlantedColoring.IndependentSets
