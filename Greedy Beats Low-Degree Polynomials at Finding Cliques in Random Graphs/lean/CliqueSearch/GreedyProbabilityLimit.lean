import CliqueSearch.GreedyProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! At the target in the paper the stopped greedy scan succeeds with probability
tending to one. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory Filter
open scoped Topology

def greedyTarget (n : ℕ) : ℕ := ⌈(9/10:ℝ)*Real.logb 2 n⌉₊

theorem greedyTarget_tendsto : Tendsto greedyTarget atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  have h := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (2*b)] with n hn
  have hceil := Nat.le_ceil ((9/10:ℝ)*Real.logb 2 n)
  change 2*b ≤ Real.logb 2 n at hn
  exact_mod_cast (show (b:ℝ) ≤ (greedyTarget n:ℝ) from by unfold greedyTarget; linarith)

private theorem greedy_eventual_estimates :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ Real.log n ∧
      (greedyTarget n:ℝ) ≤ (19/20:ℝ)*(Real.log n/Real.log 2) ∧
      (greedyTarget n:ℝ) ≤ n/2 ∧
      (greedyTarget n+1:ℝ)*Real.log n ≤ (n:ℝ)^(1/20:ℝ)/4 := by
  let A : ℝ := 1+1/Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hloglim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have little₁ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have little₂ := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/20)).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hloglim.eventually_ge_atTop 1,
    hloglim.eventually_ge_atTop (20*Real.log 2),little₁.bound (show 0 < Real.log 2/2 by positivity),
    little₂.bound (show 0 < 1/(4*A) by positivity)] with n hn hlog hlarge h₁ h₂
  change 1 ≤ Real.log n at hlog
  change 20*Real.log 2 ≤ Real.log n at hlarge
  have lg : 0 ≤ Real.log n := by linarith
  have hs := Nat.ceil_lt_add_one (show 0 ≤ (9/10:ℝ)*Real.logb 2 n by rw [Real.logb]; positivity)
  change (greedyTarget n:ℝ) < (9/10:ℝ)*(Real.log n/Real.log 2)+1 at hs
  have hl := (le_div_iff₀ h2).mpr hlarge
  have thin : (greedyTarget n:ℝ) ≤ (19/20:ℝ)*(Real.log n/Real.log 2) := by linarith
  have hdiv : (greedyTarget n:ℝ) ≤ Real.log n / Real.log 2 := by linarith
  change ‖Real.log n‖ ≤ Real.log 2/2*‖(n:ℝ)^(1:ℝ)‖ at h₁
  simp only [Real.norm_of_nonneg lg,Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h₁
  have half : (greedyTarget n:ℝ) ≤ n/2 :=
    hdiv.trans ((div_le_iff₀ h2).mpr (by linarith))
  change ‖Real.log n ^ (2:ℝ)‖ ≤ 1/(4*A)*‖(n:ℝ)^(1/20:ℝ)‖ at h₂
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity)] at h₂
  have hz : (greedyTarget n:ℝ)+1 ≤ A*Real.log n := by
    dsimp [A]
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith
  refine ⟨hn,hlog,thin,half,(mul_le_mul_of_nonneg_right hz lg).trans ?_⟩
  have := mul_le_mul_of_nonneg_left h₂ hA.le
  field_simp [ne_of_gt hA] at this
  nlinarith

private theorem greedy_potential_lower (n : ℕ) (hn : 1 ≤ n)
    (hs : (greedyTarget n:ℝ) ≤ (19/20:ℝ)*(Real.log n/Real.log 2))
    (hhalf : (greedyTarget n:ℝ) ≤ n/2) :
    (n:ℝ)^(1/20:ℝ)/2 ≤ ((n-greedyTarget n:ℕ):ℝ)*(1/2:ℝ)^(greedyTarget n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  have hp : (n:ℝ)^(-(19/20):ℝ) ≤ (1/2:ℝ)^(greedyTarget n) := by
    rw [Real.rpow_def_of_pos hn',← Real.exp_log (by norm_num : (0:ℝ)<1/2),← Real.exp_nat_mul,hlog]
    apply Real.exp_le_exp.mpr
    have hx := mul_le_mul_of_nonneg_right hs h2.le
    field_simp [h2.ne'] at hx
    linarith
  have hs' : greedyTarget n ≤ n := by exact_mod_cast (show (greedyTarget n:ℝ) ≤ n by linarith)
  rw [Nat.cast_sub hs']
  have mul := mul_le_mul (show (n:ℝ)/2 ≤ n-greedyTarget n by linarith) hp
    (Real.rpow_nonneg hn'.le _) (by linarith)
  apply le_trans _ mul
  rw [show (1/20:ℝ) = 1+(-(19/20):ℝ) by norm_num, Real.rpow_add hn',Real.rpow_one]
  linarith

theorem greedy_success_tends_to_one (p : unitInterval) (hp : (p:ℝ)=1/2) :
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) p).real
      {G | (greedyClique G (greedyTarget n)).card = greedyTarget n}) atTop (𝓝 1) := by
  let fail := fun n => (SimpleGraph.binomialRandom (Fin n) p).real
    {G | (greedyClique G (greedyTarget n)).card < greedyTarget n}
  have high : ∀ᶠ n : ℕ in atTop, fail n ≤ Real.exp (-((n:ℝ)^(1/20:ℝ)/4)) := by
    filter_upwards [greedy_eventual_estimates] with n H
    obtain ⟨hn,hlog,thin,hhalf,hupper⟩ := H
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have base := greedy_failure_bound (s:=greedyTarget n) p hn
    rw [hp] at base
    apply base.trans
    have hs : (greedyTarget n:ℝ) ≤ n := by linarith
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^(greedyTarget n)*Real.exp (-((n-greedyTarget n:ℕ):ℝ)*(1/2:ℝ)^(greedyTarget n)) := by gcongr
      _ = Real.exp (((greedyTarget n:ℝ)+1)*Real.log n-((n-greedyTarget n:ℕ):ℝ)*(1/2:ℝ)^(greedyTarget n)) := by
        rw [sub_eq_add_neg,Real.exp_add,add_mul,Real.exp_add,Real.exp_nat_mul,one_mul,Real.exp_log hn',neg_mul]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [greedy_potential_lower n hn thin hhalf])
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp tendsto_natCast_atTop_atTop
  have bound : Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)^(1/20:ℝ)/4))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (t.atTop_div_const (by norm_num))
  have low : Tendsto fail atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) high bound
  have hlim := (tendsto_const_nhds (x:=(1:ℝ))).sub low
  rw [sub_zero] at hlim
  apply hlim.congr
  intro n
  let E := {G : Graph n | (greedyClique G (greedyTarget n)).card < greedyTarget n}
  have eq : {G : Graph n | (greedyClique G (greedyTarget n)).card = greedyTarget n} = Eᶜ := by
    ext G
    change (greedyClique G (greedyTarget n)).card = greedyTarget n ↔ ¬ (greedyClique G (greedyTarget n)).card < greedyTarget n
    have := greedyClique_card_le G (greedyTarget n)
    omega
  change 1-(SimpleGraph.binomialRandom (Fin n) p).real E = _
  rw [eq,probReal_compl_eq_one_sub (Set.toFinite E).measurableSet]

end CliqueSearch
