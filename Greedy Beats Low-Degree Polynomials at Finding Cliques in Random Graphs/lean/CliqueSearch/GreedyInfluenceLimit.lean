import CliqueSearch.GreedyInfluence
import CliqueSearch.GreedyProbabilityLimit

/-! The stopped greedy clique realizes the cubic order of off-vertex influence. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory Filter BiasedCube
open scoped Topology

theorem greedy_wein_success_iff {n s : ℕ} (G : Graph n) {τ : ℝ} (hτ : 0 ≤ τ) :
    success G (greedyPoint s G) s τ ↔ (greedyClique G s).card = s := by
  constructor
  · intro h
    apply le_antisymm (greedyClique_card_le G s)
    apply h.1.trans (Finset.card_le_card ?_)
    intro i hi
    by_contra miss
    have hu := (Finset.mem_filter.mp (mem_rounded.mp hi).1).2
    norm_num [greedyPoint,cliqueVector,miss] at hu
  · intro h
    have base := success_of_clique_scores (greedyClique_isClique G s) h.ge
      (y:=(greedyPoint s G).ofLp) (fun i hi => by simp [greedyPoint,cliqueVector,hi])
      (fun i hi => by simp [greedyPoint,cliqueVector,hi])
    exact ⟨base.1,base.2.trans (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _))⟩

theorem greedy_wein_success_tends_to_one (p : unitInterval) (hp : (p:ℝ)=1/2) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) p).real
      {G | success G (greedyPoint (greedyTarget n) G) (greedyTarget n) τ}) atTop (𝓝 1) := by
  simpa only [greedy_wein_success_iff _ hτ] using greedy_success_tends_to_one p hp

theorem greedy_cubic_influence (p : unitInterval) (hp : (p:ℝ)=1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let s := greedyTarget n
      let g := @greedyPoint n s
      c*(s:ℝ)^3 ≤ ∑ i, offCharge p g i ∧
        ∑ i, offCharge p g i ≤ vectorInfluence p g ∧
        vectorInfluence p g ≤ (s:ℝ)^2*((s:ℝ)-1)/2 := by
  obtain ⟨C,hC,cubic⟩ := fixed_seed_cubic p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
    (3/4) (by norm_num)
  let a := 1/(16*C^3)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,ha,?_⟩
  have hs : Tendsto (fun n => (greedyTarget n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp greedyTarget_tendsto
  have hpow := (tendsto_pow_atTop (n:=3) (by decide : 3 ≠ 0)).comp hs
  have hgood := (greedy_success_tends_to_one p hp).eventually_const_lt (by norm_num : (1/2:ℝ)<1)
  filter_upwards [hgood,hs.eventually_ge_atTop 1,hpow.eventually_ge_atTop (16*C^3)] with n hgood hs₁ hs₃
  let s := greedyTarget n
  let g := @greedyPoint n s
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let E := {G : Graph n | (greedyClique G s).card = s}
  let J := ∑ i, offCharge p g i
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 g i
  have hsub : E ⊆ {G : Graph n | (s:ℝ) ≤ ((greedyClique G s).card:ℝ)} :=
    fun G h => by change (greedyClique G s).card = s at h; simp [h]
  have hprob : 1/2 ≤ μ.real E := hgood.le
  have hcount : (s:ℝ)/2 ≤ ∫ G, ((greedyClique G s).card:ℝ) ∂μ := by
    have hh := (mul_le_mul_of_nonneg_left (hprob.trans (measureReal_mono (μ:=μ) hsub (measure_ne_top _ _)))
      (Nat.cast_nonneg s)).trans (mul_meas_ge_le_integral_of_nonneg (f:=fun G : Graph n => ((greedyClique G s).card:ℝ))
        (ae_of_all μ fun _ => Nat.cast_nonneg _) Integrable.of_finite (s:ℝ))
    linarith
  rw [greedy_count_eq_mass] at hcount
  have H : (s:ℝ)/2 ≤ C*(1+J)^(1/3:ℝ) := hcount.trans (cubic n s g
    (fun G => cliqueVector_mem (greedyClique_isClique G s) (greedyClique_card_le G s)))
  have cube := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)/2 by positivity) H 3
  rw [mul_pow,← Real.rpow_mul_natCast (show 0 ≤ 1+J by linarith)] at cube
  norm_num at cube
  change 16*C^3 ≤ (s:ℝ)^3 at hs₃
  have lhs : a*(s:ℝ)^3 ≤ J := by
    dsimp [a]
    field_simp [hC.ne']
    nlinarith only [cube,hs₃]
  have hsN : 1 ≤ s := by exact_mod_cast hs₁
  have ch : 2*((s.choose 2 : ℕ):ℝ) ≤ (s:ℝ)*((s:ℝ)-1) := by
    have hn : (s.choose 2)*2 ≤ s*(s-1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_le_self _ _
    have hc : ((s.choose 2 : ℕ):ℝ)*2 ≤ (s:ℝ)*((s-1:ℕ):ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub hsN,Nat.cast_one] at hc
    linarith
  refine ⟨lhs,off_influence_le_total p g,?_⟩
  have up := greedy_influence_upper (n:=n) p s
  apply up.trans
  rw [hp]
  change (1-(1/2:ℝ))*(2*s)*((s.choose 2:ℕ):ℝ) ≤ (s:ℝ)^2*((s:ℝ)-1)/2
  nlinarith only [mul_le_mul_of_nonneg_left ch (Nat.cast_nonneg s)]

end CliqueSearch
