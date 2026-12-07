import CliqueSearch.BudgetEarlyMoment

/-! Uniform choices of the early cutoff, interpolation degree and block intensity. -/
noncomputable section
namespace CliqueSearch
open Filter
open scoped Topology

theorem choose_budget_constants {Γ C : ℝ} (hΓ : 1 < Γ) (hC : 0 < C) :
    ∃ (T : ℝ) (d : ℕ) (σ : ℝ), 0 ≤ T ∧ Odd d ∧ 0 < σ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ σ →
      (1+2*r)*(1+2*r+(T+r)*budgetExpTail T d+8*C/(1+T)) ≤ (1+Γ)/2 := by
  let δ := (Γ-1)/8
  have hd : 0 < δ := by dsimp [δ]; linarith
  let T := 8*C/δ
  have hT : 0 < T := by dsimp [T]; positivity
  have tail : 8*C/(1+T) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : T*δ=8*C := div_mul_cancel₀ _ hd.ne'
    linarith
  have hsmall := (budgetExpTail_tendsto T).eventually_lt_const (show 0 < δ/(T+1) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let d := 2*N+1
  have he := hN d (by dsimp [d]; omega)
  have hb := (lt_div_iff₀ (show 0<T+1 by positivity)).mp he
  have hn := budgetExpTail_nonneg hT.le d
  let f := fun (r : ℝ) => (1+2*r)*(1+2*r+(T+r)*budgetExpTail T d+8*C/(1+T))
  have hval : f 0 < (1+Γ)/2 := by dsimp [f]; simp only [mul_zero,add_zero,one_mul]; dsimp [δ] at tail hb; nlinarith
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hnear := hcont.continuousAt.tendsto.eventually_lt_const hval
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨T,d,ε/2,hT.le,⟨N,rfl⟩,by positivity,?_⟩
  intro r hr hle
  apply (hh ?_).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr]
  linarith

end CliqueSearch
