import PlantedColoring.GraphCount

/-! From the moment estimate for the concrete planted graph to the
likelihood-ratio and weak-refutation conclusions. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace PlantedColoring.Refutation
open GraphLaw Fourier GraphCount DegreeBound

/-- Absence of weak separation in its semantic, mean-zero formulation. -/
theorem no_weak_refutation (P : (n : ℕ) → Law (Edge (Fin n))) (D k : ℕ → ℕ)
    (hsupp : ∀ᶠ n in atTop, ∀ x, 0 < (P n).mass x → (graph x).Colorable (k n))
    (hlim : Tendsto (fun n => uniform (fun x => (projected (P n) (D n) x)^2)) atTop (𝓝 1)) :
    ¬ ∃ (c : (n : ℕ) → Finset (Edge (Fin n)) → ℝ) (B : ℝ),
      ∀ᶠ n in atTop,
        uniform (expansion (degreeFamily (D n)) (c n)) = 0 ∧
        uniform (fun x => (expansion (degreeFamily (D n)) (c n) x)^2) ≤ B ∧
        ∀ x, (graph x).Colorable (k n) → 1 ≤ expansion (degreeFamily (D n)) (c n) x := by
  rintro ⟨c,B,h⟩
  let m n := ∑ S ∈ nonconstantFamily (E := Edge (Fin n)) (D n), (moment (P n) S)^2
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa only [projected_energy, add_sub_cancel_left, sub_self] using
      hlim.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hb : Tendsto (fun n => B * m n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul hm
  have contra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [h, hsupp, hb.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with n hn hs small
    have hl := centered_refutation_criterion (P n) (D n) _ (c n) hs hn.1 hn.2.2
    have hnonneg : 0 ≤ m n := Finset.sum_nonneg (fun S _ => sq_nonneg _)
    exact (not_lt_of_ge (hl.trans (mul_le_mul_of_nonneg_right hn.2.1 hnonneg))) small
  exact contra.exists.elim fun _ hx => hx

/-- The Fourier estimate is uniform in any extra parameter when its constants
and start index are uniform. A fallback uniform law covers empty parameter ranges. -/
theorem uniform_projection {K : Type*} [Nonempty K] (allowed : ℕ → K → Prop)
    (P : (n : ℕ) → K → Law (Edge (Fin n))) (D : ℕ → ℕ)
    {A ε : ℝ} (hA : 2 ≤ A) (hε : 0 < ε) (hD : admissible D)
    (hM : ∀ᶠ n in atTop, ∀ k, allowed n k → ∀ S ∈ nonconstantFamily (E := Edge (Fin n)) (D n),
      |moment (P n k) S| ≤ Real.exp (A*(S.card:ℝ)*Real.log (A*(S.card:ℝ)) -
        (1+ε)*((vertices S).card:ℝ)*logSize n/2)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k, allowed n k →
      |uniform (fun x => (projected (P n k) (D n) x)^2) - 1| < δ := by
  classical
  intro δ hδ
  let bad (n : ℕ) (k : K) := allowed n k ∧
    ¬ |uniform (fun x => (projected (P n k) (D n) x)^2) - 1| < δ
  let k (n : ℕ) := if h : ∃ j, bad n j then h.choose else Classical.choice (inferInstance : Nonempty K)
  let base (n : ℕ) : Law (Edge (Fin n)) := independent (fun _ => 0) (fun _ => by norm_num)
  let W (n : ℕ) := if allowed n (k n) then P n (k n) else base n
  have hh := projected_energy_tends_one W D hA hε hD (hM.mono (by
    intro n h S hS
    by_cases ha : allowed n (k n)
    · simpa only [W,if_pos ha] using h _ ha S hS
    · have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      simpa [W,ha,base,independent_moment,zero_pow (Finset.card_pos.mpr hne).ne'] using
        (Real.exp_pos (A*(S.card:ℝ)*Real.log (A*(S.card:ℝ)) -
          (1+ε)*((vertices S).card:ℝ)*logSize n/2)).le))
  filter_upwards [Metric.tendsto_nhds.mp hh δ hδ] with n hn
  intro j hj
  by_contra hbad
  have hex : ∃ j, bad n j := ⟨j,hj,hbad⟩
  have hk : bad n (k n) := by simpa only [k,dif_pos hex] using hex.choose_spec
  exact hk.2 (by simpa only [Real.dist_eq, W,if_pos hk.1] using hn)

end PlantedColoring.Refutation
