import CliqueSearch.HypergraphBlockLaw
import CliqueSearch.Centered

/-! Deterministic low-degree search for an independent set of fixed size
in the ordinary uniform hypergraph. The block parameters are explicit. -/
noncomputable section
namespace CliqueSearch.Hypergraph.Uniform
open CliqueSearch.Hypergraph MeasureTheory ProbabilityTheory MvPolynomial Classical
open scoped BigOperators ENNReal

def exactSuccess {j n : ℕ} (g : UniformGraph j n) (y : Fin n → ℝ) (s : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = s ∧ g ∈ absentOn (inducedEdges S j) ∧
    (∀ v ∈ S,y v = 1) ∧ ∀ v ∉ S,y v ≤ 0

private theorem fix_retained {j n s : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : unitInterval) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → UniformGraph j n → Fin n → ℝ) (δ E : ℝ) (hδ : 0 < δ) (hE : 0 < E)
    (hfail : (jointLaw j n p ν).real {x | ¬exactSuccess x.1 (f x.2 x.1) s} ≤ δ)
    (hcost : (∫ x, energy (f x.2 x.1) ∂jointLaw j n p ν) ≤ E) :
    ∃ a, (vacantLaw j n p).real {g | ¬exactSuccess g (f a g) s} ≤ 2*δ ∧
      (∫ g,energy (f a g) ∂vacantLaw j n p) ≤ 2*E := by
  classical
  let μ := vacantLaw j n p
  let A := fun a => {G : UniformGraph j n | ¬exactSuccess G (f a G) s}
  let F := fun a => μ.real (A a)
  let N := fun a => ∫ G, energy (f a G) ∂μ
  let P := jointLaw j n p ν
  have hs : ∑ a : Ω, ν.real {a} = 1 := by simp
  have weighted (v : Ω → ℝ) : ∫ a, v a ∂ν = ∑ a : Ω, ν.real {a}*v a := by
    simpa only [smul_eq_mul] using integral_fintype (μ:=ν) (f:=v) Integrable.of_finite
  have he (a) : 0 ≤ N a := integral_nonneg (fun G => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf : ∑ a : Ω, ν.real {a} * F a ≤ δ := by
    rw [← weighted F]
    let bad := {x : UniformGraph j n × Ω | x.1 ∈ A x.2}
    let I := bad.indicator (1 : UniformGraph j n × Ω → ℝ)
    have hi (a) : (fun G => I (G,a)) = (A a).indicator (1 : UniformGraph j n → ℝ) := by ext G; rfl
    have hprod := integral_prod_symm (μ := μ) (ν := ν) I Integrable.of_finite
    simp_rw [hi, integral_indicator_one (.of_discrete : MeasurableSet (A _))] at hprod
    change (∫ a, μ.real (A a) ∂ν) ≤ δ
    rw [← hprod]
    exact (integral_indicator_one (μ := P) (.of_discrete : MeasurableSet bad)).le.trans hfail
  have hn : ∑ a : Ω, ν.real {a} * N a ≤ E := by
    rw [← weighted N]
    exact (integral_prod_symm (μ := μ) (ν := ν) (fun x => energy (f x.2 x.1)) Integrable.of_finite).symm.le.trans hcost
  obtain ⟨a,h₁,h₂⟩ := fix_two_averages (fun a : Ω => ν.real {a}) F N (fun _ => measureReal_nonneg)
    hs (fun _ => measureReal_nonneg) he hδ hE hf hn
  exact ⟨a,h₁,h₂⟩

theorem countLaw_integral (j m s : ℕ) (p ρ : unitInterval) (v : ℕ → ℝ) :
    (∫ z, v z ∂countLaw j m s p ρ) = ∫ ω, v (localCount j m s ω) ∂sampleLaw j p ρ (Finset.univ.powersetCard s) :=
  integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete

theorem countLaw_integrable (j m s : ℕ) (p ρ : unitInterval) (v : ℕ → ℝ) :
    Integrable v (countLaw j m s p ρ) := by
  have : IsProbabilityMeasure (sampleLaw j p ρ (Finset.univ.powersetCard s : Finset (Finset (Fin m)))) := by
    unfold sampleLaw; infer_instance
  exact (integrable_map_measure AEStronglyMeasurable.of_discrete Measurable.of_discrete.aemeasurable).mpr
    Integrable.of_finite

/-- Admissibility of the retention probability follows already from the
    numerical overlap bound. The binomial lower bound is the case t=s of
    the sampling-without-replacement estimate. -/
theorem retention_admissible (j : ℕ) {m s : ℕ} (p : unitInterval) {r q : ℝ}
    (hs : 0 < s) (hr : r ≤ 1) (hq : 1 ≤ q)
    (budget : 1 ≤ (p:ℝ)^(s.choose j)*q^s)
    (small : 10*(s:ℝ)*s*q ≤ (m:ℝ)/2) : r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose j) := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have q0 : 0 ≤ q := by linarith
  have sq : (s:ℝ)*q ≤ m := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 10*s by linarith)
      (mul_nonneg (Nat.cast_nonneg s) q0)
    nlinarith only [h,small,Nat.cast_nonneg (α:=ℝ) m]
  have sm : s ≤ m := by
    have h := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) s)
    exact_mod_cast (show (s:ℝ) ≤ m by linarith)
  have ratio := choose_ratio_pow s m s sm le_rfl
  simp only [Nat.choose_self,one_mul] at ratio
  have ratio' : (m:ℝ)^s ≤ (m.choose s:ℝ)*(s:ℝ)^s := by exact_mod_cast ratio
  have hqs : q^s ≤ (m.choose s:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos (show (0:ℝ)<s by linarith) s)
    rw [← mul_pow, mul_comm q]
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg s) q0) sq _).trans ratio'
  exact hr.trans (budget.trans ((mul_le_mul_of_nonneg_left hqs (pow_nonneg p.2.1 _)).trans_eq (mul_comm _ _)))

/-- The energy constant is uniform in the density, the number of blocks,
    and their size. The finite assumptions are exactly the numerical choices
    made before the moment calculation in Section 3. -/
theorem finite_upper_bound :
    ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (j n B m s : ℕ) (p : unitInterval) (r q : ℝ),
      0 < j → 0 < B → B*m ≤ n → 0 < s → s ≤ m → 0 < r → r ≤ 1/2 → 1 ≤ (B:ℝ)*r^2 →
      0 ≤ q → 1 ≤ (p:ℝ)^(s.choose j)*q^s → 10*(s:ℝ)*s*q ≤ (m:ℝ)/2 →
      r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose j) →
      ∃ polys : Fin n → MvPolynomial (UniformEdge (Fin n) j) ℝ,
        (∀ v,(polys v).totalDegree ≤ 6*s.choose j) ∧
        let f := fun (g : UniformGraph j n) (v : Fin n) => eval (edgeValue g) (polys v)
        (∫ g,energy (f g) ∂vacantLaw j n p) ≤ Γ₀*s ∧
        (vacantLaw j n p).real {g | ¬exactSuccess g (f g) s} ≤ 8*r := by
  classical
  obtain ⟨K,hK,gate⟩ := gate_budget_from_factorial_moments
  refine ⟨2*K, by positivity, ?_⟩
  intro j n B m s p r q hj hB hn hs hsm hr hr' hBr hq hbud hsmall hnum
  let t := (m.choose s:ℝ)*(p:ℝ)^(s.choose j)
  have ht : 0 < t := hr.trans_le hnum
  let ρ : unitInterval := ⟨r/t, div_nonneg hr.le ht.le, (div_le_one ht).mpr hnum⟩
  have hrate : (m.choose s:ℝ)*(p:ℝ)^(s.choose j)*ρ = r := by
    change t*(r/t) = r
    field_simp
  obtain ⟨J⟩ : Nonempty (Fin B × Fin m ↪ Fin n) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hn)
  have bm : Nonempty (Fin B × Fin m) := ⟨⟨⟨0,hB⟩,⟨0,hs.trans_le hsm⟩⟩⟩
  let owner (v : Fin n) := (Function.invFun J v).1
  let seed := blockSeedLaw B m s ρ
  let P := jointLaw j n p seed
  let Z := fun b ω => blockCounts hj J s ω b
  let f := fun R => @blockScore j _ _ (blockCandidates J s R) owner r
  let μ := countLaw j m s p ρ
  have : IsProbabilityMeasure P := by dsimp [P,jointLaw,seed]; infer_instance
  have hfam (R b T) (hT : T ∈ blockCandidates J s R b) (i) (hi : i ∈ T) : owner i = b := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hi
    exact congrArg Prod.fst (Function.leftInverse_invFun J.injective (b,v))
  have mean : (∫ z : ℕ, (z:ℝ) ∂μ) = r := by
    rw [countLaw_integral]
    simpa [localCount, hrate] using retained_first_moment (s:=s) j p ρ (Finset.univ : Finset (Fin m))
  have fac (k : ℕ) (hk : k+1 ≤ 10) :
      (∫ z : ℕ, (z.descFactorial (k+1):ℝ) ∂μ) ≤ r*(2*r)^k := by
    rw [countLaw_integral]
    simpa [localCount,hrate] using uniform_factorial_moments (L:=10) j hj p ρ (Finset.univ : Finset (Fin m))
      hs (by simpa using hsm) q hq hbud (by simpa using hsmall) k hk
  have transInt (b : Fin B) (v : ℕ → ℝ) : (∫ ω, v (Z b ω) ∂P) = ∫ z, v z ∂μ := by
    change _ = ∫ z, v z ∂countLaw j m s p ρ
    rw [← (blockCount_law hj J p ρ s b).map_eq, integral_map Measurable.of_discrete.aemeasurable
      AEStronglyMeasurable.of_discrete]
  have hnorm := gate P Z (blockCounts_independent hj J p ρ s) r hr.le (by linarith)
    (fun b => (transInt b (fun z => (z:ℝ))).trans mean)
    (fun b => (transInt b (fun z => (z.descFactorial 2:ℝ))).le.trans (by
      exact (fac 1 (by decide)).trans_eq (by ring)))
    (fun b => (transInt b (fun z => (z.descFactorial 10:ℝ))).le.trans (fac 9 (by decide)))
  have hcost : (∫ ω, energy (f ω.2 ω.1) ∂P) ≤ K*s := by
    let cost := fun ω => ∑ b : Fin B, (Z b ω : ℝ)^2 *
      (blockWeight (1+b.val*r) (∑ j ∈ Finset.univ.filter (· < b), (Z j ω:ℝ)))^2
    have per (ω) : energy (f ω.2 ω.1) ≤ (s:ℝ)*cost ω := by
      have hz (b : Fin B) := count_eq_blockCounts hj J s ω b
      simpa [f,cost,Z,prefixPoly,eval_countPoly,hz] using
        blockScore_energy_le (blockCandidates J s ω.2) owner r ω.1 (blockCandidates_card J s ω.2)
    calc
      _ ≤ ∫ ω, (s:ℝ)*cost ω ∂P := integral_mono Integrable.of_finite Integrable.of_finite per
      _ ≤ _ := by rw [integral_const_mul, mul_comm K]; exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  have succ (ω) (b : Fin B) (h : blockCounts hj J s ω ∈ firstUnique b) : exactSuccess ω.1 (f ω.2 ω.1) s := by
    have h1 := (count_eq_blockCounts hj J s ω b).trans h.1
    obtain ⟨S,hS⟩ := Finset.card_eq_one.mp h1
    have hcount : S ∈ counted ω.1 (blockCandidates J s ω.2 b) := by simp [hS]
    have hc := blockCandidates_card J s ω.2 b S (Finset.mem_filter.mp hcount).1
    obtain ⟨hin,hout⟩ := blockScore_selects _ owner r ω.1 b S (hfam ω.2) (fun i hi =>
      Finset.card_eq_zero.mp ((count_eq_blockCounts hj J s ω i).trans (h.2 i hi))) hS
    exact ⟨S,hc,(Finset.mem_filter.mp hcount).2,hin,hout⟩
  have sqfac (z : ℕ) : (z:ℝ)*((z:ℝ)-1) = (z.descFactorial 2:ℝ) := by
    cases z with
    | zero => norm_num [Nat.descFactorial]
    | succ z => simp [Nat.descFactorial]; ring
  have herror := first_block_failure_of_moments (B:=B) μ hr hr' hBr
    (countLaw_integrable _ _ _ _ _ _) (countLaw_integrable _ _ _ _ _ _) mean (by
      simp_rw [sqfac]; exact (fac 1 (by decide)).trans_eq (by ring))
  have fail : P.real {ω | ¬exactSuccess ω.1 (f ω.2 ω.1) s} ≤ 4*r := by
    let bad : Set (Fin B → ℕ) := (⋃ b : Fin B, firstUnique b)ᶜ
    have sub : {ω | ¬exactSuccess ω.1 (f ω.2 ω.1) s} ⊆ blockCounts hj J s ⁻¹' bad := by
      intro ω hω hb
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hb
      exact hω (succ ω b hb)
    apply (measureReal_mono (μ:=P) sub).trans
    change (P (blockCounts hj J s ⁻¹' bad)).toReal ≤ _
    rw [← Measure.map_apply (blockCounts_law hj J p ρ s).measurable (.of_discrete : MeasurableSet bad),
      (blockCounts_law hj J p ρ s).map_eq]
    exact herror
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨R,hfail,henergy⟩ := fix_retained p seed f (4*r) (K*s) (by positivity)
    (mul_pos hK hsR) fail hcost
  have hrepr (g) : f R g = (fun v => eval (edgeValue g) (scorePoly j (blockCandidates J s R) owner r v)) := funext fun _ => rfl
  simp_rw [hrepr] at henergy hfail
  exact ⟨scorePoly j (blockCandidates J s R) owner r,scorePoly_degree j _ _ _ (blockCandidates_card J s R),
    by simpa only [mul_assoc] using henergy,
    by simpa only [show 2*(4*r)=8*r by ring] using hfail⟩

end CliqueSearch.Hypergraph.Uniform
