import CliqueSearch.HypergraphBalanced

/-! A polynomial score vector on every vertex in every part, including the
last-part vertices left over after equal groups are formed. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory MvPolynomial Classical
open scoped BigOperators

/-- With r earlier parts and a last part of n vertices, one can prescribe all
earlier quotas and choose the final k vertices. The norm includes all r+1
parts. There are no divisibility restrictions on the size of a group. -/
theorem balanced_independent_sets :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n r k : ℕ) (p : unitInterval) (a : Fin r → ℕ)
      (_ha : ∀ i, a i ≤ n),
      let U := (Fin r × Fin n) ⊕ Fin n
      let h := ∏ i,a i
      let μ := partiteLaw (Fin n) (Fin r → Fin n) p
      ∃ A : Fin r → Finset (Fin n), (∀ i,(A i).card = a i) ∧
      ∃ f : U → MvPolynomial (Fin n × (Fin r → Fin n)) ℝ,
        (∀ v,(f v).totalDegree ≤ 6*h) ∧
        (∫ g,∑ v,(eval (bitValue g) (f v))^2 ∂μ) ≤ C₀*(k+∑ i,(a i:ℝ)) ∧
        1-k*Real.exp (-((n/k:ℕ):ℝ)*(1-(p:ℝ))^h) ≤
          μ.real {g | ∃ S : Finset (Fin n), S.card = k ∧
            (∀ v ∈ S, ∀ e : Fin r → Fin n, (∀ i,e i ∈ A i) → g v e = false) ∧
            (∀ i v,eval (bitValue g) (f (.inl (i,v))) = if v ∈ A i then 1 else 0) ∧
            (∀ v ∈ S,eval (bitValue g) (f (.inr v)) = 1) ∧
            ∀ v ∉ S,eval (bitValue g) (f (.inr v)) ≤ 0} := by
  classical
  obtain ⟨K,hK,build⟩ := balanced_partite_construction
  refine ⟨K+1,by positivity,?_⟩
  intro n r k p a ha U h μ
  obtain ⟨J⟩ : Nonempty (Fin k × Fin (n/k) ↪ Fin n) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa [mul_comm] using Nat.div_mul_le_self n k)
  choose A _ hA using fun i => Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show a i ≤ Finset.univ.card by simpa using ha i)
  obtain ⟨last,hdegree,hcost,hprob⟩ := build p A J
  let left := fun iv : Fin r × Fin n => if iv.2 ∈ A iv.1 then (1 : MvPolynomial (Fin n × (Fin r → Fin n)) ℝ) else 0
  let f : U → MvPolynomial (Fin n × (Fin r → Fin n)) ℝ := Sum.elim left last
  have HH : (∏ i,(A i).card) = h := Finset.prod_congr rfl (fun i _ => hA i)
  have bits (g : Fin n → (Fin r → Fin n) → Bool) (i : Fin r) (v : Fin n) :
      eval (bitValue g) (f (.inl (i,v))) = if v ∈ A i then 1 else 0 := by
    by_cases hv : v ∈ A i <;> simp [f,left,hv]
  refine ⟨A,hA,f,?_,?_,?_⟩
  · rintro (iv|v)
    · by_cases hv : iv.2 ∈ A iv.1 <;> simp [f,left,hv]
    · simpa [f,HH] using hdegree v
  · let N := ∑ i,(a i:ℝ)
    have eq (g : Fin n → (Fin r → Fin n) → Bool) :
        (∑ v,(eval (bitValue g) (f v))^2) = N+∑ v,(eval (bitValue g) (last v))^2 := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [bits,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),Finset.sum_boole,Finset.filter_mem_eq_inter,
        Finset.univ_inter, hA]
      rfl
    simp_rw [eq]
    rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,probReal_univ,one_smul]
    have hn : 0 ≤ N := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    nlinarith [mul_nonneg hK.le hn,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · rw [HH] at hprob
    apply hprob.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro g ⟨S,hS,hs₁,hs₂⟩
    exact ⟨S,hS,fun v hv => (hs₁ v hv).1,bits g,fun v hv => (hs₁ v hv).2,hs₂⟩
end CliqueSearch.Hypergraph
