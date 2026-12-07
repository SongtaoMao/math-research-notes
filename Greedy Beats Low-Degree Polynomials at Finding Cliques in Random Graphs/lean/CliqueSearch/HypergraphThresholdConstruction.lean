import CliqueSearch.HypergraphPartiteUpper
import CliqueSearch.HypergraphPartiteSeed
import CliqueSearch.BlockLaw

/-! Express the construction and the lower bound on the same vertex and edge
spaces. Coordinate zero denotes the distinguished (last) part of the paper. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory MvPolynomial BiasedCube

private def consEdge (r n : ℕ) : Fin n × (Fin r → Fin n) ↪ (Fin (r+1) → Fin n) where
  toFun z := Fin.cons z.1 z.2
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    exact Prod.ext (congrFun h 0) (funext fun x => congrFun h x.succ)

theorem balanced_canonical_construction :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r k : ℕ) (p : unitInterval) (a : Fin r → ℕ) (_ha : ∀ i,a i ≤ n),
      let h := ∏ i, a i
      let μ := edgeLaw (Fin (r+1) → Fin n) p
      ∃ P : Fin (r+1) × Fin n → MvPolynomial (Fin (r+1) → Fin n) ℝ,
        (∀ v,(P v).totalDegree ≤ 6*h) ∧
        (∫ g, ∑ v, (eval (fun e => bit (g e)) (P v))^2 ∂μ) ≤ C*(k+∑ i,(a i:ℝ)) ∧
        1-k*Real.exp (-((n/k:ℕ):ℝ)*(1-(p:ℝ))^h) ≤
          μ.real (partiteSuccess (Fin.cons k a)
            (fun v g => eval (fun e => bit (g e)) (P v))) := by
  classical
  obtain ⟨C,hC,build⟩ := balanced_independent_sets
  refine ⟨C,hC,?_⟩
  intro n r k p a ha h μ
  obtain ⟨A,hA,f,hdeg,hen,hpro⟩ := build n r k p a ha
  let E := consEdge r n
  let row := fun (g : (Fin (r+1) → Fin n) → Bool) v e => g (E (v,e))
  let ν := partiteLaw (Fin n) (Fin r → Fin n) p
  have hlaw : MeasurePreserving row μ ν := restrict_bits E _
  let idx : Fin (r+1) × Fin n → (Fin r × Fin n) ⊕ Fin n := fun x => Fin.cases (.inr x.2) (fun i => .inl (i,x.2)) x.1
  let P := fun v => rename E (f (idx v))
  have evalP (v g) : eval (fun e => bit (g e)) (P v) = eval (bitValue (row g)) (f (idx v)) := by
    rw [show P v = rename E (f (idx v)) by rfl, eval_rename]
    rfl
  refine ⟨P, fun v => (totalDegree_rename_le _ _).trans (hdeg _),?_,?_⟩
  · let F := fun g => ∑ v, (eval (bitValue g) (f v))^2
    have eq (g) : (∑ v, (eval (fun e => bit (g e)) (P v))^2) = F (row g) := by
      simp only [evalP,F,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_sum_type,idx,
        Fin.cases_zero,Fin.cases_succ]
      abel
    simp_rw [eq]
    change ∫ g, F (row g) ∂μ ≤ _
    rw [← integral_map hlaw.measurable.aemeasurable (measurable_of_finite F).aestronglyMeasurable,hlaw.map_eq]
    exact hen
  · let A0 := {g : Fin n → (Fin r → Fin n) → Bool | ∃ S : Finset (Fin n), S.card = k ∧
        (∀ v ∈ S, ∀ e : Fin r → Fin n, (∀ i,e i ∈ A i) → g v e = false) ∧
        (∀ i v,eval (bitValue g) (f (.inl (i,v))) = if v ∈ A i then 1 else 0) ∧
        (∀ v ∈ S,eval (bitValue g) (f (.inr v)) = 1) ∧
        ∀ v ∉ S,eval (bitValue g) (f (.inr v)) ≤ 0}
    have hp : 1-k*Real.exp (-((n/k:ℕ):ℝ)*(1-(p:ℝ))^h) ≤ μ.real (row ⁻¹' A0) := by
      rw [measureReal_def,← Measure.map_apply hlaw.measurable (Set.toFinite _).measurableSet,hlaw.map_eq]
      exact hpro
    apply hp.trans (measureReal_mono (μ:=μ) ?_ (measure_ne_top _ _))
    intro g hg
    obtain ⟨S,hS,absent,early,last,_⟩ := hg
    refine ⟨Fin.cons S A, Fin.cases hS hA,?_,?_⟩
    · intro e he
      have hall := Fintype.mem_piFinset.mp he
      have hr := absent (e 0) (hall 0) (fun i => e i.succ) (fun i => hall i.succ)
      exact (show row g (e 0) (fun i => e i.succ) = g e by
        change g (Fin.cons (e 0) (fun i => e i.succ)) = g e
        congr 1; ext i; exact Fin.cases rfl (fun _ => rfl) i) ▸ hr
    · refine Fin.cases ?_ (fun i => ?_)
      · intro v hv; dsimp only; rw [evalP]; exact (last v hv).ge
      · intro v hv; dsimp only; rw [evalP]; change 1 ≤ eval (bitValue (row g)) (f (.inl (i,v)))
        rw [early,if_pos (show v ∈ A i from hv)]

end CliqueSearch.Hypergraph
