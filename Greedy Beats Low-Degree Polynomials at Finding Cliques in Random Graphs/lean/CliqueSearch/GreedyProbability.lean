import CliqueSearch.Greedy
import CliqueSearch.BlockLaw

/-! A scan that stops below its target gives a maximal clique. The rows from a
fixed set to vertices outside it are independent, so small maximal cliques
are unlikely. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open Classical
open scoped BigOperators

private theorem greedyScan_maximal {n s : ℕ} (G : Graph n) (A : Finset (Fin n)) (vs : List (Fin n))
    (h : (greedyScan G s A vs).card < s) {v : Fin n} (hv : v ∈ vs)
    (miss : v ∉ greedyScan G s A vs) : ¬ G.IsClique (↑(insert v (greedyScan G s A vs)) : Set (Fin n)) := by
  induction vs generalizing A with
  | nil => simp at hv
  | cons a vs ih =>
    simp only [greedyScan] at h miss ⊢
    split at h
    · rename_i ha
      simp only [if_pos ha] at miss ⊢
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (miss ((subset_greedyScan _ _ _ _) (Finset.mem_insert_self _ _))).elim
      · exact ih _ h hv miss
    · rename_i ha
      simp only [if_neg ha] at miss ⊢
      rcases List.mem_cons.mp hv with rfl | hv
      · intro hc
        exact ha ⟨(Finset.card_le_card (subset_greedyScan G s A vs)).trans_lt h,
          Set.Pairwise.mono (Finset.insert_subset_insert _ (subset_greedyScan _ _ _ _)) hc⟩
      · exact ih _ h hv miss

def noExtendingVertex {n : ℕ} (S : Finset (Fin n)) : Set (Graph n) :=
  {G | ∀ i ∉ S, ∃ j ∈ S, ¬ G.Adj i j}

theorem greedyClique_noExtendingVertex {n s : ℕ} (G : Graph n) (h : (greedyClique G s).card < s) :
    G ∈ noExtendingVertex (greedyClique G s) := by
  intro i hi
  by_contra! all
  apply greedyScan_maximal G ∅ (List.ofFn id) h (by simp) hi
  rw [Finset.coe_insert,SimpleGraph.isClique_insert]
  exact ⟨greedyClique_isClique _ _, fun j hj _ => all j hj⟩

def extensionEdge {n : ℕ} (S : Finset (Fin n)) : {i : Fin n // i ∉ S} × S ↪ Edge n where
  toFun z := ⟨Sym2.mk z.1.1 z.2.1, fun h => z.1.2 ((Sym2.mk_isDiag_iff.mp h) ▸ z.2.2)⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    have eq := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with ⟨h1,h2⟩ | ⟨h1,_⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact (i.2 (h1 ▸ v.2)).elim

theorem prob_noExtendingVertex {n : ℕ} (p : unitInterval) (S : Finset (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real (noExtendingVertex S) =
      (1-(p:ℝ)^S.card)^(n-S.card) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let bit := bernoulliMeasure true false p
  let row := Measure.pi (fun _ : S => bit)
  let idx := {i : Fin n // i ∉ S}
  let Q := Measure.pi (fun _ : idx => row)
  let rows := fun (G : Graph n) (i : idx) (j : S) => graphBits G (extensionEdge S (i,j))
  have hp : MeasurePreserving rows μ Q :=
    (restrict_bits (extensionEdge S) bit).comp ⟨.of_discrete,map_graphBits p⟩
  let bad := ({fun _ : S => true} : Set (S → Bool))ᶜ
  have pre : rows ⁻¹' (Set.univ.pi (fun _ : idx => bad)) = noExtendingVertex S := by
    ext G
    change (∀ i ∈ (Set.univ : Set idx), rows G i ∈ bad) ↔ _
    constructor
    · intro hs i hi
      have h := hs ⟨i,hi⟩ (Set.mem_univ _)
      by_contra! all
      apply h
      apply funext
      intro j
      exact (graphBits_true G (extensionEdge S (⟨i,hi⟩,j))).mpr (all j j.2)
    · intro hs i _ eq
      obtain ⟨j,hj,hmiss⟩ := hs i i.2
      exact hmiss ((graphBits_true G (extensionEdge S (i,⟨j,hj⟩))).mp
        (congrFun (show rows G i = fun _ => true from eq) ⟨j,hj⟩))
  have hrow : row.real bad = 1-(p:ℝ)^S.card := by
    dsimp only [bad]
    rw [probReal_compl_eq_one_sub (MeasurableSet.singleton _),measureReal_def,Measure.pi_singleton]
    simp [bit,bernoulliMeasure_apply _ (MeasurableSet.singleton _)]
  have hi : Fintype.card idx = n-S.card := by
    simp [idx,Fintype.card_subtype_compl]
  change μ.real _ = _
  rw [← pre,measureReal_def,← Measure.map_apply hp.measurable (Set.toFinite _).measurableSet,
    hp.map_eq,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow,hi]
  rw [← measureReal_def,hrow]

theorem greedy_failure_bound {n s : ℕ} (p : unitInterval) (hn : 1 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | (greedyClique G s).card < s} ≤
      (s:ℝ)*(n:ℝ)^s*Real.exp (-((n-s:ℕ):ℝ)*(p:ℝ)^s) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let Q := Real.exp (-((n-s:ℕ):ℝ)*(p:ℝ)^s)
  let sets := fun k => (Finset.univ : Finset (Fin n)).powersetCard k
  let events := fun k => ⋃ S ∈ sets k, noExtendingVertex S
  have sub : {G | (greedyClique G s).card < s} ⊆ ⋃ k ∈ Finset.range s, events k := by
    intro G h
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr h,Set.mem_iUnion₂.mpr
      ⟨greedyClique G s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
        greedyClique_noExtendingVertex G h⟩⟩
  have prob (k) (hk : k < s) (S : Finset (Fin n)) (hS : S ∈ sets k) :
      μ.real (noExtendingVertex S) ≤ Q := by
    have h := (Finset.mem_powersetCard.mp hS).2
    rw [prob_noExtendingVertex,h]
    have pp : (p:ℝ)^k ≤ 1 := pow_le_one₀ p.2.1 p.2.2
    have ep : 1-(p:ℝ)^k ≤ Real.exp (-(p:ℝ)^k) := by linarith [Real.add_one_le_exp (-(p:ℝ)^k)]
    calc
      _ ≤ (Real.exp (-(p:ℝ)^k))^(n-k) := pow_le_pow_left₀ (sub_nonneg.mpr pp) ep _
      _ = Real.exp (-((n-k:ℕ):ℝ)*(p:ℝ)^k) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul (show ((n-s:ℕ):ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast Nat.sub_le_sub_left hk.le n)
          (pow_le_pow_of_le_one p.2.1 p.2.2 hk.le) (pow_nonneg p.2.1 s) (Nat.cast_nonneg _)
        linarith)
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  have first := (measureReal_mono (μ:=μ) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  apply first.trans
  calc
    _ ≤ ∑ _ ∈ Finset.range s, (n:ℝ)^s*Q := by
      apply Finset.sum_le_sum
      intro k hk
      have hks := Finset.mem_range.mp hk
      apply (measureReal_biUnion_finset_le (sets k) noExtendingVertex).trans
      calc
        _ ≤ ∑ _ ∈ sets k, Q := Finset.sum_le_sum (prob k hks)
        _ = ((n.choose k : ℕ):ℝ)*Q := by simp [sets]
        _ ≤ _ := by
          have hh := (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn hks.le)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh : ((n.choose k:ℕ):ℝ) ≤ (n:ℝ)^s) hQ
    _ = _ := by simp [Q,mul_assoc]

end CliqueSearch
