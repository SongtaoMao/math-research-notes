import PlantedColoring.GraphLaw

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Exact low-degree witnesses obtained from two independent vertex classes. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.LowDegrees
open PlantedColoring Fourier GraphLaw
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Choose independent fair vertex signs and switch the empty graph. -/
def randomCut (V : Type*) [Fintype V] [LinearOrder V] : Law (Edge V) :=
  average (conditional (fun _ : Edge V => -1) (fun _ => by norm_num))

theorem randomCut_colorable {k : ℕ} (hk : 2 ≤ k) (x : Cube (Edge V))
    (hx : (randomCut V).mass x ≠ 0) : (graph x).Colorable k := by
  have hex : ∃ σ : V → Bool,
      (conditional (fun _ : Edge V => -1) (fun _ => by norm_num) σ).mass x ≠ 0 := by
    by_contra! h
    apply hx
    simp [randomCut, average, mixture, h]
  obtain ⟨σ,hs⟩ := hex
  have hc := conditional_support (fun _ : V => (0:Fin 1))
    (fun _ => (-1:ℝ)) (fun _ => by norm_num) (fun _ _ => rfl) σ x hs
  exact SimpleGraph.Colorable.mono hk (by simpa using hc)

/-- For any edge set the moment is zero unless all its degrees are even. -/
theorem randomCut_moment (S : Finset (Edge V)) : moment (randomCut V) S =
    if ∀ v, Even (Switching.degree (endpoints S) v) then (-1:ℝ)^S.card else 0 := by
  rw [randomCut, averaged_switching]
  simp

omit [Fintype V] in
/-- The degree used in the switching formula counts incident edges in the
simple graph because its ordered endpoints are always distinct. -/
theorem degree_count (S : Finset (Edge V)) (v : V) :
    Switching.degree (endpoints S) v = (S.filter fun e => v = e.val.1 ∨ v = e.val.2).card := by
  classical
  have hlist (l : List (Edge V)) : Switching.degree (l.map Subtype.val) v =
      (l.map fun e => if v = e.val.1 ∨ v = e.val.2 then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      have hne := e.property.ne
      simp only [List.map_cons, Switching.degree, List.sum_cons, ih]
      split_ifs <;> grind
  rw [endpoints, hlist, Finset.sum_map_toList]
  simp

def incident (v : V) (e : Edge V) : Prop := v = e.val.1 ∨ v = e.val.2

omit [Fintype V] in
private lemma different_left_ends {e f : Edge V} (hne : e ≠ f) :
    ∃ v, incident v e ∧ ¬incident v f := by
  by_contra! h
  have ha := h e.val.1 (Or.inl rfl)
  have hb := h e.val.2 (Or.inr rfl)
  have he := e.property
  have hf := f.property
  unfold incident at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact he.ne (ha.trans hb.symm)
  · exact hne (Subtype.ext (Prod.ext ha hb))
  · exact (lt_asymm (ha ▸ hb ▸ he) hf)
  · exact he.ne (ha.trans hb.symm)

omit [Fintype V] in
/-- Every nonempty simple graph on at most two edges has a degree-one vertex. -/
theorem leaf_of_card_le_two (S : Finset (Edge V)) (hS : S.Nonempty) (h2 : S.card ≤ 2) :
    ∃ v, Switching.degree (endpoints S) v = 1 := by
  classical
  have hp := Finset.card_pos.mpr hS
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h | h
  · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨e.val.1, by simp [degree_count, Finset.filter_singleton]⟩
  · obtain ⟨e,f,hne,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨v,he,hf⟩ := different_left_ends hne
    refine ⟨v, ?_⟩
    unfold incident at he hf
    simp [degree_count, Finset.filter_insert, Finset.filter_singleton, he,hf]

theorem moment_zero_of_leaf (S : Finset (Edge V))
    (h : ∃ v, Switching.degree (endpoints S) v = 1) : moment (randomCut V) S = 0 := by
  obtain ⟨v,hv⟩ := h
  rw [randomCut_moment, if_neg]
  exact fun he => (by simpa [hv] using he v : False)

/-- At every vertex count the projection is identically one as a function. -/
theorem projected_randomCut {D : ℕ} (hD : D ≤ 2) (x : Cube (Edge V)) :
    projected (randomCut V) D x = 1 := by
  classical
  have hmem : (∅ : Finset (Edge V)) ∈ degreeFamily D := by simp [degreeFamily]
  change (∑ S ∈ degreeFamily D, moment (randomCut V) S * character S x) = 1
  rw [Finset.sum_eq_single_of_mem ∅ hmem]
  · simp
  · intro S hS hne
    have hcard : S.card ≤ D := (Finset.mem_filter.mp hS).2
    rw [moment_zero_of_leaf S (leaf_of_card_le_two S (Finset.nonempty_iff_ne_empty.mpr hne)
      (hcard.trans hD)), zero_mul]

/-- An unconditional colorable witness for every n and every k≥2. -/
theorem exact_witness (n k D : ℕ) (hk : 2 ≤ k) (hD : D ≤ 2) :
    ∃ P : Law (Edge (Fin n)),
      (∀ x, P.mass x ≠ 0 → (graph x).Colorable k) ∧ (∀ x, projected P D x = 1) :=
  ⟨randomCut _, randomCut_colorable hk, projected_randomCut hD⟩


/-- The simple graph on the vertices whose chosen undirected edges are S. -/
def patternGraph (S : Finset (Edge V)) : SimpleGraph V where
  Adj v w := ∃ e ∈ S, e.val = (v,w) ∨ e.val = (w,v)
  symm := ⟨fun v w ⟨e,he,h⟩ => ⟨e,he,h.symm⟩⟩
  loopless := ⟨fun v ⟨e,_,h⟩ => by
    obtain he | he := h <;> have ht := e.property <;> rw [he] at ht <;>
      exact (lt_irrefl _ ht)⟩

omit [LinearOrder V] in
private lemma forest_has_unique_neighbor {G : SimpleGraph V} (ha : G.IsAcyclic)
    {a b : V} (hab : G.Adj a b) : ∃ v, ∃! w, G.Adj v w := by
  classical
  let C := G.connectedComponentMk a
  have haC : a ∈ C.supp := rfl
  have hbC : b ∈ C.supp := C.mem_supp_of_adj_mem_supp haC hab
  let a' : C := ⟨a,haC⟩
  let b' : C := ⟨b,hbC⟩
  let : Nontrivial C := ⟨a',b',fun h => hab.ne (congrArg Subtype.val h)⟩
  have tree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, ha.induce C.supp⟩
  obtain ⟨v,hv⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨w,hw,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v.val, w.val, hw, ?_⟩
  intro u hadj
  let u' : C := ⟨u,C.mem_supp_of_adj_mem_supp v.property hadj⟩
  exact congrArg Subtype.val (hu u' hadj)

omit [Fintype V] in
private lemma sorted_edge_unique {e f : Edge V} {u v : V}
    (h : e.val = (u,v) ∨ e.val = (v,u))
    (h' : f.val = (u,v) ∨ f.val = (v,u)) : e = f := by
  have he := e.property
  have hf := f.property
  apply Subtype.ext
  rcases h with h|h <;> rcases h' with h'|h' <;> rw [h] at he <;> rw [h'] at hf <;> grind

/-- Every nonempty finite forest has zero signed moment, with acyclicity in
the usual mathlib simple-graph sense. -/
theorem forest_moment_zero (S : Finset (Edge V)) (hS : S.Nonempty)
    (ha : (patternGraph S).IsAcyclic) : moment (randomCut V) S = 0 := by
  classical
  obtain ⟨e,he⟩ := hS
  have hadj : (patternGraph S).Adj e.val.1 e.val.2 := ⟨e,he,Or.inl rfl⟩
  obtain ⟨v,w,hw,hu⟩ := forest_has_unique_neighbor ha hadj
  obtain ⟨f,hf,hef⟩ := hw
  apply moment_zero_of_leaf
  refine ⟨v,?_⟩
  rw [degree_count, Finset.card_eq_one]
  refine ⟨f,?_⟩
  ext g
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hg,hg1|hg2⟩
    · have hn : (patternGraph S).Adj v g.val.2 := ⟨g,hg,Or.inl (Prod.ext hg1.symm rfl)⟩
      exact sorted_edge_unique (Or.inl (Prod.ext hg1.symm (hu _ hn))) hef
    · have hn : (patternGraph S).Adj v g.val.1 := ⟨g,hg,Or.inr (Prod.ext rfl hg2.symm)⟩
      exact sorted_edge_unique (Or.inr (Prod.ext (hu _ hn) hg2.symm)) hef
  · rintro rfl
    refine ⟨hf,?_⟩
    rcases hef with h|h
    · exact Or.inl (congrArg Prod.fst h).symm
    · exact Or.inr (congrArg Prod.snd h).symm


private def av {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card A : ℝ)

private theorem av_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ x, f x = g (e x)) : av f = av g := by
  unfold av
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ h]

private theorem av_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    av (fun x : A × B => f x.1 x.2) = av (fun a => av (f a)) := by
  unfold av
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
  ring

private theorem av_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    av (fun _ : A => c) = c := by
  simp [av, Fintype.card_ne_zero]

private theorem av_split {W Q : Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    (w : W) (f : Q → ({v : W // v ≠ w} → Q) → ℝ) :
    av (fun t : W → Q => f (t w) (fun j => t j.val)) = av (fun q => av (f q)) :=
  (av_equiv (Equiv.funSplitAt w Q) _ (fun x => f x.1 x.2) (fun _ => rfl)).trans (av_prod f)

private theorem av_three {Q : Type*} [Fintype Q] [Nonempty Q] (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Q → Q → Q → ℝ) :
    av (fun t : V → Q => f (t a) (t b) (t c)) = av (fun i => av (fun j => av (f i j))) := by
  let b' : {v : V // v ≠ a} := ⟨b,hab.symm⟩
  let c' : {v : V // v ≠ a} := ⟨c,hac.symm⟩
  have hcb : c' ≠ b' := fun h => hbc (congrArg Subtype.val h).symm
  let c'' : {v // v ≠ b'} := ⟨c',hcb⟩
  calc
    _ = av (fun i => av (fun t => f i (t b') (t c'))) := av_split a _
    _ = av (fun i => av (fun j => av (fun t : {v // v ≠ b'} → Q => f i j (t c'')))) := by
      congr 1; funext i; exact av_split (Q := Q) b' (fun j t => f i j (t c''))
    _ = _ := by
      congr 1; funext i; congr 1; funext j
      calc
        _ = av (fun k => av (fun _ : {v // v ≠ c''} → Q => f i j k)) := av_split (Q := Q) c'' (fun k _ => f i j k)
        _ = _ := by simp_rw [av_const]

/-- Integer encoding for exact arithmetic on the 6^3 possible color triples. -/
private def psign (i j : Fin 6) : ℤ := if i=j then -1 else 1

private theorem psign_symm (i j : Fin 6) : psign i j = psign j i := by simp [psign, eq_comm]

private theorem triangle_average (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    av (fun t : V → Fin 6 => ((psign (t a) (t b) * psign (t a) (t c) *
      psign (t b) (t c) : ℤ):ℝ)) = 1/9 := by
  rw [av_three a b c hab hac hbc (fun i j k : Fin 6 =>
    ((psign i j * psign i k * psign j k : ℤ):ℝ))]
  have h : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, psign i j * psign i k * psign j k) = 24 := by
    decide +kernel
  have h' : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      ((psign i j * psign i k * psign j k : ℤ):ℝ)) = 24 := by exact_mod_cast h
  unfold av
  simp only [Fintype.card_fin, div_eq_mul_inv, ← Finset.sum_mul]
  rw [h']
  norm_num


private def joins (e : Edge V) (v w : V) : Prop := e.val = (v,w) ∨ e.val = (w,v)

private theorem triangle_of_cycle (S : Finset (Edge V)) (h3 : S.card ≤ 3)
    (hcy : ¬ (patternGraph S).IsAcyclic) :
    ∃ (a b c : V) (e f g : Edge V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ S = {e,f,g} ∧ joins e a b ∧ joins f a c ∧ joins g b c := by
  classical
  let G := patternGraph S
  let φ := fun e : Edge V => s(e.val.1,e.val.2)
  have hsub : G.edgeFinset ⊆ S.image φ := by
    intro ab
    induction ab using Sym2.inductionOn with | _ a b =>
      intro h
      have h' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp h
      obtain ⟨e,he,hp | hp⟩ := h'
      · exact Finset.mem_image.mpr ⟨e,he,by simp [φ,hp]⟩
      · exact Finset.mem_image.mpr ⟨e,he,by simp [φ,hp,Sym2.eq_swap]⟩
  have hcard : G.edgeFinset.card ≤ 3 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans h3)
  change ¬ ∀ ⦃v : V⦄ (p : G.Walk v v), ¬p.IsCycle at hcy
  push Not at hcy
  obtain ⟨v,p,hp⟩ := hcy
  have hlen : p.length = 3 := le_antisymm (hp.isTrail.length_le_card_edgeFinset.trans hcard) hp.three_le_length
  obtain ⟨T,hT⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨v,p,hp,hlen⟩
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := G.is3Clique_iff.mp hT
  have hab' := hab.ne
  have hac' := hac.ne
  have hbc' := hbc.ne
  obtain ⟨e,he,ep⟩ := hab
  obtain ⟨f,hf,fp⟩ := hac
  obtain ⟨g,hg,gp⟩ := hbc
  have hef : e ≠ f := by rintro rfl; rcases ep with h|h <;> rcases fp with h'|h' <;> grind
  have heg : e ≠ g := by rintro rfl; rcases ep with h|h <;> rcases gp with h'|h' <;> grind
  have hfg : f ≠ g := by rintro rfl; rcases fp with h|h <;> rcases gp with h'|h' <;> grind
  refine ⟨a,b,c,e,f,g,hab',hac',hbc',hef,heg,hfg,?_,ep,fp,gp⟩
  symm
  apply Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,he,hf,hg])
  simpa [hef,heg,hfg] using h3


private def sixMean (t : V → Fin 6) (e : Edge V) : ℝ := psign (t e.val.1) (t e.val.2)

omit [Fintype V] in
private theorem sixMean_bounded (t : V → Fin 6) (e : Edge V) : |sixMean t e| ≤ 1 := by
  unfold sixMean psign
  split_ifs <;> norm_num

/-- Choose six uniform vertex colors, take the complete six-partite graph,
and switch by fresh independent vertex signs. -/
def switchedSix (V : Type*) [Fintype V] [LinearOrder V] : Law (Edge V) :=
  average fun t : V → Fin 6 => average (conditional (sixMean t) (sixMean_bounded t))

private theorem av_support {A X : Type*} [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X]
    (P : A → Law X) (x : Cube X) (hx : (average P).mass x ≠ 0) :
    ∃ a, (P a).mass x ≠ 0 := by
  by_contra! h
  apply hx
  simp [average, mixture, h]

private theorem six_colorable (x : Cube (Edge V)) (hx : (switchedSix V).mass x ≠ 0) :
    (graph x).Colorable 12 := by
  obtain ⟨t,ht⟩ := av_support _ _ hx
  obtain ⟨σ,hs⟩ := av_support _ _ ht
  exact conditional_support t (sixMean t) (sixMean_bounded t)
    (fun e h => by simp [sixMean,psign,h]) σ x hs

private def mixedWeight (b : Bool) : ℝ := if b then 1/10 else 9/10

private theorem mixedWeight_nonnegative (b : Bool) : 0 ≤ mixedWeight b := by
  cases b <;> norm_num [mixedWeight]

private theorem mixedWeight_total : ∑ b : Bool, mixedWeight b = 1 := by
  norm_num [mixedWeight, Fintype.univ_bool]

/-- The empty-graph and six-partite base distributions have triangle moments
-1 and 1/9. The mixture weights 1/10 and 9/10 therefore cancel them. -/
def cubicLaw (V : Type*) [Fintype V] [LinearOrder V] : Law (Edge V) :=
  mixture mixedWeight mixedWeight_nonnegative mixedWeight_total
    (fun b => if b then randomCut V else switchedSix V)

theorem cubicLaw_colorable {k : ℕ} (hk : 12 ≤ k) (x : Cube (Edge V))
    (hx : (cubicLaw V).mass x ≠ 0) : (graph x).Colorable k := by
  by_contra h
  have hcut : (randomCut V).mass x = 0 := by
    by_contra hh
    exact h (randomCut_colorable (by omega) x hh)
  have hsix : (switchedSix V).mass x = 0 := by
    by_contra hh
    exact h (SimpleGraph.Colorable.mono hk (six_colorable x hh))
  exact hx (by simp [cubicLaw, mixture, Fintype.univ_bool, hsix, hcut])

omit [Fintype V] in
private theorem joined_sixMean (e : Edge V) (a b : V) (h : joins e a b) (t : V → Fin 6) :
    sixMean t e = psign (t a) (t b) := by
  rcases h with he|he
  · simp [sixMean,he]
  · simp [sixMean,he,psign_symm (t b) (t a)]

theorem cubic_moment_zero (S : Finset (Edge V)) (hS : S.Nonempty) (h3 : S.card ≤ 3) :
    moment (cubicLaw V) S = 0 := by
  classical
  rw [cubicLaw, mixture_moment]
  simp only [Fintype.univ_bool, Finset.sum_insert,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte,
    mixedWeight, Bool.true_eq]
  rw [randomCut_moment, switchedSix, average_moment]
  simp_rw [averaged_switching]
  by_cases hall : ∀ v, Even (Switching.degree (endpoints S) v)
  · have hcy : ¬(patternGraph S).IsAcyclic := by
      intro hac
      have h := forest_moment_zero S hS hac
      rw [randomCut_moment,if_pos hall] at h
      exact (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) h
    obtain ⟨a,b,c,e,f,g,hab,hac,hbc,hef,heg,hfg,hset,he,hf,hg⟩ := triangle_of_cycle S h3 hcy
    simp_rw [if_pos hall]
    have ht : av (fun t : V → Fin 6 => ∏ i ∈ S, sixMean t i) = 1/9 := by
      calc
        _ = av (fun t : V → Fin 6 => ((psign (t a) (t b) * psign (t a) (t c) *
              psign (t b) (t c) : ℤ):ℝ)) := by
          congr 1; funext t
          simp [hset,hef,heg,hfg,joined_sixMean e a b he t,joined_sixMean f a c hf t,
            joined_sixMean g b c hg t]
          ring
        _ = _ := triangle_average a b c hab hac hbc
    have hcard : S.card = 3 := by simp [hset,hef,heg,hfg]
    unfold av at ht
    rw [ht,hcard]
    norm_num
  · simp [hall]

theorem cubic_witness (n k D : ℕ) (hk : 12 ≤ k) (hD : D ≤ 3) :
    ∃ P : Law (Edge (Fin n)),
      (∀ x, P.mass x ≠ 0 → (graph x).Colorable k) ∧ (∀ x, projected P D x = 1) := by
  classical
  refine ⟨cubicLaw _,cubicLaw_colorable hk,?_⟩
  intro x
  have hmem : (∅ : Finset (Edge (Fin n))) ∈ degreeFamily D := by simp [degreeFamily]
  change (∑ S ∈ degreeFamily D, moment (cubicLaw (Fin n)) S * character S x) = 1
  rw [Finset.sum_eq_single_of_mem ∅ hmem]
  · simp
  · intro S hS hne
    have hcard : S.card ≤ D := (Finset.mem_filter.mp hS).2
    rw [cubic_moment_zero S (Finset.nonempty_iff_ne_empty.mpr hne) (hcard.trans hD), zero_mul]

end PlantedColoring.LowDegrees
