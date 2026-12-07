import PlantedColoring.ActualDiagramRank

/-! Summation of the cumulants of the actual graph law over the labeled
diagrams, grouped by the number of external vertices. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.CumulantBound
open PlantedColoring.GraphLaw (Edge)
open RawExpansion DiagramMoments LeadingPatterns PatternCount MomentMap
variable {n h : ℕ} {J : Type*} [Fintype J]

def roots (S : J → Finset (Edge (Fin n))) := Finset.univ.biUnion S

private def named (S : J → Finset (Edge (Fin n))) (j : J) (e : S j) : roots S :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,e.property⟩⟩

theorem rootEquiv (S : J → Finset (Edge (Fin n)))
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val)) :
    Nonempty ((Σ j, S j) ≃ roots S) := by
  refine ⟨Equiv.ofBijective (fun z => named S z.1 z.2) ⟨?_,?_⟩⟩
  · intro x y h
    exact distinct (congrArg Subtype.val h)
  · intro e
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp e.property
    exact ⟨⟨j,⟨e.val,hj⟩⟩,Subtype.ext rfl⟩

theorem roots_card (S : J → Finset (Edge (Fin n)))
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val)) :
    (roots S).card = ∑ j, (S j).card := by
  simpa using (Fintype.card_congr (Classical.choice (rootEquiv S distinct))).symm

def restrict {copies : Copies (Fin n) (Fin h)} (S : J → Finset (Edge (Fin n)))
    (d : Diagram copies (roots S)) (j : J) : Diagram copies (S j) :=
  fun e => d (named S j e)

private def diagramEquiv {copies : Copies (Fin n) (Fin h)} (S : J → Finset (Edge (Fin n)))
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val)) :
    Diagram copies (roots S) ≃ ((j : J) → Diagram copies (S j)) := by
  apply Equiv.ofBijective (restrict S)
  constructor
  · intro x y hh
    funext e
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp e.property
    exact congrFun (congrFun hh j) ⟨e.val,hj⟩
  · intro d
    have owner (e : roots S) : ∃ j, e.val ∈ S j := by
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp e.property
      exact ⟨j,hj⟩
    let D : Diagram copies (roots S) := fun e => d (owner e).choose ⟨e.val,(owner e).choose_spec⟩
    have same (j k : J) (e : Edge (Fin n)) (hj : e ∈ S j) (hk : e ∈ S k) :
        d j ⟨e,hj⟩ = d k ⟨e,hk⟩ := by
      have hv : (⟨j,⟨e,hj⟩⟩ : Σ j, S j) = ⟨k,⟨e,hk⟩⟩ := distinct rfl
      have he : j = k := congrArg Sigma.fst hv
      subst k
      rfl
    exact ⟨D,funext fun j => funext fun e => same _ _ e.val _ _⟩

theorem roots_vertices (S : J → Finset (Edge (Fin n))) :
    edgeVertices (roots S) = Finset.univ.biUnion (fun j => edgeVertices (S j)) := by
  ext x
  simp [roots,edgeVertices]
  grind

private def choiceV {copies : Copies (Fin n) (Fin h)} {e : Edge (Fin n)} :
    Choice copies e → Finset (Fin n)
  | .inl _ => ∅
  | .inr x => edgeVertices x.2.val

private theorem ins_eq {copies : Copies (Fin n) (Fin h)} {F : Finset (Edge (Fin n))}
    (d : Diagram copies F) : insertionVertices d = Finset.univ.biUnion (fun e : F => choiceV (d e)) := by
  unfold insertionVertices
  apply Finset.biUnion_congr rfl
  intro e _
  cases d e <;> rfl

theorem used_vertices {copies : Copies (Fin n) (Fin h)} (S : J → Finset (Edge (Fin n)))
    (D : Diagram copies (roots S)) :
    insertionVertices D = Finset.univ.biUnion (fun j => insertionVertices (restrict S D j)) := by
  ext x
  simp_rw [ins_eq]
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp e.property
    exact ⟨j,⟨e.val,hj⟩,he⟩
  · rintro ⟨j,e,he⟩
    exact ⟨named S j e,he⟩

theorem global_external {copies : Copies (Fin n) (Fin h)} (S : J → Finset (Edge (Fin n)))
    (D : Diagram copies (roots S)) :
    externalCount D = ((Finset.univ.biUnion fun j => insertionVertices (restrict S D j)) \
      (Finset.univ.biUnion fun j => edgeVertices (S j))).card := by
  rw [externalCount,used_vertices,roots_vertices]

variable (ord : Fin h → ℕ) (pat : (t : Fin h) → Finset (Edge (Fin (ord t))))
variable {U : J → Type*} [∀ j, Fintype (U j)]
variable (S : J → Finset (Edge (Fin n))) (l r : (j : J) → S j → U j)

def term {q : ℕ} (β : Fin h → ℝ)
    (D : Diagram (families ord pat n) (roots S)) : ℝ :=
  cumulant (blockMoment (fun j => baseColor (q := q) ord β (restrict S D j) (l j) (r j))
    (fun j => multiplicity (restrict S D j)))

def exponent (D : Diagram (families ord pat n) (roots S)) : ℕ :=
  ∑ j, (forcedRank (equalGraph (fun e => forced (restrict S D j e)) (l j) (r j)) +
    ∑ e : S j, choiceCost ord (restrict S D j e))

private theorem single_bound {q : ℕ} (hq : 0 < q) (β : Fin h → ℝ)
    (M : ℝ) (hM : 1 ≤ M) (hb : ∀ t, |β t| ≤ M) (ho : ∀ t, 1 ≤ ord t)
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val))
    (D : Diagram (families ord pat n) (roots S)) :
    |term ord pat S l r (q := q) β D| ≤
      ((Fintype.card J ^ Fintype.card J : ℕ):ℝ) * (Fintype.card J).factorial *
        M^(roots S).card / (q:ℝ)^(exponent ord pat S l r D) := by
  let d := restrict S D
  let g := fun j => equalGraph (fun e => forced (d j e)) (l j) (r j)
  let ext := fun j => extraColors (q := q) (fun e => forced (d j e)) (l j) (r j)
  let coeff := fun j => ∏ e : S j, scalar q ord β (d j e)
  let A := fun j => M^(S j).card
  let cost := fun j => ∑ e : S j, choiceCost ord (d j e)
  have H := labeled_cumulant_bound q hq g ext coeff A cost (fun j => multiplicity (d j))
    (fun j => product_scalar_bound q hq ord ho β M hM hb (d j))
  have hprod : (∏ j, A j) = M^(roots S).card := by simp [A,Finset.prod_pow_eq_pow_sum,roots_card S distinct]
  rw [hprod] at H
  exact H


/-- Replacing the labeled local choices by the single actual diagram on all
base edges does not identify or duplicate terms. -/
theorem raw_expansion [NeZero q] (β : Fin h → ℝ)
    (i : (Σ j, U j) ↪ Fin n)
    (hl : ∀ (j : J) (e : S j), i ⟨j,l j e⟩ = e.val.val.1)
    (hr : ∀ (j : J) (e : S j), i ⟨j,r j e⟩ = e.val.val.2)
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val)) :
    joint (fun j (x : (Fin n → Fin q) × Fourier.Cube (Edge (Fin n))) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 ord (families ord pat n) β e) =
      ∑ D, term ord pat S l r (q := q) β D := by
  rw [raw_joint_local_expansion ord (families ord pat n) β S i l r hl hr]
  symm
  exact (diagramEquiv (copies := families ord pat n) S distinct).sum_comp
    (fun d => cumulant (blockMoment (fun j => baseColor (q := q) ord β (d j) (l j) (r j))
      (fun j => multiplicity (d j))))

private theorem absorb_counts (d h L M k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    let A := h+L+5
    let C := A+M+4
    (d*L+1)*(A*d)^(A*d)*(k^k*k.factorial*M^d) ≤ (C*d)^(C*d) := by
  let A := h+L+5
  let C := A+M+4
  let B := C*d
  change (d*L+1)*(A*d)^(A*d)*(k^k*k.factorial*M^d) ≤ B^B
  have hCB : C ≤ B := by dsimp [B]; simpa using Nat.mul_le_mul_left C hd
  have hAB : A*d ≤ B := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hBd : d ≤ B := by dsimp [B,C,A]; nlinarith
  have hB : 0 < B := hd.trans_le hBd
  have hMB : M ≤ B := by dsimp [C,A] at hCB; omega
  have hlinear : d*L+1 ≤ B := by dsimp [B,C,A]; nlinarith
  have hpow : k^k ≤ B^d :=
    (Nat.pow_le_pow_left (hk.trans hBd) _).trans (Nat.pow_le_pow_right hB hk)
  calc
    _ ≤ B^1 * B^(A*d) * (B^d*B^d*B^d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by simpa using hlinear) (Nat.pow_le_pow_left hAB _))
        (Nat.mul_le_mul (Nat.mul_le_mul hpow (k.factorial_le_pow.trans hpow)) (Nat.pow_le_pow_left hMB _))
    _ = B^(1+A*d+d+d+d) := by simp [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right hB (by dsimp [B,C]; nlinarith)

/-- Absolute joint cumulant bound for the actual sampled raw edge means.
All combinatorial counting, color probabilities, scalar factors, and external
vertices have been summed. The only diagram-specific hypothesis is the
incidence rank of a nonzero term. -/
theorem raw_cumulant_bound [Nonempty J] {q : ℕ} [NeZero q] (β : Fin h → ℝ)
    (M L : ℕ) (hM : 1 ≤ M) (hb : ∀ t, |β t| ≤ (M:ℝ))
    (hlo : ∀ t, 1 ≤ ord t) (hhi : ∀ t, ord t ≤ L) (hs : Spans ord pat)
    (hnpos : 0 < n) (hnq : n ≤ q^2) (hne : ∀ j, (S j).Nonempty)
    (i : (Σ j, U j) ↪ Fin n)
    (hl : ∀ (j : J) (e : S j), i ⟨j,l j e⟩ = e.val.val.1)
    (hr : ∀ (j : J) (e : S j), i ⟨j,r j e⟩ = e.val.val.2)
    (distinct : Function.Injective (fun z : Σ j, S j => z.2.val))
    (rank : ∀ D, term ord pat S l r (q := q) β D ≠ 0 →
      (edgeVertices (roots S)).card + 2*externalCount D + Fintype.card J ≤
        exponent ord pat S l r D + 2) :
    let C := (h+L+5)+M+4
    let d := (roots S).card
    let v := (edgeVertices (roots S)).card
    |joint (fun j (x : (Fin n → Fin q) × Fourier.Cube (Edge (Fin n))) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 ord (families ord pat n) β e)| ≤
      ((C*d : ℕ):ℝ)^(C*d) * ((q:ℝ)^2/(q:ℝ)^(v+Fintype.card J)) := by
  classical
  let F := roots S
  let d := F.card
  let v := (edgeVertices F).card
  let k := Fintype.card J
  let A := h+L+5
  let C := A+M+4
  let K : ℝ := (k^k*k.factorial*M^d:ℕ)
  let ratio : ℝ := (q:ℝ)^2/(q:ℝ)^(v+k)
  let target := K*ratio
  let T := term ord pat S l r (q := q) β
  have hQ : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hk : k ≤ d := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset J))
      (f := fun _ => 1) (g := fun j => (S j).card) (fun j _ => Finset.card_pos.mpr (hne j))
    simpa [d,F,k,roots_card S distinct] using hh
  have hd : 0 < d := (Fintype.card_pos (α := J)).trans_le hk
  have hn : (0:ℝ) < n := by exact_mod_cast hnpos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr0 : 0 ≤ ratio := by dsimp [ratio]; positivity
  have ht : 0 ≤ target := mul_nonneg hK hr0
  have hg (w : ℕ) (D : Stratum ord pat F w) : |T D.val| ≤ target/(n:ℝ)^w := by
    by_cases hz : T D.val = 0
    · simpa [hz] using div_nonneg ht (pow_nonneg hn.le w)
    · have h1 := single_bound ord pat S l r hQ β (M:ℝ) (by exact_mod_cast hM) hb hlo distinct D.val
      have hrank := rank D.val hz
      rw [D.property] at hrank
      have h2 := cost_of_external_names q n _ w v k hQ hnq hrank
      apply (le_div_iff₀ (pow_pos hn _)).mpr
      have h1' : |T D.val| ≤ K/(q:ℝ)^(exponent ord pat S l r D.val) := by
        simpa [K,k,d,F,T] using h1
      apply (mul_le_mul_of_nonneg_right h1' (pow_nonneg hn.le _)).trans
      simpa only [target,ratio,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_left h2 hK
  have hstr (w : ℕ) : |∑ D : Stratum ord pat F w, T D.val| ≤ ((A*d:ℕ):ℝ)^(A*d)*target := by
    have hh := pattern_bound ord pat hs F (Finset.card_pos.mp hd) w L hhi
    have hc : (Fintype.card (Stratum ord pat F w):ℝ) ≤ (n:ℝ)^w * ((A*d:ℕ):ℝ)^(A*d) := by
      exact_mod_cast hh
    calc
      _ ≤ ∑ D : Stratum ord pat F w, |T D.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _D : Stratum ord pat F w, target/(n:ℝ)^w := Finset.sum_le_sum fun D _ => hg w D
      _ = (Fintype.card (Stratum ord pat F w):ℝ)*(target/(n:ℝ)^w) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (div_nonneg ht (pow_nonneg hn.le _))).trans_eq
        (by field_simp)
  rw [raw_expansion ord pat S l r β i hl hr distinct,sum_by_external ord pat F L hhi T]
  have hweight : ((d*L+1)*(A*d)^(A*d)*(k^k*k.factorial*M^d):ℕ) ≤ (C*d)^(C*d) :=
    absorb_counts d h L M k hd hk
  calc
    _ ≤ ∑ w ∈ Finset.range (d*L+1), |∑ D : Stratum ord pat F w, T D.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ Finset.range (d*L+1), ((A*d:ℕ):ℝ)^(A*d)*target :=
      Finset.sum_le_sum fun w _ => hstr w
    _ = (((d*L+1)*(A*d)^(A*d)*(k^k*k.factorial*M^d):ℕ):ℝ)*ratio := by
      simp [target,K]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hweight) hr0


private theorem nonzero_transport {X : J → Type*} {P : Type*} [Fintype P]
    (a b : (j : J) → Fintype (X j)) (f : (j : J) → X j → ℝ) (m : J → P → ℕ)
    (h : cumulant (@blockMoment J P _ _ X a f m) ≠ 0) :
    cumulant (@blockMoment J P _ _ X b f m) ≠ 0 := by
  rw [Subsingleton.elim b a]
  exact h

private def embedBases (S : J → Finset (Edge (Fin n)))
    (dis : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k))) :
    (Σ j, edgeVertices (S j)) ↪ Fin n where
  toFun x := x.2.val
  inj' := by
    rintro ⟨j,x⟩ ⟨k,y⟩ h
    change x.val = y.val at h
    have hj : j = k := by
      by_contra hn
      exact Finset.disjoint_left.mp (dis j k hn) x.property (h ▸ y.property)
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext h)

omit [Fintype J] in
private theorem edge_inj (S : J → Finset (Edge (Fin n)))
    (dis : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k))) :
    Function.Injective (fun z : Σ j, S j => z.2.val) := by
  rintro ⟨j,e⟩ ⟨k,f⟩ h
  change e.val = f.val at h
  have h1 := congrArg (fun g : Edge (Fin n) => g.val.1) h
  have hh := (embedBases S dis).injective
    (a₁ := ⟨j,ActualDiagramRank.leftEnd S j e⟩) (a₂ := ⟨k,ActualDiagramRank.leftEnd S k f⟩) h1
  have hj : j = k := congrArg Sigma.fst hh
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext h)

/-- The manuscript's actual cumulant estimate for vertex-disjoint connected
base components and a fixed family of connected even templates. The
incidence-rank estimate and the pattern count are both discharged here. -/
theorem actual_cumulant_bound [Nonempty J] {q : ℕ} [NeZero q] (β : Fin h → ℝ)
    (M L : ℕ) (hM : 1 ≤ M) (hb : ∀ t, |β t| ≤ (M:ℝ))
    (hlo : ∀ t, 1 ≤ ord t) (hhi : ∀ t, ord t ≤ L) (hs : Spans ord pat)
    (hconn : ∀ t, (LowDegrees.patternGraph (pat t)).Connected)
    (heven : ∀ t x, Even (Switching.degree (GraphLaw.endpoints (pat t)) x))
    (hnpos : 0 < n) (hnq : n ≤ q^2) (hne : ∀ j, (S j).Nonempty)
    (dis : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (anchor : J → Fin n) (hbase : ∀ (j : J) (e : S j), (equalGraph (fun _ : S j => true)
      (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable (anchor j) e.val.val.1) :
    let C := (h+L+5)+M+4
    let d := (roots S).card
    let v := (edgeVertices (roots S)).card
    |joint (fun j (x : (Fin n → Fin q) × Fourier.Cube (Edge (Fin n))) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 ord (families ord pat n) β e)| ≤
      ((C*d : ℕ):ℝ)^(C*d) * ((q:ℝ)^2/(q:ℝ)^(v+Fintype.card J)) := by
  let l := ActualDiagramRank.leftEnd S
  let r := ActualDiagramRank.rightEnd S
  apply raw_cumulant_bound ord pat S l r β M L hM hb hlo hhi hs hnpos hnq hne
    (embedBases S dis) (fun _ _ => rfl) (fun _ _ => rfl) (edge_inj S dis)
  intro D hz
  rw [roots_vertices S,global_external S D]
  apply ActualDiagramRank.catalogue_rank ord pat hconn heven (restrict S D) hne dis anchor
    hbase (fun j => baseColor (q := q) ord β (restrict S D j) (l j) (r j))
  unfold term at hz
  exact nonzero_transport _ _ _ _ hz

end PlantedColoring.CumulantBound
