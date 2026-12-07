import PlantedColoring.ConcreteCalibration

import PlantedColoring.ActualDiagramRank

import PlantedColoring.Catalogue

import Mathlib.Data.Finset.Grade

/-! Exact, uniformly bounded calibration for the concrete connected Eulerian catalogue. -/
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset
namespace PlantedColoring.CatalogueCalibration
open Catalogue GraphLaw MomentMap Regime RowDecomposition DiagramMoments
open LeadingPatterns (edgeVertices externalCount)
open RawExpansion (Diagram multiplicity equalGraph)

private theorem singleton_cumulant (m : Finset Unit → ℝ) : cumulant m = m univ := by
  classical
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a=b)
  have ha : IsAtom (univ : Finset Unit) := by rw [Fintype.univ_unit]; exact isAtom_singleton _
  let hUnique : Unique (Partition Unit) := ha.uniqueFinpartition (P := ⊤)
  have hparts : (default : Partition Unit).parts = {univ} := by
    rw [show (default : Partition Unit) = Finpartition.indiscrete ha.1 from Subsingleton.elim _ _]
    rfl
  unfold cumulant
  rw [Fintype.sum_unique]
  simp only [hparts,card_singleton,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul,prod_singleton]

private theorem rank_one {n r : ℕ} (ord : Fin r → ℕ)
    (pat : (t : Fin r) → Finset (Edge (Fin (ord t)))) (F : Finset (Edge (Fin n)))
    (hconn : ∀ t, (LowDegrees.patternGraph (pat t)).Connected)
    (heven : ∀ t x, Even (Switching.degree (endpoints (pat t)) x))
    (hn : F.Nonempty) (anchor : Fin n)
    (hbase : ∀ e : F, (equalGraph (fun _ : F => true) (fun e => e.val.val.1)
      (fun e => e.val.val.2)).Reachable anchor e.val.val.1) :
    HasRank (families ord pat n) F ord := by
  classical
  intro d he
  let S : Unit → Finset (Edge (Fin n)) := fun _ => F
  let D : (j : Unit) → Diagram (families ord pat n) (S j) := fun _ => d
  let f : (j : Unit) → Unit → ℝ := fun _ _ => 1
  have hκ : cumulant (blockMoment f (fun j => multiplicity (D j))) ≠ 0 := by
    rw [singleton_cumulant, block_expectation]
    simp [D,f,avg_one,he]
  have hr := ActualDiagramRank.catalogue_rank ord pat hconn heven D (fun _ => hn)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => anchor) (fun _ e => hbase e) f hκ
  have hextra : (ActualDiagramRank.extra D).card = externalCount d := by
    simp [ActualDiagramRank.extra,ActualDiagramRank.used,ActualDiagramRank.bases,D,S,
      externalCount]
  have hbases : ActualDiagramRank.bases S = edgeVertices F := by
    simp [ActualDiagramRank.bases,S]
  have hg : forcedRank (LeadingPatterns.forcedGraph d) = forcedRank (ActualDiagramRank.forcedGraph D ()) :=
    forced_rank_embedding (Function.Embedding.subtype (· ∈ edgeVertices F)) (fun e => RawExpansion.forced (d e))
      (ActualDiagramRank.leftEnd S ()) (ActualDiagramRank.rightEnd S ())
  rw [hextra,hbases] at hr
  simp only [Fintype.card_unit,Fintype.univ_unit,sum_singleton] at hr
  rw [hg]
  change (edgeVertices F).card + 2*externalCount d + 1 ≤
    forcedRank (ActualDiagramRank.forcedGraph D ()) + (∑ e : F, RawExpansion.choiceCost ord (d e)) + 2 at hr
  have hv : 0 < (edgeVertices F).card := by
    obtain ⟨e,he⟩ := hn
    exact card_pos.mpr ⟨e.val.1,mem_biUnion.mpr ⟨e,he,mem_insert_self ..⟩⟩
  omega

/-- The single-component incidence bound holds for every sampled catalogue row. -/
theorem sample_rank {cutoff n : ℕ} (hn : cutoff ≤ n) (i : Fin (size cutoff)) :
    HasRank (families (orders cutoff) (templates cutoff) n) (sample cutoff n i) (orders cutoff) := by
  classical
  let F := sample cutoff n i
  have hne : F.Nonempty := by
    rw [←card_pos,sample_card hn i]; exact card_pos.mpr (eligible_rep (ordered cutoff i)).1
  have hc (j : Fin (size cutoff)) : (LowDegrees.patternGraph (templates cutoff j)).Connected :=
    (eligible_rep (ordered cutoff j)).2.1
  have he (j : Fin (size cutoff)) (x : Fin (orders cutoff j)) :
      Even (Switching.degree (endpoints (templates cutoff j)) x) := by
    rw [Bridges.degree_eq_graph_degree]; exact (eligible_rep (ordered cutoff j)).2.2 x
  obtain ⟨iso⟩ := copy_iso _ (spans (ordered cutoff i)) F (sample_copy hn i)
  have hcore := iso.connected_iff.mp (hc i)
  obtain ⟨e,heF⟩ := hne
  let a := ActualDiagramRank.leftEnd (fun _ : Unit => F) () ⟨e,heF⟩
  apply rank_one _ _ _ hc he ⟨e,heF⟩ a.val
  intro p
  let b := ActualDiagramRank.leftEnd (fun _ : Unit => F) () p
  rw [DiagramConnectivity.equalGraph_true_eq_patternGraph]
  exact (hcore.preconnected a b).map (SimpleGraph.Embedding.induce
    (G := LowDegrees.patternGraph F) (edgeVertices F : Set (Fin n))).toHom

/-- A single bounded parameter box works for every sufficiently large host and
every admissible palette size. All its sampled clipped moments vanish exactly. -/
theorem calibrate (cutoff : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Calibration.Params (size cutoff), (∀ i, 0 < R i) ∧
      ∀ᶠ n in atTop, ∀ k, inRange ε n k → ∃ β ∈ Set.Icc (-R) R,
        normalized (orders cutoff) (templates cutoff) (k/2) (sample cutoff n) β = 0 := by
  apply ConcreteCalibration.calibrate (orders cutoff) (templates cutoff) (sample cutoff)
    (fun j => spans (ordered cutoff j)) (fun j => (order_bounds cutoff j).1)
    (fun j => (eligible_rep (ordered cutoff j)).1) (increasing cutoff) cutoff (max 1 (cutoff^2))
    (fun j => (order_bounds cutoff j).2) (le_max_left _ _) (fun i => (edge_bound cutoff i).trans (le_max_right _ _)) _ hε
  filter_upwards [eventually_ge_atTop cutoff] with n hn
  exact fun i => ⟨sample_card hn i,sample_unique hn i,sample_rank hn i⟩

/-- The same bounded vector kills every canonical graph character under the
actual random graph law, including the independent final switch. -/
theorem planted_rows (cutoff : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Calibration.Params (size cutoff), (∀ i, 0 < R i) ∧
      ∀ᶠ n in atTop, ∀ k, inRange ε n k → ∃ (hq : 0 < k/2) (β : Calibration.Params (size cutoff)),
        β ∈ Set.Icc (-R) R ∧
          letI : NeZero (k/2) := ⟨hq.ne'⟩
          ∀ i, Fourier.moment (planted (k/2) (orders cutoff) (families (orders cutoff) (templates cutoff) n) β)
            (sample cutoff n i) = 0 := by
  obtain ⟨R,hR,hcal⟩ := calibrate cutoff hε
  refine ⟨R,hR,?_⟩
  filter_upwards [hcal,palette hε] with n hc hp
  intro k hk
  obtain ⟨β,hbox,hzero⟩ := hc k hk
  have hq := (hp k hk).1
  let _ : NeZero (k/2) := ⟨hq.ne'⟩
  exact ⟨hq,β,hbox,zero_gives_moments (orders cutoff) (templates cutoff) (k/2) (sample cutoff n) β hzero⟩

end PlantedColoring.CatalogueCalibration
