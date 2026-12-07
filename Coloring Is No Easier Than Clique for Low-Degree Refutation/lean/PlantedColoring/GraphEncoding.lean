import PlantedColoring.GraphLaw
import PlantedColoring.IndependentSets
import Mathlib.Data.Finset.Powerset

/-! The edge-bit law in the lower bound and the subset-of-pairs law in the
independent-set calculation describe the same labeled graph, including at n=0. -/
noncomputable section
open scoped BigOperators
open Finset
namespace PlantedColoring.GraphEncoding
open GraphLaw Fourier
open IndependentSets (Vertices EdgeSet allEdges pairs nullMean)

def ends {n : ℕ} (e : Edge (Fin n)) : Vertices n := {e.val.1,e.val.2}

theorem ends_injective (n : ℕ) : Function.Injective (@ends n) := by
  rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ h
  change ({a,b}:Finset (Fin n)) = {c,d} at h
  change a < b at hab
  change c < d at hcd
  have ha : a=c ∨ a=d := by simpa only [mem_insert,mem_singleton] using (show a ∈ ({c,d}:Finset _) from h ▸ mem_insert_self ..)
  have hb : b=c ∨ b=d := by simpa only [mem_insert,mem_singleton] using (show b ∈ ({c,d}:Finset _) from h ▸ by simp)
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> (subst_vars; first | rfl | omega)

private theorem ends_mem {n : ℕ} (e : Edge (Fin n)) : ends e ∈ allEdges n :=
  Finset.mem_powersetCard.mpr ⟨subset_univ _, Finset.card_pair e.property.ne⟩

private theorem exists_ends {n : ℕ} {s : Vertices n} (hs : s ∈ allEdges n) : ∃ e : Edge (Fin n), ends e = s := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨⟨(a,b),h⟩,rfl⟩
  · exact ⟨⟨(b,a),h⟩,Finset.pair_comm ..⟩

/-- The set of present edges; a false coordinate is the sign +1. -/
def encode {n : ℕ} (x : Cube (Edge (Fin n))) : EdgeSet n :=
  (univ.filter fun e => x e = false).image ends

def decode {n : ℕ} (G : EdgeSet n) (e : Edge (Fin n)) : Bool := decide (ends e ∉ G)

theorem ends_mem_encode {n : ℕ} (x : Cube (Edge (Fin n))) (e : Edge (Fin n)) :
    ends e ∈ encode x ↔ x e = false := by
  simp [encode,Finset.mem_image, (ends_injective n).eq_iff]

private theorem encode_valid {n : ℕ} (x : Cube (Edge (Fin n))) : encode x ⊆ allEdges n := by
  intro s hs
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hs
  exact ends_mem e

/-- The two sample spaces are in bijection. -/
def graphEquiv (n : ℕ) : Cube (Edge (Fin n)) ≃ ↥((allEdges n).powerset) where
  toFun x := ⟨encode x,mem_powerset.mpr (encode_valid x)⟩
  invFun G := decode G.val
  left_inv x := by funext e; cases h : x e <;> simp [decode,ends_mem_encode,h]
  right_inv G := by
    apply Subtype.ext
    ext s
    change s ∈ encode (decode G.val) ↔ s ∈ G.val
    by_cases h : s ∈ allEdges n
    · obtain ⟨e,rfl⟩ := exists_ends h
      simp [ends_mem_encode,decode]
    · exact iff_of_false (fun hs => h (encode_valid _ hs)) (fun hs => h (mem_powerset.mp G.property hs))

theorem same_graph {n : ℕ} (x : Cube (Edge (Fin n))) :
    IndependentSets.graph (encode x) = GraphLaw.graph x := by
  ext u v
  change (u ≠ v ∧ ({u,v}:Vertices n) ∈ encode x) ↔ _
  rcases lt_trichotomy u v with h|rfl|h
  · let e : Edge (Fin n) := ⟨(u,v),h⟩
    have hh : ({u,v}:Vertices n) ∈ encode x ↔ x e = false := ends_mem_encode x e
    simp [hh, GraphLaw.graph, h, h.ne,not_lt_of_ge h.le,e]
  · simp
  · let e : Edge (Fin n) := ⟨(v,u),h⟩
    have hh : ({u,v}:Vertices n) ∈ encode x ↔ x e = false := (Finset.pair_comm u v) ▸ ends_mem_encode x e
    simp [hh, GraphLaw.graph, h, h.ne',not_lt_of_ge h.le,e]

/-- The two definitions of uniform expectation agree for every rational statistic. -/
theorem same_expectation {n : ℕ} (f : EdgeSet n → ℚ) :
    uniform (fun x => (f (encode x):ℝ)) = (nullMean n f:ℝ) := by
  have hs := (graphEquiv n).sum_comp (fun G => f G.val)
  change (∑ x, f (encode x)) = _ at hs
  rw [Finset.sum_coe_sort] at hs
  have hcard : Fintype.card (Edge (Fin n)) = n.choose 2 := by
    let e := Equiv.ofBijective (fun e : Edge (Fin n) => (⟨ends e,ends_mem e⟩ : ↥(allEdges n))) (by
      refine ⟨fun a b h => ends_injective _ (congrArg Subtype.val h),?_⟩
      rintro ⟨s,h⟩; obtain ⟨a,rfl⟩ := exists_ends h; exact ⟨a,rfl⟩)
    simpa [IndependentSets.allEdges,IndependentSets.pairs] using Fintype.card_congr e
  unfold uniform nullMean
  rw [hcard]
  push_cast
  simp only [← Rat.cast_sum,hs]

end PlantedColoring.GraphEncoding
