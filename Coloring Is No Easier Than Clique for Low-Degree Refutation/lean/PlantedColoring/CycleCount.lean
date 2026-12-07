import PlantedColoring.Catalogue
import PlantedColoring.GraphCount
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Signed four-cycles are orthogonal characters, three on each four-element vertex set. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace PlantedColoring.CycleCount
open GraphLaw Fourier MomentMap Equivariance LeadingPatterns

private def edge (a b : Fin 4) (h : a < b) : Edge (Fin 4) := ⟨(a,b),h⟩

/-- The three undirected cycles on four vertices (one per choice of the opposite vertex of 0). -/
def pattern (i : Fin 3) : Finset (Edge (Fin 4)) :=
  if i = 0 then {edge 0 1 (by decide),edge 1 2 (by decide),edge 2 3 (by decide),edge 0 3 (by decide)}
  else if i = 1 then {edge 0 1 (by decide),edge 1 3 (by decide),edge 2 3 (by decide),edge 0 2 (by decide)}
  else {edge 0 2 (by decide),edge 1 2 (by decide),edge 1 3 (by decide),edge 0 3 (by decide)}

private theorem pattern_vertices (i : Fin 3) : edgeVertices (pattern i) = univ := by
  fin_cases i <;> decide

private theorem pattern_card (i : Fin 3) : (pattern i).card = 4 := by
  fin_cases i <;> decide

private theorem pattern_injective : Function.Injective pattern := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

abbrev FourSets (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 4)

private def order {n} (s : FourSets n) := (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).toEmbedding

def labeled {n} (si : FourSets n × Fin 3) : Finset (Edge (Fin n)) :=
  (pattern si.2).image (relabel (order si.1))

private theorem vertices_labeled {n} (si : FourSets n × Fin 3) : edgeVertices (labeled si) = si.1.val := by
  rw [labeled,Catalogue.vertices_image,pattern_vertices]
  exact Finset.image_orderEmbOfFin_univ _ _

theorem labeled_injective {n} : Function.Injective (@labeled n) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hs : s = t := Subtype.ext ((vertices_labeled (s,i)).symm.trans ((congrArg edgeVertices h).trans (vertices_labeled (t,j))))
  subst t
  have h' : pattern i = pattern j := (Finset.image_injective (relabel_injective (order s))) h
  simp [pattern_injective h']

def cycles (n : ℕ) := univ.image (@labeled n)

theorem count_cycles (n : ℕ) : (cycles n).card = 3 * n.choose 4 := by
  rw [cycles,Finset.card_image_of_injective _ labeled_injective]
  simp [FourSets, Fintype.card_prod, Nat.mul_comm]

theorem size_four {n} {F : Finset (Edge (Fin n))} (hF : F ∈ cycles n) : F.card = 4 := by
  obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hF
  rw [labeled,Finset.card_image_of_injective _ (relabel_injective _),pattern_card]

def signedCount (n : ℕ) := expansion (cycles n) (fun _ => 1)

theorem null_variance (n : ℕ) :
    uniform (signedCount n) = 0 ∧
    uniform (fun x => (signedCount n x)^2) = 3 * (n.choose 4 : ℝ) := by
  have he : ∅ ∉ cycles n := fun h => by simpa using size_four h
  constructor
  · simpa [signedCount,he] using expansion_character (cycles n) (fun _ => (1:ℝ)) ∅
  · rw [signedCount,expansion_norm]; simp [count_cycles]

theorem expectation {n : ℕ} (P : Law (Edge (Fin n))) {m : ℝ}
    (hm : ∀ F ∈ cycles n, moment P F = m) :
    mean P (signedCount n) = (3 * (n.choose 4 : ℝ))*m := by
  simp [signedCount,mean_expansion,Finset.sum_congr rfl (fun F hF => hm F hF),count_cycles]

theorem energy_bound {n D : ℕ} (hD : 4 ≤ D) (P : Law (Edge (Fin n))) {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ F ∈ cycles n, m ≤ moment P F) :
    3 * (n.choose 4 : ℝ) * m^2 ≤ uniform (fun x => (projected P D x)^2)-1 := by
  have hs : cycles n ⊆ nonconstantFamily D := by
    intro F hF
    have hd := size_four hF
    exact Finset.mem_erase.mpr ⟨fun he => by simp [he] at hd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
  rw [projected_energy,add_sub_cancel_left]
  calc
    _ = ∑ _F ∈ cycles n, m^2 := by simp [count_cycles]
    _ ≤ ∑ F ∈ cycles n, (moment P F)^2 :=
      Finset.sum_le_sum fun F hF => pow_le_pow_left₀ hm (h F hF) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

/-- A fourth-degree statistic already diverges at k=o(n^(2/3)). -/
theorem obstruction_diverges (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hsmall : (fun n => (k n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^(2/3:ℝ))) :
    Tendsto (fun n => 3*(n.choose 4:ℝ)/(k n:ℝ)^6) atTop atTop := by
  let t := fun n : ℕ => (k n:ℝ)/(n:ℝ)^(2/3:ℝ)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsmall.tendsto_div_nhds_zero,?_⟩
    filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with n h hn
    exact div_pos (by exact_mod_cast h) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hp := (tendsto_pow_atTop (n := 6) (by decide : 6 ≠ 0)).comp ht.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hk,eventually_ge_atTop (6:ℕ),hp.eventually_ge_atTop (b*128)] with n h hn hbound
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hk0 : 0<(k n:ℝ) := by exact_mod_cast h
  have hpow : ((n:ℝ)^(2/3:ℝ))^6 = (n:ℝ)^4 := by
    rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have hchoose := Nat.pow_sub_le_descFactorial n 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hchoose
  norm_num [Nat.factorial] at hchoose
  have hhalf : n ≤ 2*(n+1-4) := by omega
  have hb : n^4 ≤ 16*(24*n.choose 4) := calc
    n^4 ≤ (2*(n+1-4))^4 := Nat.pow_le_pow_left hhalf 4
    _ = 16*(n+1-4)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 16 hchoose
  have hreal : (n:ℝ)^4 ≤ 16*(24*(n.choose 4:ℝ)) := by exact_mod_cast hb
  change b*128 ≤ ((k n:ℝ)/(n:ℝ)^(2/3:ℝ))⁻¹^6 at hbound
  rw [inv_div,div_pow,hpow,le_div_iff₀ (pow_pos hk0 6)] at hbound
  apply (le_div_iff₀ (pow_pos hk0 6)).mpr
  linarith only [hreal, show (b*(k n:ℝ)^6)*128 ≤ (n:ℝ)^4 by linarith only [hbound,show b*128*(k n:ℝ)^6 = b*(k n:ℝ)^6*128 by ring]]

/-- The quantitative estimate yields divergence of the projected likelihood energy. -/
theorem projected_diverges (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hsmall : (fun n => (k n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^(2/3:ℝ)))
    (P : (n : ℕ) → Law (Edge (Fin n)))
    (h : ∀ᶠ n in atTop, ∀ F ∈ cycles n, 1/(k n:ℝ)^3 ≤ moment (P n) F) :
    Tendsto (fun n => uniform (fun x => (projected (P n) 4 x)^2)-1) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (obstruction_diverges k hk hsmall)
  filter_upwards [h] with n hn
  have hb := energy_bound (le_refl 4) (P n) (by positivity) hn
  change 3*(n.choose 4:ℝ)/(k n:ℝ)^6 ≤ _
  calc
    _ = 3*(n.choose 4:ℝ)*(1/(k n:ℝ)^3)^2 := by
      rw [div_pow,one_pow,← pow_mul]; ring
    _ ≤ _ := hb

end PlantedColoring.CycleCount
