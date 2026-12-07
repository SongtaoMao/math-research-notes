import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A Lipschitz detector for blocks with many large coordinates. The set used
to define the distance may be taken in the whole Euclidean space. -/
noncomputable section
open scoped BigOperators
namespace CliqueSearch

def smallBlockSet {n : ℕ} (β m : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ((Finset.univ.filter fun i => β < x i).card : ℝ) ≤ m}

def blockDetector {n : ℕ} (β m radius : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 1 (Metric.infDist x (smallBlockSet β m) / radius)

theorem blockDetector_mem_Icc {n : ℕ} {β m radius : ℝ} (hr : 0 ≤ radius)
    (x : EuclideanSpace ℝ (Fin n)) : blockDetector β m radius x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg Metric.infDist_nonneg hr), min_le_left _ _⟩

theorem blockDetector_pos_many {n : ℕ} {β m radius : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : 0 < blockDetector β m radius x) :
    m < ((Finset.univ.filter fun i => β < x i).card : ℝ) := by
  by_contra! hsmall
  have hz := Metric.infDist_zero_of_mem (show x ∈ smallBlockSet β m from hsmall)
  simp [blockDetector, hz] at h

theorem blockDetector_lipschitz {n : ℕ} {β m radius : ℝ} (hr : 0 < radius)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |blockDetector β m radius x - blockDetector β m radius y| ≤ dist x y / radius := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := smallBlockSet β m
  have side (v w : EuclideanSpace ℝ (Fin n)) :
      Metric.infDist v C / radius ≤ Metric.infDist w C / radius + dist v w / radius := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right Metric.infDist_le_infDist_add_dist hr.le
  have hxy := side x y
  have hyx := side y x
  rw [dist_comm y x] at hyx
  have hn := div_nonneg (dist_nonneg (x:=x) (y:=y)) hr.le
  change |min 1 (Metric.infDist x C/radius) - min 1 (Metric.infDist y C/radius)| ≤ _
  rw [abs_le]
  constructor <;> (simp only [min_def]; split_ifs <;> linarith)

/-- With at least 2m coordinates at b, moving into the small-block set
costs at least (b-β)√m in Euclidean distance. -/
theorem blockDetector_eq_one {n : ℕ} {b β m : ℝ} (hβ : 0 ≤ β) (hb : β < b)
    (hm : 0 < m) (x : EuclideanSpace ℝ (Fin n))
    (hx : 2*m ≤ ((Finset.univ.filter fun i => b ≤ x i).card : ℝ)) :
    blockDetector β m ((b-β)*Real.sqrt m) x = 1 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ smallBlockSet β m := by
    simp [smallBlockSet, not_lt.mpr hβ, hm.le]
  have hr : 0 < (b-β)*Real.sqrt m := mul_pos (sub_pos.mpr hb) (Real.sqrt_pos.2 hm)
  unfold blockDetector
  apply min_eq_left
  apply (one_le_div hr).mpr
  apply (Metric.le_infDist (Set.nonempty_of_mem hzero)).mpr
  intro y hy
  let S := Finset.univ.filter fun i => b ≤ x i
  let T := Finset.univ.filter fun i => β < y i
  have ht : (T.card:ℝ) ≤ m := hy
  have hs : 2*m ≤ (S.card:ℝ) := hx
  have cardinal : (S.card:ℝ) ≤ ((S \ T).card:ℝ) + (T.card:ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=S) (t:=T)
  have hpoint (i) (hi : i ∈ S \ T) : (b-β)^2 ≤ (x i-y i)^2 := by
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hi
    have hx' : b ≤ x i := (Finset.mem_filter.mp hx).2
    have hy' : y i ≤ β := le_of_not_gt (fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (by linarith) _
  have energy : ∑ i, (x i-y i)^2 = dist x y ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]; rfl
  have lower : m*(b-β)^2 ≤ dist x y ^ 2 := calc
    _ ≤ ((S \ T).card:ℝ)*(b-β)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ∑ _ ∈ S \ T, (b-β)^2 := by simp
    _ ≤ ∑ i ∈ S \ T, (x i-y i)^2 := Finset.sum_le_sum hpoint
    _ ≤ ∑ i, (x i-y i)^2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = _ := energy
  have hr2 : ((b-β)*Real.sqrt m)^2 ≤ dist x y^2 := by
    rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
    exact lower
  exact (sq_le_sq₀ hr.le dist_nonneg).mp hr2

end CliqueSearch
