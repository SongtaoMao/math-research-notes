import CliqueSearch.AmplificationUniform
import CliqueSearch.AmplificationMass
import CliqueSearch.AmplificationEdges

/-! Summing the perturbation estimates gives a linear cost in the number of
independent graph blocks. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch
open BiasedCube

theorem vectorInfluence_continuous_seed {S : Type*} [TopologicalSpace S] {n : ℕ}
    (p : ℝ) (F : Graph n → S → Point n) (hF : ∀ G, Continuous (F G)) :
    Continuous (fun u => vectorInfluence p (fun G => F G u)) := by
  apply continuous_finsetSum
  intro e _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul ((((hF _).sub (hF _)).norm).pow 2)

private theorem avg_vectorInfluence {n B : ℕ} (p : unitInterval)
    (F : Graph n → (Fin B → unitInterval) → Point n) (hF : ∀ G, Continuous (F G)) :
    let μ := Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))
    ∫ u, vectorInfluence (p:ℝ) (fun G => F G u) ∂μ =
      ∑ e : Edge n, (p:ℝ)*(1-p)*mean p (fun x =>
        ∫ u, dist (F (graphOfBits (Function.update x e true)) u)
          (F (graphOfBits (Function.update x e false)) u)^2 ∂μ) := by
  let μ := Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))
  let d := fun (e : Edge n) x u => dist (F (graphOfBits (Function.update x e true)) u)
    (F (graphOfBits (Function.update x e false)) u)^2
  have hd (e x) : Continuous (d e x) := ((hF _).dist (hF _)).pow 2
  have hm (e) : Continuous (fun u => mean (p:ℝ) (fun x => d e x u)) := by
    exact continuous_finsetSum _ (fun x _ => continuous_const.mul (hd e x))
  change (∫ u, ∑ e : Edge n, (p:ℝ)*(1-p)*mean p
    (fun x => ‖F (graphOfBits (Function.update x e true)) u -
      F (graphOfBits (Function.update x e false)) u‖^2) ∂μ) = _
  simp_rw [← dist_eq_norm]
  change (∫ u, ∑ e : Edge n, (p:ℝ)*(1-p)*mean p (fun x => d e x u) ∂μ) = _
  rw [integral_finsetSum (f:=fun (e : Edge n) u => (p:ℝ)*(1-p)*mean p (fun x => d e x u))
    Finset.univ (fun e _ => (continuous_const.mul (hm e)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_const_mul]
  congr 1
  unfold mean
  rw [integral_finsetSum (f:=fun (x : Edge n → Bool) u => atom p x * d e x u)
    Finset.univ (fun x _ => (continuous_const.mul (hd e x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul]
  rfl

set_option maxHeartbeats 700000 in
theorem amplification_vectorInfluence {B n : ℕ} (p : unitInterval)
    (g : Graph n → Point n) (α : Graph n → unitInterval) {L r : ℝ}
    (hL : 0 ≤ L) (hr : 0 < r) (norm : ∀ G, ‖g G‖ ≤ L)
    (lip : ∀ G H, |(α G:ℝ)-α H| ≤ dist (g G) (g H)/r) :
    (∫ u, vectorInfluence (p:ℝ) (fun G => amplificationScore g α
      (fun j : Fin B => (blockGraph (amplificationVertices B n) G j,u j)))
      ∂Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))) ≤
      (2+8*(2*L)^2/(3*r^2))*(B:ℝ)*vectorInfluence p g := by
  classical
  let μ := Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))
  let J := amplificationVertices B n
  let K := 2+8*(2*L)^2/(3*r^2)
  let loc := fun (x : Edge (B*n) → Bool) j => graphOfBits (amplificationBits x j)
  let F := fun G (u : Fin B → unitInterval) => amplificationScore g α (fun j => (blockGraph J G j,u j))
  have hF (G) : Continuous (F G) := amplificationUniform_continuous
    (fun j => g (blockGraph J G j)) (fun j => α (blockGraph J G j))
  let cost := fun (e : Edge (B*n)) (x : Edge (B*n) → Bool) =>
    ∫ u, dist (F (graphOfBits (Function.update x e true)) u)
      (F (graphOfBits (Function.update x e false)) u)^2 ∂μ
  let d := fun (e : Edge n) (x : Edge n → Bool) =>
    dist (g (graphOfBits (Function.update x e true))) (g (graphOfBits (Function.update x e false)))^2
  have repr (x : Edge (B*n) → Bool) : F (graphOfBits x) =
      amplificationUniform (fun j => g (loc x j)) (fun j => α (loc x j)) := by
    funext u
    simp only [F,J,amplificationBlock_graphOfBits,amplificationScore,amplificationUniform,loc]
  have cross (e : Edge (B*n)) (he : e ∉ Set.range (blockEdge J)) (x : Edge (B*n) → Bool) :
      cost e x = 0 := by
    have hel (v j) : loc (Function.update x e v) j = loc x j := by
      unfold loc
      rw [amplificationBits_update_other _ _ _ _ (fun f h => he ⟨(j,f),h⟩)]
    unfold cost
    simp only [repr,hel,dist_self,zero_pow (by decide : 2 ≠ 0),integral_zero]
  have internal (b : Fin B) (e : Edge n) (x : Edge (B*n) → Bool) :
      cost (blockEdge J (b,e)) x ≤ K*d e (amplificationBits x b) := by
    let changed := fun v => Function.update x (blockEdge J (b,e)) v
    have self (v) : loc (changed v) b = graphOfBits (Function.update (amplificationBits x b) e v) :=
      congrArg (@graphOfBits n) (amplificationBits_update_self x b e v)
    have other (j) (h : j ≠ b) (v) : loc (changed v) j = loc x j := by
      apply congrArg graphOfBits (amplificationBits_update_other x j _ _ ?_)
      intro f
      exact (blockEdge J).injective.ne (fun h' => h (Prod.mk.inj h').1)
    dsimp only [cost]
    simp_rw [repr]
    have h := amplificationUniform_variation
      (fun j => g (loc (changed true) j)) (fun j => g (loc (changed false) j))
      (fun j => α (loc (changed true) j)) (fun j => α (loc (changed false) j))
      b hL hr (fun j => norm _) (fun j hj => by simp only [other j hj,and_self]) (lip _ _)
    exact h.trans_eq (by rw [self, self])
  change (∫ u, vectorInfluence p (fun G => F G u) ∂μ) ≤ _
  rw [avg_vectorInfluence p F hF]
  change ∑ e, (p:ℝ)*(1-p)*mean p (cost e) ≤ _
  have hc (e) (he : e ∉ Set.range (blockEdge J)) : (p:ℝ)*(1-p)*mean p (cost e) = 0 := by
    simp [mean,cross e he]
  rw [amplification_sum_edges _ hc]
  let c := (p:ℝ)*(1-p)
  have hpos : 0 ≤ c := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  calc
    _ ≤ ∑ b : Fin B, ∑ e : Edge n, c* (K * mean p (d e)) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ hpos
      calc
        _ ≤ mean p (fun x => K*d e (amplificationBits x b)) := expect_le p.2.1 p.2.2 (internal b e)
        _ = _ := by rw [expect_mul,mean_amplificationBits]
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (B:ℝ)*(∑ e : Edge n, c*(K*mean p (d e))) = K*(B:ℝ)*∑ e : Edge n, c * _
      rw [mul_comm K (B:ℝ),mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp [d,dist_eq_norm]
      ring

end CliqueSearch
