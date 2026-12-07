import CliqueSearch.AmplificationOutput
import CliqueSearch.AmplificationProbability

/-! For outputs differing in one block, the pointwise error involves only that
block's vector difference and weight difference. This permits integration over
a single uniform marginal. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

private theorem blend_one_changed_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ} (w w' : Fin B → ℝ) (x x' : Fin B → E) (b : Fin B) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hx : ∀ j, ‖x' j‖ ≤ L)
    (hz : ∀ j, j ≠ b → w j = w' j ∧ x j = x' j) :
    dist (blendBlocks (List.ofFn fun j => (w j,x j)) 0)
         (blendBlocks (List.ofFn fun j => (w' j,x' j)) 0)^2 ≤
      2 * dist (x b) (x' b)^2 + 2*(w b - w' b)^2 * (2*L)^2 := by
  induction B with
  | zero => exact b.elim0
  | succ n ih =>
    simp only [List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) b hz
    · intro hn
      have eqw (i : Fin n) := (hn i.succ (Fin.succ_ne_zero i)).1
      have eqx (i : Fin n) := (hn i.succ (Fin.succ_ne_zero i)).2
      let tail := blendBlocks (List.ofFn fun i : Fin n => (w' i.succ,x' i.succ)) 0
      have norm_tail : ‖tail‖ ≤ L := by
        apply blendBlocks_norm_le (by simpa using hL)
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact ⟨eqw i ▸ hw i.succ,hx i.succ⟩
      have hdist := dist_le_norm_add_norm (x' 0) tail
      change dist (blendBlock (w 0) (x 0) (blendBlocks _ 0))
        (blendBlock (w' 0) (x' 0) tail)^2 ≤ _
      simp_rw [eqw,eqx]
      exact blendBlock_sq_dist _ _ _ (hw 0) (pow_le_pow_left₀ dist_nonneg
        (hdist.trans (by linarith [hx 0])) 2)
    · intro hn
      obtain ⟨w0,x0⟩ := hn 0 (by exact ne_of_lt (show (0:ℕ) < j.val+1 from Nat.zero_lt_succ _))
      have hh := ih (fun i => w i.succ) (fun i => w' i.succ) (fun i => x i.succ)
        (fun i => x' i.succ) j (fun i => hw i.succ) (fun i => hx i.succ)
        (fun i hi => hn i.succ ((Fin.succ_injective n).ne hi))
      rw [←w0,←x0]
      apply le_trans _ hh
      exact pow_le_pow_left₀ dist_nonneg (blendBlocks_prefix_dist [(w 0,x 0)]
        (by intro z hz; simpa using List.mem_singleton.mp hz ▸ hw 0) _ _) 2

theorem amplificationOutput_one_changed_block {B n : ℕ} (w w' : Fin B → ℝ)
    (x x' : Fin B → EuclideanSpace ℝ (Fin n)) (b : Fin B) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hx : ∀ j, ‖x' j‖ ≤ L)
    (hz : ∀ j, j ≠ b → w j = w' j ∧ x j = x' j) :
    dist (amplificationOutput w x) (amplificationOutput w' x')^2 ≤
      2 * dist (x b) (x' b)^2 + 2*(w b-w' b)^2*(2*L)^2 := by
  simpa [amplificationOutput] using blend_one_changed_block w w'
    (fun j => embedAmplificationBlock j (x j)) (fun j => embedAmplificationBlock j (x' j))
    b hL hw (fun j => by simpa using hx j) (fun j hj => ⟨(hz j hj).1,
      congrArg _ (hz j hj).2⟩)

end CliqueSearch
