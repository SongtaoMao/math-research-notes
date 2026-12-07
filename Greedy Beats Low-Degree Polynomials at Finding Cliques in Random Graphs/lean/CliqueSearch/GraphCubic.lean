import CliqueSearch.Cubic
import CliqueSearch.LocalBucket
import CliqueSearch.PosteriorSum

/-! The graph posterior estimate and the cubic bound for fixed-seed feasible scores. -/
noncomputable section
open scoped BigOperators
namespace CliqueSearch

/-- Proposition 2.5, uniform in the graph size and the clique cap. -/
theorem fixed_seed_posterior (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (a : ℝ) (ha : 1/2 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (f : Graph n → Point n),
      (∀ G, f G ∈ cappedHull G m) → (∑ i, posteriorMass p a f i) ≤
        K*(1+(∑ i, offCharge p f i)^(1/3:ℝ)) := by
  obtain ⟨c,hc,C,hC,L,hL,localCost⟩ := local_bucket p hp h1 a ha
  exact fixed_seed_posterior_of_local_bucket p hp h1 a (by linarith) c C L hc hC hL localCost

/-- Theorem 2.3 for a fixed seed. Probability is over the independent graph edges. -/
theorem fixed_seed_cubic (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (b : ℝ) (hb : 1/2 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (f : Graph n → Point n),
      (∀ G, f G ∈ cappedHull G m) → (∑ i, scoreMass p b f i) ≤
        K*(1+∑ i, offCharge p f i)^(1/3:ℝ) := by
  let a := (b+1/2)/2
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  obtain ⟨C,hC,h⟩ := fixed_seed_posterior p hp h1 a ha
  exact ⟨3*C+1/(b-a)^2, by positivity,
    fixed_seed_cubic_of_posterior hp h1 (by linarith : 0 < a) hab hC.le h⟩

end CliqueSearch
