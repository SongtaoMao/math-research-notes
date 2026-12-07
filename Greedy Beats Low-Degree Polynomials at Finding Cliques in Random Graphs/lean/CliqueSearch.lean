import CliqueSearch.Bias
import CliqueSearch.Buckets
import CliqueSearch.Centered
import CliqueSearch.CliqueNumber
import CliqueSearch.Deletion
import CliqueSearch.EdgeCharge
import CliqueSearch.Gate
import CliqueSearch.GraphCube
import CliqueSearch.HighMass
import CliqueSearch.Mask
import CliqueSearch.Moments
import CliqueSearch.PosteriorPair
import CliqueSearch.Pair
import CliqueSearch.MainResult
import CliqueSearch.QuantitativeTheorem
import CliqueSearch.FourierTruncation
import CliqueSearch.HypergraphPartiteSeed
import CliqueSearch.HypergraphPartiteUpper
import CliqueSearch.GreedyInfluenceLimit
import CliqueSearch.BudgetTheorem
import CliqueSearch.RoundingErrors
import CliqueSearch.ExactUpper
import CliqueSearch.SeededEstimates
import CliqueSearch.HypergraphDegreeLimit
import CliqueSearch.HypergraphUniformUpper
import CliqueSearch.BlockWeightLaw
import CliqueSearch.HypergraphThreshold
import CliqueSearch.GraphLogThreshold
import CliqueSearch.TournamentExample
import CliqueSearch.AmplificationSensitivity
import Lean.Util.CollectAxioms

-- Check the exported results against the standard foundations of Mathlib.
run_cmd do
  for thm in #[``CliqueSearch.paper_theorem_1_1_strong,
      ``CliqueSearch.FourierTruncation.fixed_probability,
      ``CliqueSearch.Hypergraph.uniform_randomized_degree_bound,
      ``CliqueSearch.Hypergraph.partite_randomized_degree_bound,
      ``CliqueSearch.Hypergraph.balanced_independent_sets,
      ``CliqueSearch.deterministic_block_amplification,
      ``CliqueSearch.deterministic_budget,
      ``CliqueSearch.unit_budget,
      ``CliqueSearch.greedy_cubic_influence,
      ``CliqueSearch.greedy_wein_success_tends_to_one,
      ``CliqueSearch.below_projection_of_clique,
      ``CliqueSearch.projection_influence_clique_number,
      ``CliqueSearch.BiasedCube.inverseEnergy_event_le,
      ``CliqueSearch.BiasedCube.covariance_sq_le,
      ``CliqueSearch.BiasedCube.rare_conditioned_absence_count,
      ``CliqueSearch.graph_log_degree_lower,
      ``CliqueSearch.graph_log_degree_upper,
      ``CliqueSearch.seeded_cubic,
      ``CliqueSearch.seeded_posterior,
      ``CliqueSearch.rowMean_fibre_integral,
      ``CliqueSearch.seeded_projection_influence,
      ``CliqueSearch.seeded_block_amplification,
      ``CliqueSearch.seeded_zero_off_influence_example,
      ``CliqueSearch.block_weight_estimates,
      ``CliqueSearch.blockWeight_sign,
      ``CliqueSearch.clique_scores_with_monomial_slack,
      ``CliqueSearch.Hypergraph.ordinary_sublogarithmic_degree,
      ``CliqueSearch.Hypergraph.balanced_sublogarithmic_degree,
      ``CliqueSearch.Hypergraph.Uniform.ordinary_fixed_fraction_upper,
      ``CliqueSearch.Hypergraph.balanced_least_degree,
      ``CliqueSearch.Hypergraph.packet_total_is_rounded_online_size] do
    let dependencies ← Lean.collectAxioms thm
    let extra := dependencies.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {thm}: {extra}"
