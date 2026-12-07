# Clique search in random graphs

The two conclusions of Theorem 1.1 are formalized together in `CliqueSearch.paper_theorem_1_1_strong`. For arbitrary independent seeds, the bound on success probability is $C_{p,\tau}(\Gamma D/s^2+1/s)$. The deterministic construction has degree at most $6\binom{s}{2}$ and failure probability $O(1/\log n)$. The earlier declaration `paper_theorem_1_1` remains available with its cube-root bound. [Theorem statement](CliqueSearch/QuantitativeTheorem.lean) · [Probability model](CliqueSearch/Model.lean)

## Correspondence with the manuscript

Numbers refer to the December 6 manuscript. The links lead to the Lean source for each result.

| Paper | Statement and proof |
| --- | --- |
| Theorem 1.1 | [Quantitative lower bound and deterministic upper bound](CliqueSearch/QuantitativeTheorem.lean) |
| Corollary 1.2 | [Logarithmic clique targets](CliqueSearch/GraphLogThreshold.lean) and [success of the greedy scan](CliqueSearch/GreedyProbabilityLimit.lean) |
| Theorem 1.3 | [Deterministic scores for every norm factor above one and randomized scores at unit budget](CliqueSearch/BudgetTheorem.lean) |
| Theorem 1.4 | [High coordinates and influence from nonincident edges](CliqueSearch/SeededEstimatesCubic.lean) |
| Lemma 2.1 | [Fourier estimate for a rare event](CliqueSearch/Rare.lean) and [covariance inequality](CliqueSearch/Influence.lean) |
| Lemma 2.2 | [Change in the marginals after conditioning](CliqueSearch/Bias.lean) |
| Example 3.1 | [The zero-influence case and the tournament estimate](CliqueSearch/TournamentExample.lean) |
| Proposition 3.2 | [High conditional row means](CliqueSearch/SeededEstimatesCubic.lean) |
| Corollary 3.4 | [Lower and upper influence bounds for the stopped greedy scan](CliqueSearch/GreedyInfluenceLimit.lean) |
| Lemma 3.5 | [Influence of the projection with the graph-dependent clique-number cap](CliqueSearch/SeededProjection.lean) |
| Lemma 3.6 | [Loss of high coordinates for any candidate clique](CliqueSearch/RoundingErrors.lean) |
| Lemma 3.7 | [Amplification on independent graph blocks](CliqueSearch/BlockAmplification.lean) and [the arbitrary-seed statement](CliqueSearch/SeededEstimatesAmplification.lean) |
| Lemma 4.1 | [Signs and second moments of the weights for independent counts](CliqueSearch/BlockWeightLaw.lean) |
| Theorem 4.2 | [Deterministic scores equal to one on a clique of the prescribed size and nonpositive elsewhere](CliqueSearch/ExactUpper.lean) |
| Theorem 5.1 | [Ordinary](CliqueSearch/HypergraphSeed.lean) and [partite](CliqueSearch/HypergraphPartiteSeed.lean) hypergraphs with arbitrary independent seeds |
| Proposition 5.2 | [Ordinary uniform hypergraph construction](CliqueSearch/HypergraphUniformUpper.lean) |
| Theorem 5.3 | [Construction with prescribed quotas in all parts](CliqueSearch/HypergraphPartiteUpper.lean) |
| Corollary 5.4 | [Least degree for rational proportions at a fixed fraction of the online threshold](CliqueSearch/HypergraphThreshold.lean) |
| Proposition A.1 | [Fourier truncation at fixed confidence](CliqueSearch/FourierTruncation.lean) |

In Corollary 5.4 the lower bound allows the high-scoring vertices to contain an independent set with the prescribed quotas. The construction scores exactly one on that set and is nonpositive elsewhere. Thus the two bounds also apply when the scores must identify the set exactly.

The appendix proof chooses a deterministic family of candidate cliques by averaging. It establishes the same degree, norm and success-probability constants as the paper. The proof of greedy success bounds the probability of a small maximal clique directly in the binomial random graph.

## Checking the library

Use Lean 4.33.0 and the Mathlib revision pinned by `lake-manifest.json`. Run these commands from the `lean` directory.

```sh
lake exe cache get
lake build
```

The library entry point checks the axiom dependencies of the results. It allows `propext`, `Classical.choice` and `Quot.sound`. For example, the quantitative graph theorem can be inspected as follows.

```lean
import CliqueSearch

#check CliqueSearch.paper_theorem_1_1_strong
#print axioms CliqueSearch.paper_theorem_1_1_strong
```
