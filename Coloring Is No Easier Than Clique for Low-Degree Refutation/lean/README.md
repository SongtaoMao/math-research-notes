# Lean formalization of *Coloring Is No Easier Than Clique for Low-Degree Refutation*

The main result of the paper is `PlantedColoring.Paper.theorem_one_one`. For each fixed $0<\varepsilon<1/12$, it constructs a family of laws on colorable graphs. The squared norm of the degree-$D$ likelihood projection tends to one uniformly for $n^{1/2+\varepsilon}\le k\le n^{2/3-\varepsilon}$ whenever $D=o((\log n/\log\log n)^2)$. The family is chosen before $D$. The interval records the part below the earlier four-cycle threshold. Its endpoints are strictly ordered for $\varepsilon<1/12$. Corollary 1.2 covers every $k\ge n^{1/2+\delta}$, for fixed $\delta>0$, by using a witness supported on graphs with fewer colors.

The [public import](PlantedColoring.lean) loads the proof and audits its axioms. The [verification record](RESULTS.md) gives the toolchain, commands and checks.

## Reading Theorem 1.1

The statement is [MainTheorem.Conclusion](PlantedColoring/MainTheorem.lean). Three quantifiers determine its meaning.

| Lean expression | Paper |
| --- | --- |
| `∃ P : Laws` | One family $P_{n,k}$ works for every admissible degree sequence. |
| `0 < (P n k).mass x → (graph x).Colorable k` | Every positive-mass outcome admits an ordinary proper coloring. This holds at every graph size for positive $k$. |
| `∀ D, admissible D → ∀ δ > 0, ∀ᶠ n in atTop, ∀ k, inRange ε n k → … < δ` | Given a degree sequence and an accuracy, the same cutoff in $n$ works for every $k$ in the interval. |

[Paper.lean](PlantedColoring/Paper.lean) assembles the law from the calibration and the estimates on its moments. [PolynomialBridge.lean](PlantedColoring/PolynomialBridge.lean) identifies the Walsh degree space with the functions represented by polynomials in the observed edge indicators. The theorem `PolynomialBridge.no_weak_refutation` then gives the lower bound for every $k\ge n^{1/2+\delta}$. The clique comparison uses the published clique results cited in the introduction. This package proves the coloring bound and the comparison with a single independent set in the last section.

## Where the paper is proved

The bowtie calculation and the variance estimate for the edge count before switching are proved in the paper. The table lists the statements checked in Lean. Declaration names are relative to `PlantedColoring`.

| Paper | Lean declarations and files |
| --- | --- |
| §1, strong and weak separation | [Separation.normalize_certificate, exact_totalDegree, strong_to_centered](PlantedColoring/Separation.lean). Centering and dividing by $1-\mathbb E_Q f$ preserves the lower bound on colorable graphs, and the normalized polynomial has vanishing second moment. |
| Corollary 1.2 and the superlogarithmic degree in [KVWX, Conjecture 19](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) | [PolynomialBridge.no_weak_refutation](PlantedColoring/PolynomialBridge.lean), [Conjecture.no_weak_at_three_halves](PlantedColoring/Conjecture.lean), [Separation.no_strong_refutation, no_strong_at_three_halves](PlantedColoring/Separation.lean) |
| §2, the Walsh identity (2) and centered tests | [Fourier.projected_energy](PlantedColoring/Fourier.lean), [PaperInterface.centered_projection](PlantedColoring/PaperInterface.lean) |
| §2, four-cycle bound for measurable labels | [MeasurableFourCycle.cell_bound, measurable_kernel, graphon, uniform_colors](PlantedColoring/MeasurableFourCycle.lean). The last result gives exactly $1/k^3$ for ordinary uniform planting. |
| §2, four-cycles on the full labeled graph | [GraphonLaw.cycle_marginal, expected_count, graphon_energy, graphon_diverges](PlantedColoring/GraphonLaw.lean), [CycleCount.count_cycles, null_variance](PlantedColoring/CycleCount.lean). There are $3\binom n4$ distinct edge sets, and the degree-four energy diverges when $k=o(n^{2/3})$. |
| §2, mixtures of graph laws | [GraphonMixture.graphon_energy, varying_energy](PlantedColoring/GraphonMixture.lean). The bounds hold after mixing the full graph laws, including when the label space varies with the mixture component. |
| §2, the palette and the rooted copies, (3)–(4) | [Regime.palette_ratio](PlantedColoring/Regime.lean), [SignedCopies.insertion_eq_derivative](PlantedColoring/SignedCopies.lean), [TriangleInsertion.insertion_triangle](PlantedColoring/TriangleInsertion.lean). These give the displayed exponent $-3\varepsilon/2$, the derivative of the signed count and the triangle sum over its third vertex. |
| §2, conditional sampling, switching and support, (5)–(6) | [GraphLaw.planted_colorable, planted_moment](PlantedColoring/GraphLaw.lean), [MomentMap.zero_gives_moments](PlantedColoring/MomentMap.lean) |
| Lemmas 3.2 and 3.3, incidence rank (7) and the cumulant bound | [ActualDiagramRank.catalogue_rank](PlantedColoring/ActualDiagramRank.lean), [CumulantBound.actual_cumulant_bound](PlantedColoring/CumulantBound.lean), [Regime.external_ratio_tends_zero](PlantedColoring/Regime.lean) |
| Example 3.1 and Figure 1 | [MomentExamples.two_triangles_example](PlantedColoring/MomentExamples.lean). The two specified five-cycles are actual copies. Both terms have zero mean, and the expectation of their product is positive. |
| Lemma 3.4 | [RootedCopies.actual_insertion_square](PlantedColoring/RootedCopies.lean), [Hypercontractivity.actual_clipping_uniform](PlantedColoring/Hypercontractivity.lean) |
| Lemma 3.5 | [RowDecomposition.row_identity, lower_only, remainder_bound](PlantedColoring/RowDecomposition.lean), [CatalogueCalibration.calibrate, planted_rows](PlantedColoring/CatalogueCalibration.lean), [ComponentCatalogue.small_component_zero](PlantedColoring/ComponentCatalogue.lean) |
| Example 3.6, Remark 3.7 | [TriangleCalibration.triangle_row_limit, exact_calibration_with_triangle, triangle_contribution, actual_triangle_divergence](PlantedColoring/TriangleCalibration.lean). The calibrated coordinate tends to $4/3$. At zero parameters the triangle moment is $-q^{-2}$, giving squared contribution $\binom n3/q^4$. |
| Example 3.6, four-cycle calculation | [CycleCalibration.square_row_limit, calibrated_square_limit, exact_calibration_with_square](PlantedColoring/CycleCalibration.lean). The normalized clipped row is asymptotic to $1+\beta_{C_4}/2$. Every bounded sequence of simultaneous exact zeros has four-cycle coordinate tending to $-2$. |
| §3.3, summing over edge sets, Remark 3.8 | [PerGraphMoment.catalogue_estimate](PlantedColoring/PerGraphMoment.lean), [GraphCount.shape_bounds, bucket_card](PlantedColoring/GraphCount.lean), [DegreeBound.entropy_littleO, degree_prefactor_tends_zero](PlantedColoring/DegreeBound.lean) |
| Proposition 4.1, uniform strong separation and exact degree | [IndependentSets.strong_separation](PlantedColoring/IndependentSets.lean), [IndependentSets.certificate_degree_exact](PlantedColoring/CertificateDegree.lean), [IndependentSets.degree_uniform, normalized_second_uniform, count_ratios_uniform](PlantedColoring/SingleIndependentSet.lean) |
| §4, a single independent set and the choice of radius | [IndependentSets.single_eq_scaled, single_second_le, below_threshold_mean](PlantedColoring/SingleIndependentSet.lean), [GraphEncoding.same_graph, same_expectation](PlantedColoring/GraphEncoding.lean), [PaperInterface.strong_on_cube](PlantedColoring/PaperInterface.lean). Both certificates are tested against the same uniform graph law used in the lower bound. |
| §4, direct evaluation | [IndependentSets.direct_factor_count](PlantedColoring/IndependentSets.lean), [IndependentSets.direct_cost_quasipolynomial](PlantedColoring/SingleIndependentSet.lean). The cost counts pair checks in direct enumeration. |

## The calibration argument

Lemma 3.5 asserts a simultaneous zero in one compact set for all sufficiently large $n$ and all admissible $k$. The paper obtains this zero using the inverse of a limiting triangular map. [ConcreteCalibration.lean](PlantedColoring/ConcreteCalibration.lean) chooses a box in order of increasing vertex count and estimates each coordinate on its opposite faces. [Calibration.lean](PlantedColoring/Calibration.lean) applies Brouwer's theorem to this box. This proves the stated lemma directly. The triangle and four-cycle calculations identify two of the limiting rows in Example 3.6.

Brouwer's theorem is supplied by a [pinned Lean proof](https://github.com/harfe/fixed-point-theorems-lean4/blob/0684d5803ab318f7c02b0878928bc0cd0d655d9d/FixedPointTheorems/brouwer.lean). Definitions and proofs of the four-cycle bound, the incidence rank estimate, clipping and the independent-set certificate are in the modules above.

## Reproduce the checks

From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --verbose PlantedColoring
```

The manifest pins Mathlib and the Brouwer dependency. Warnings in project modules are errors. The public import checks each project theorem, including private and generated theorems, against the three permitted foundational axioms `propext`, `Classical.choice` and `Quot.sound`. The last command independently replays the compiled modules in the Lean kernel.
