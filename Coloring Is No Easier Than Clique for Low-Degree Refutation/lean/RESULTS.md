# Verification record

## December 6, 2026

Verified the Lean project against the version of the paper dated December 6, 2026. The [paper-to-Lean table](README.md#where-the-paper-is-proved) lists the corresponding declarations.

| Check | Result |
| --- | --- |
| Source and dependency versions | Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, Brouwer `0684d5803ab318f7c02b0878928bc0cd0d655d9d`. |
| Strict build | `lake build` succeeded with warnings treated as errors in all project modules. |
| Axiom audit | The public import checked **1,484 theorem declarations** across the project, including private and generated declarations. All their dependencies belong to `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | The 52 earlier proof modules are byte-for-byte identical to the modules previously replayed. Independent kernel replay also succeeded for the two new modules, `PlantedColoring.Separation` and `PlantedColoring.CycleCalibration`. The strict build checked the updated public import. |
| Source audit | The public import covers every project module. No unfinished proofs, project axioms or use of `native_decide` appeared in the Lean sources. |

The build used locally available compiled releases of the pinned dependencies. The independent replay checked project declarations against their imported environments. The theorem count includes auxiliary and generated declarations. It does not count distinct mathematical claims in the paper.

### Claims checked in this revision

* The strong-to-weak normalization preserves soundness and the degree bound. Corollary 1.2 now has explicit Lean statements excluding strong and weak separation for the full color range, including the choice $D=\lfloor(\log n)^{3/2}\rfloor$ in KVWX, Conjecture 19.
* The four-cycle row has limiting polynomial $1+\beta_{C_4}/2$. Every bounded sequence of simultaneous exact calibration vectors on the stated color range has four-cycle coordinate tending to $-2$. The bowtie row and the direct variance estimate for the unswitched edge count are proved in the paper.

* For measurable label spaces and mixtures, the full graph law realizes the four-cycle marginal. Counting all $3\binom n4$ copies yields the divergence of the projected energy below $n^{2/3}$ colors.
* For the construction in §2, differentiating the signed count gives the rooted insertion. On a triangle, the root and third vertex determine the copy uniquely.
* Example 3.1 and Figure 1 use the two five-cycles on the six vertices drawn in the paper. The two terms have zero individual means and positive product expectation.
* In Example 3.6 and Remark 3.7 the calibrated triangle coefficient tends to $4/3$. Before calibration, the actual triangle contribution is $\binom n3/q^4$.
* Proposition 4.1 and the last paragraph hold for the same uniform graph law as Theorem 1.1. For the single-set normalization $f_{\mathrm{ind}}=kf$, the proof gives $\mathbb E_Q f_{\mathrm{ind}}^2\le 2/k^2$ when $4kr^2\le n$. The cutoff in $n$ for the uniform statements is independent of $k$.
* The degree of the counting polynomial is exactly $\binom r2$. The finite second-moment estimate in §4 has relative error at most $14kr^2/n$ in the upper bound. The lower bound on the mean below the radius threshold and the number of edge checks in direct enumeration are also proved.

Lemma 3.5 uses the box argument described in the [calibration section](README.md#the-calibration-argument). The published clique and sum-of-squares bounds cited for comparison in the introduction are external results.

### Published comparisons

The introduction uses the clique constant 2.1, the coloring range with fixed $0<b<1/2$, and the conjecture from [Kothari, Vempala, Wein and Xu, COLT 2023](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=12). The [statement of the conjecture](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) appears immediately before Corollary 1.2.

The sparse comparison uses the bounded projected norm in [Bandeira et al., Theorem 23](https://proceedings.mlr.press/v134/bandeira21a/bandeira21a.pdf#page=22), which excludes strong separation in the regime stated in the paper. The logarithmic sum of squares lower bound for assigning exactly one color to each vertex is due to [Potechin and Xu](https://doi.org/10.1145/3717823.3718151).
