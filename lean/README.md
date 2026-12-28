# Zero observations and finite estimates for recovery

## Proposition 9

[Zero observations](P12Joint.lean) starts from a positive semidefinite completion of rank at most r < N, with prescribed nonzero diagonal and the required zeros. It treats finite-horizon adaptive query rules on a probability space, assuming measurability of the zero observation event and each exact success event. The proof uses at most r independent columns as anchors. Independent sign changes on N − r other indices, or arbitrarily many complex phases, produce indistinguishable completions. A single tape can recover at most one on a common transcript.

For exact coverage at least γ on every eligible low-rank input, let p be the probability on the diagonal input that every observed off-diagonal pair belongs to the specified mask, including runs ending in abstention. The bounds are

- `P12Joint.zero_observations_real` gives p ≤ min(1, (1 − γ)/(1 − 2^(r−N))).
- `P12Joint.zero_observations_complex` gives p ≤ 1 − γ.

[Attainment](P12JointSharp.lean) proves `P12Joint.sharp_real` and `P12Joint.sharp_complex` on complete multipartite masks for low-rank exact coverage alone. The construction attains the stated mask probability and guarantees coverage at least γ. There is no separate diagonal service constraint or query budget in this assertion. Lean models two local batches, a cross-part test followed by a full or dummy read, with a mathematical decoder. Expanding a batch to ordinary reads and joint measurability of a concrete decoder remain written steps. The full joint-service risk theorem is outside this proof.

## Theorem 15 and the large-split estimate

[Finite](P12X/Finite.lean) proves the integer comparison for all 6 ≤ m ≤ 128, m − 1 ≤ 4a and 2a ≤ m − 2. The 2,014 pairs include both endpoints. Lean proves that the factorial-based evaluator agrees with Nat.choose, including the zero convention when the lower index is too large.

[Estimate](P12X/Estimate.lean) proves the real inequality in the manuscript, with b = m − 1 − a, N = m + 2, M = N choose 2, and h = ⌈N/2⌉. Specifically, `P12X.Dense.finite_estimate` bounds M(U₄ + Uₕ) by half the sum of the binomial coefficients (a+1 choose 2) and (b choose 2). Both terms are counted when h = 4. Theorem `tail_estimate` checks the separate numerical comparison for every real w ≥ 128. The graph reduction, changes of variables and analytic estimates leading to the comparisons remain written.

## The four-row test

[Four](P12X/Four.lean) represents every loopless symmetric Boolean adjacency relation on four ordered vertices by six independent bits. Theorem `path_iff` connects the bounded test to reachability by arbitrary walks. A component contributes its first vertex in the fixed order, including an isolated vertex. The three perfect matchings supply the disjoint edge pairs. The signed products in R use integer subtraction.

[Loss](P12X/Loss.lean) gives the resulting inequality over the reals as `P12X.Four.four_loss`. The exhaustive checks of all 64 graphs and the binomial comparisons use Lean kernel reduction. This finite four-row result leaves the limiting expectations and sharpness construction to the paper.

## A five-vertex test with an explicit averaging error

The conclusion is [P12F.finite_five](P12F/Density.lean). Take a finite type of size m ≥ 5 with decidable equality and a symmetric, loopless Boolean adjacency. Sample five distinct vertices uniformly in order. Write p for the edge fraction among ordered distinct pairs. Let c count components among the five vertices. A cut is a complete bipartite graph, allowing an empty part. The expected value of 1 − 2^(1−c) is at least

    (15/16)(1 − 5p/2 + 5p²/4) + Pr(noncut)/192
        − (720/(m−4) + 900p/m)/192.

- [Local](P12F/Local.lean) proves that the ten bits cover the graphs, the four-step path test detects reachability, and the integer inequality holds in all 1,024 cases. Each grouped row represents four ordered terms.
- [Cuts](P12F/Cuts.lean) identifies the parity test with the cut property and characterizes equality in the inequality before the noncut penalty.
- [Conditional](P12F/Conditional.lean), [Sampling](P12F/Sampling.lean) and [Correction](P12F/Correction.lean) prove the ordered-pair square estimate, the exact conditional sample law and the lower bound −720/(m−4) for the correction.
- [Coupling](P12F/Coupling.lean), [Moments](P12F/Moments.lean) and [Density](P12F/Density.lean) replace two positions by a new ordered pair with two swaps, retaining the old pair for inversion. The chance of disturbing the first edge costs at most 4p/m in the joint probability. This yields the matching-count estimate and the displayed bound.

## Active test sizes of six or more

The large-test estimate in Lemma 17 uses independent draws. In [AllSizes](P12S/AllSizes.lean), `P12S.sign_cut_bound` starts with a finite symmetric binary graph and a probability weight on its vertices. The hypotheses require test size s ≥ 6 and edge mass at most 2^(2−s). The proof uses the actual compatible signs to count the ambiguity and gives a penalty of 1/1000 times the weighted edit distance to the degree cut. Repeated sampled vertices and diagonal entries are allowed.

[Active](P12S/Active.lean) links this estimate to the split calculation in Theorem 16. The index n is s − 2, b is the fraction of vertices left after column queries, and x is the smaller part fraction. The declarations `P12S.maximizing` and `P12S.active` establish the stopping and density comparisons. For a test of size s ≥ 6 that is at least as large as the previous test, `P12S.active_test_bound` proves the loss bound including the scaled edit term.

The independent finite weighted estimate has a different sampling convention from the five-vertex estimate above. The measurable extension, passage to draws without replacement, design reduction, limiting statement, finite cut exactness and relative guarantees for all budgets remain written arguments.

## Reproduction

The project contains 39 Lean files including the entry file and supporting modules. [The entry file](Paper12Check.lean) prints the types and axiom reports for 251 named declarations. These include intermediate lemmas. Several declarations can contribute to one manuscript theorem.

The [toolchain](lean-toolchain) pins Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The [manifest](lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other dependency revisions. Run the commands from this directory with Lean and Lake available.

    lake exe cache get Paper12Check.lean
    lake build
    lake env lean -s65536 Paper12Check.lean

Compare the final output with [statements.txt](statements.txt), which lists the types followed by their axiom reports. [AXIOMS.txt](AXIOMS.txt) gives a shorter, dependency-only view. The listed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, or a subset. [SHA256SUMS.txt](SHA256SUMS.txt) lists the distributed files in this directory except the inventory itself.

For a separate kernel replay after the build, use the following command. The prefixes cover the project libraries and the entry module.

    lake env leanchecker -v P12F P12S P12X P12Joint P12JointSharp Paper12Check

## Source and credit

Codex and supporting agents formalized the two bounds in Proposition 9 and their sharpness in the two-batch model. Codex formalized the large-split and four-row estimates. Dot 2 and independent readers checked the integer form and graph definitions. Codex and a supporting agent formalized the signed five-vertex test and finite averaging argument. Dots 1 and 2 and separate readers checked the sampling and coupling against the written estimate. Codex formalized the independent weighted bound and the stopping argument. Dots 1, 2 and 3 with additional readers checked the estimates, the finite-budget proof and its scope.

Original Lean code and configuration use the [MIT license](LICENSE-MIT). Dependencies retain their respective licenses.
