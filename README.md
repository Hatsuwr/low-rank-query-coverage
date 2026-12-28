# Low-rank recovery with required coverage from column and entry queries

David LaPierre · December 2026 · v1.0.0 · 38 pages

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Checks](checks/README.md) · [Lean](lean/README.md) · [Coverage](coverage.html) · [Design](design.html) · [Real budgets](real.html) · [Sparse budgets](sparse.html) · [Release](https://github.com/Hatsuwr/low-rank-query-coverage/releases/tag/v1.0.0) · [Series](https://github.com/Hatsuwr/approximation-and-recovery)

Theorems 4 and 6 separate positive coverage from certainty. Section 4 adds a response requirement at the diagonal. Corollary 8 transfers the sharp tolerance interval under correct reference issuance to every feasible joint budget. Proposition 9 treats zero observations. Section 5 gives designs fixed before observing the input. The change-point model has a separate adversary and appears in Appendix A.

## Reproduce the checks

From the repository root, use Python 3.12 with the [dependencies listed here](checks/README.md).

    python -I -B -S verify.py
    python -B checks/run.py

The first command checks the file inventory. The second runs examples and arithmetic tests with assertions enabled. See the [recorded output](checks/results.txt) and [verification limits](VERIFICATION_STATUS.md).

Open the four HTML files locally for the interactive examples. From the repository root run the three calculator checks with Python 3.12 using check-calculator.py, check-design.py and real-budgets.py.

## Lean verification

Lean checks both bounds in Proposition 9 for finite adaptive rules and sharpness in two batches for low-rank coverage alone, without a budget. It also checks finite inequalities and active sizes. The joint-service interval and conversion to individual reads have written proofs. See the [statement guide](lean/README.md) and the [printed types and axiom reports](lean/statements.txt). To run the automated proof checks, follow the [rebuild instructions](VERIFICATION_STATUS.md#rebuild-the-proofs).

## Related papers

- [Minimax risk for low-rank matrix certification under a diagonal response requirement](https://github.com/Hatsuwr/diagonal-matrix-certification/releases/tag/v1.0.0)
- [Orthogonal representations and colorable subgraphs of perfect graphs](https://github.com/Hatsuwr/orthogonal-graph-representations/releases/tag/v1.0.0)
- [Orbit records and transport under a lower bound on arc mass](https://github.com/Hatsuwr/orbit-records-and-transport/releases/tag/v1.0.0)

## Citation and credit

Cite the [versioned manuscript](https://github.com/Hatsuwr/low-rank-query-coverage/releases/tag/v1.0.0) using [CITATION.cff](CITATION.cff). See [contributions and AI assistance](PROVENANCE.md) and [licensing](LICENSE_SCOPE.md). The paper is offered under CC BY 4.0. Original code is MIT licensed. Third-party rights are unchanged.
