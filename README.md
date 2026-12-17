# Bruck's (1974) Left-Reversibility Problem Solved on Reflexive and Radon–Nikodým Spaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Bruck's (1974) Left-Reversibility Problem Solved on Reflexive and Radon–Nikodým Spaces*.

## Summary

We solve Bruck's 1974 left-reversibility problem on every reflexive Banach space, on every weakly compact convex subset of a Banach space with the Radon–Nikodým property, and on any weakly compact convex domain `C` in which every Lipschitz curve `γ : [0, 1] -> C` is norm-differentiable on a set of positive Lebesgue measure. For any nonempty algebraically left reversible semigroup `S` acting on `C` (or on a nonexpansive retract `D ⊆ C`) by arbitrary nonlinear, weakly discontinuous nonexpansive maps, the common fixed-point set `Fix(S)` is nonempty and admits an invariant-subset-preserving nonexpansive retraction — covering every group, including nonamenable groups such as `F_2`. The proof isolates an explicit `1`-Lipschitz almost-everywhere nondifferentiable curve obstruction and gives sharp counterexamples separating algebraic from topological left reversibility in `SO(3)`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/bruck_left_reversibility_v1.pdf` | Frozen `v1` manuscript PDF (25 pages) |
| `paper/bruck_left_reversibility_v1.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`BruckLeftReversible`, `27` unconditional `PROVED` declarations across `18` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`27` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorem 1.1 and results deduced from it kept in paper):** Key steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the algebra of left reversibility and restriction of scalars of Lemma 2.1 for duals, weak topologies, and slices; Propositions 3.1, 4.2, 4.3, and 5.1 and Lemmas 3.2 and 4.1 in a minimal invariant set of Chebyshev radius one; the Section 8 passage from common fixed points to an invariant-subset-preserving nonexpansive retraction; the isometry clauses of Theorem 1.2 and reductions in Theorems 1.1(3) and 1.3; Theorem 1.4(1); Theorem 1.5(1), (4), the simplex example of Theorem 1.5(2), and the pointwise identities behind Alspach's map in Theorem 1.5(3). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
