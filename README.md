# Bruck's (1974) Common Fixed Point Problem Solved in Reflexive Banach Spaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 23, 2026). Version 1 (`v1`, December 17, 2026) had the title *Bruck's (1974) Left-Reversibility Problem Solved on Reflexive and Radon–Nikodým Spaces*.

This repository contains the manuscript (PDF and LaTeX source) and a partial Lean 4 formalization (`lean/` and `comparator/`).

## Summary

In 1974 Bruck asked whether his common fixed point theorem for commuting nonexpansive maps extends to left reversible semigroups, in which any two right ideals intersect. We prove that it does on every weakly compact convex set `C` whose closed span has the Radon–Nikodým property, in particular in any reflexive space. So every group, amenable or not, that acts on `C` by nonexpansive maps has a common fixed point. The maps need not be affine or weakly continuous. Some nonexpansive retraction onto the common fixed points maps every closed convex invariant subset of `C` into itself.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/bruck_left_reversibility_v2.pdf` | Manuscript, version 2 (35 pages) |
| `paper/bruck_left_reversibility_v2.tex` | LaTeX source of version 2, with the two figures as PDF files |
| `lean/` | Lean 4 formalization of 27 statements, unchanged since version 1 |
| `comparator/` | Files and guide for the check with `lake comparator` |
| `SHA256SUMS` | SHA-256 checksums |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 27 checked statements (covering Propositions 3.1, 4.2, 4.3, and 5.1 and Lemmas 3.2 and 4.1 for a minimal invariant set of Chebyshev radius one, the Section 8 and Appendix C.6 retraction step, Theorems 1.4(1), 1.5(1), and 1.5(4), and algebraic and reduction steps listed in the linked folder) are proved using only Lean's three standard axioms. The retraction step is an implication: it assumes the common fixed points that Theorem 1.1(1) provides. Beyond these 27 statements, nothing in the paper is formalized, in particular not Theorem 1.1 and the results deduced from it, Sections 6 and 7 (including Theorem 7.3), and Appendix D.

So 26 of the 27 checked statements are proved unconditionally, and one, the retraction step, is an implication assuming the common fixed points of Theorem 1.1(1).

**Numbers.** The Lean files cite the numbers of version 1. The numbers they cite are the same in version 2, with five exceptions:

| Version 1 | Version 2 |
| --- | --- |
| equation (1.5), the two rotations | equation (C.14) |
| Corollary 1.7 | Remark 1.7 |
| Section 6, Lemmas 6.1 and 6.2, Theorem 6.3 | Section 6 (Theorem 6.1) and Appendix D (Lemmas D.1 and D.2, Proposition D.3) |
| Section 7, closing arguments under (a), (b), (c) | Appendix B |
| Appendix A, the spaces `ℓ¹(Γ)` | Section 9, proof of Corollary 1.6 |

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md).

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:45:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
