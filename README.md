# Bruck's (1974) Common Fixed Point Problem Solved in Reflexive Banach Spaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ESMMM.AIPBO  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25565869  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25345268  
**Hexagon Math:** https://hexagonmath.org/2612.03668

## Abstract

In 1974 Bruck asked whether his common fixed point theorem for commuting nonexpansive maps extends to left reversible semigroups, in which any two right ideals intersect. We prove that it does on every weakly compact convex set C whose closed span has the Radon–Nikodým property, in particular in any reflexive space. So every group, amenable or not, that acts on C by nonexpansive maps has a common fixed point, which answers a question of Borzdyński on these sets. The maps need not be affine or weakly continuous. Some nonexpansive retraction onto the common fixed points maps every closed convex invariant subset of C into itself. The fixed-point theorem has an equivalent form in any Banach space: if a left reversible semigroup of nonexpansive maps of a weakly compact convex set has no common fixed point, then the set contains a 1-Lipschitz curve that is norm-differentiable almost nowhere. Left reversibility, weak compactness and the condition on the span cannot be dropped in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/main/lean (Theorems 1.1–1.5 and 7.3, Corollary 1.6, Proposition B.1, and the relations between conditions (a)–(d), stated as 17 theorems and checked with lake comparator using nanoda 0.4.32). They are proved using only Lean's three standard axioms, and no result from the literature is assumed. The switching tree of Theorem 6.1 is a step of the proof and not one of the 17 statements. Of the special cases in Remark 1.7, Lean states only the one of a single map, and it is not one of the 17 statements. Not formalized are the second proofs in Appendices B.1–B.3, the example of the monoid B_3^+, the action of the free group in Appendix C.8, Section 10, and the earlier results in Table 1. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000053&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bruck-left-reversibility-radon-nikodym/

## Contents

- `paper/bruck_left_reversibility_v3.pdf`: the paper (v3, 35 pages).
- `paper/bruck_left_reversibility_v3.tex`: its LaTeX source.
- `paper/fig1_semigroup_classes.pdf, paper/fig2_switching_tree.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/blob/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:45:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:54:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
