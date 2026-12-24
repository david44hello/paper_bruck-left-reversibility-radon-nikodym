<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000053](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000053&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bruck-left-reversibility-radon-nikodym/
<!-- LIVE-LINKS-END -->

# Bruck's (1974) Common Fixed Point Problem Solved in Reflexive Banach Spaces: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym).

This folder proves all theorems of the paper in Lean 4: Theorems 1.1 to 1.5, Corollary 1.6, Theorems 6.1 and 7.3 and Proposition B.1, with the lemmas and propositions of Sections 2 to 5. The main result: every left reversible semigroup of nonexpansive maps of a nonempty weakly compact convex set whose closed real span has the Radon–Nikodým property has a common fixed point.

No result of another author is assumed. The facts from the theory of Banach spaces that the paper cites and Mathlib does not have are proved here too, for example that dentability and the Radon–Nikodým property are equivalent.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 17 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 48 distinct declarations across 48 mapped rows (5 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 17 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
