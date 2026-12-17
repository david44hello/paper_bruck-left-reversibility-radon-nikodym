# Lean proofs: steps of the proof of common fixed points for left reversible semigroups of nonexpansive maps

This folder proves in Lean 4 steps of the paper's proofs that Lean's mathematical library (Mathlib) can state: the algebra of left reversibility (Section 1, Lemma 2.2), the restriction of scalars of Lemma 2.1, the isometry clauses of Theorem 1.2, the reductions in the proofs of Theorems 1.1(3) and 1.3, the Section 8 step from common fixed points in invariant subsets to an invariant-subset-preserving nonexpansive retraction, Propositions 3.1, 4.2, 4.3 and 5.1 with Lemmas 3.2 and 4.1 of the proof of Theorem 1.1 in their own context, Theorem 1.4(1), Theorem 1.5(1) and (4), the simplex and shift of Theorem 1.5(2), and the scalar identities behind Alspach's map in Theorem 1.5(3). The paper's main result, Theorem 1.1, is not formalized: its proof closes through reflexivity, dentability and the Radon–Nikodým property, which Mathlib does not have. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full; no theorem takes a cited result as given, and the Lean files contain no axioms of their own.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 27 mapped rows (16 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
