# Audit notes

Notes for readers of [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The map's line numbers refer to the paper's TeX source of version 1.02.

## Status words

- `PROVED`: proved in Lean from the three standard axioms alone, with only the hypotheses stated in the theorem.
- `NOT-FORMALIZED`: outside the formalization, for the reason given in the map.

## Rows that need a remark

- `prop_3_1`, `lemma_3_2_1`, `lemma_3_2_3`, `lemma_4_1`, `prop_4_2`, `prop_4_3` and `prop_5_1` are steps inside the paper's proof of Theorem 1.1 by contradiction. Their hypotheses are the paper's own: `K` is an inclusion-minimal nonempty closed convex invariant set, weakly compact, of Chebyshev radius `1` after rescaling. Such a set has no common fixed point in `K` (a minimal set containing a fixed point is that single point), so the hypotheses can hold only outside the paper's conditions (a)–(d), for example for the iterates of Alspach's map of Theorem 1.5(3) restricted to a minimal invariant set and rescaled. No condition (a)–(d) is a hypothesis of these rows. They are the paper's propositions in their own context; they do not prove Theorem 1.1.
- `lemma_3_2_2` holds for every point `x` and every finite set `N` with the net property; it does not need `K`, or `N ⊆ E`.
- `prop_4_2` proves the existence of a fixed anchor family `D_p = clco(B_p(D))`, as printed. The heading's word "inclusion-minimal" names how the proof finds the family; minimality among families is not part of the statement.
- `prop_4_3` takes any `x` in `clco(B_p(D))`, which is `D_p` for the family of Proposition 4.2. The adaptive rule is any function of the earlier pairs. The final sentence of Proposition 4.3 (discarding zero weights keeps the properties, with the original histories) is immediate from the row and is not a separate row.
- `sec8_retraction` is an implication. Its hypothesis, that every nonempty closed convex invariant subset of `C` contains a common fixed point, is what Theorem 1.1(1) supplies in the paper; Theorem 1.1(1) is not formalized, so Theorem 1.1(2) is not proved here.
- `sec8_retract_domain`, `thm_1_3_reduction` and `thm_1_2_isometries` are the elementary reductions in the proofs of Theorems 1.1(3), 1.3 and 1.2. The fixed-point conclusions of those theorems use Theorem 1.1 and are not formalized.
- `lemma_2_1_3` reads slices as nonempty slices, as in the definition of dentability; for the empty slice both sides would hold trivially.
- Means are linear functionals on `ℓ^∞(S)`, Lean's `lp (fun _ : S => ℝ) ⊤`, nonnegative on nonnegative functions and equal to `1` at the constant function `1`.
- `thm_1_4_1` covers arbitrary retractions: no map of `C` into `[0,1] × {0}` that fixes `[0,1] × {0}`, nonexpansive or not, satisfies `P R₁ = P R₂` on `C`.
- `thm_1_5_1`: "weakly continuous" is continuity for Lean's weak topology `WeakSpace ℝ ℝ` on both sides.
- `thm_1_5_2_shift` and `thm_1_5_2_not_weakly_compact` cover the simplex, the shift and the failure of weak compactness. The clause that `ℓ¹(ℕ)` is a separable dual space with properties (b) and (c) is not formalized.
- `thm_1_5_3_pointwise` proves the pointwise identities on which the text's verification of Alspach's map rests; the statements about the set `C ⊆ L¹[0,1]` and the map itself are not formalized.

## Route differences

See [WHAT_TO_READ.md](WHAT_TO_READ.md), section "Where Lean takes another route".

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
