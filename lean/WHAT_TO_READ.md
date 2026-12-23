# What to read

## The short way

1. `BruckLeftReversible/Paper/MainTheorems.lean` holds the 17 compared statements.
2. `BruckLeftReversible/Defs.lean` and `BruckLeftReversible/Spaces.lean` hold every definition that these statements use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

`BruckLeftReversible/Paper/Supporting.lean` holds 24 steps of the proofs, with the numbers of the paper. The folders `BruckLeftReversible/Proofs/` and `BruckLeftReversible/Tree/` hold the proofs. All numbers are those of version 2 of the paper.

## What is proved

| Paper | Lean |
| --- | --- |
| Theorem 1.1 (1), (2), (3) | `thm_1_1` |
| Theorem 1.1, bounded closed convex subsets of reflexive spaces | `thm_1_1_reflexive` |
| Section 1.1, conditions (a) to (d) | `sec1_conditions` |
| Theorem 1.2, groups | `thm_1_2` |
| Theorem 1.3, directed families of retracts | `thm_1_3` |
| Theorem 1.4 (1) | `thm_1_4_1` |
| Theorem 1.4 (2), and the semigroups named there | `thm_1_4_2`, `thm_1_4_2_examples` |
| Theorem 1.5 (1), (2), (3), (4) | `thm_1_5_1`, `thm_1_5_2`, `thm_1_5_3`, `thm_1_5_4` |
| Corollary 1.6 | `cor_1_6` |
| Theorem 7.3, and its form in the abstract | `thm_7_3`, `thm_7_3_abstract` |
| Section 7, last remark | `sec7_nowhere` |
| Proposition B.1 (1), (2) | `prop_B_1` |

No theorem has a result of another author as a hypothesis, and none has an open step of the paper as a hypothesis. The library also proves these results, which the paper cites or proves in its appendices:

| Result | Lean |
| --- | --- |
| Theorem 6.1, the switching tree | `exists_switchTree_of_minimal` |
| Davis–Phelps theorem: dentability and the Radon–Nikodým property are equivalent | `hasRNP_of_isDentable`, `HasRNP.isDentable` |
| Separable dual spaces have the Radon–Nikodým property | `hasRNP_of_separable_dual` |
| `ℓ¹(Γ)` has the Radon–Nikodým property, for every set `Γ` | `hasRNP_ellOne` |
| A space with a countable unconditional basis and no copy of `c₀` is a separable dual space, up to a linear homeomorphism | `exists_equiv_dual_of_unconditional` |
| Bounded closed convex subsets of reflexive spaces are weakly compact | `isWeaklyCompact_of_isReflexive` |

Not formalized: the second proofs of Theorem 1.1 (1) in Appendices B.1 to B.3, which the paper does not need, the monoid of positive braids in Section 1, the action of the free group in Appendix C.8, and the discussion in Section 10. Remark 1.7 names special cases of Theorems 1.1 and 1.2 and has no statement of its own. The case of a single map is `single_map_fix`.

## How the statements express the paper

- **Maps.** A map of `C` is a function `X → X` on the whole space, of which only the values on `C` matter. `NonexpansiveOn C T` says that `T` maps `C` into `C` and does not increase distances on `C`. `IsNonexpRep C T` is a nonexpansive representation (1.2). Nothing is said about continuity in the weak topology, affine maps or values outside `C`.
- **Semigroups.** `IsLeftReversible S` is (1.3), for principal right ideals `aS`. A semigroup is a nonempty type with an associative product. No identity is assumed, and if there is one, it need not act as the identity map.
- **Retractions.** `IsNonexpRetraction C F P` says that `P` is nonexpansive on `C`, maps `C` into `F` and fixes every point of `F`. For `F ⊆ C`, which holds in all theorems, this is a nonexpansive retraction of `C` onto `F`. In the theorems that speak of invariant sets, one retraction serves all closed convex invariant sets `M` at the same time.
- **Scalars.** The space `X` is a Banach space over `𝕜`, which is `ℝ` or `ℂ`, and also a real space by restriction of scalars. Weak compactness and reflexivity are over `𝕜`. Convexity, the closed span, slices and derivatives are real, as in the paper.
- **Weak compactness.** `IsWeaklyCompact 𝕜 C` is compactness of `C` in Mathlib's weak topology `WeakSpace 𝕜 X`.
- **The conditions on the space.** `IsReflexive`, `IsDentable`, `HasRNP` and `HasCurveDerivatives` are the conditions (a) to (d) of Section 1.1, as printed. The slices in (b) are nonempty, given by real functionals with a strict inequality, and taken of bounded sets. In (c) the density is Bochner integrable. In (d) the set of positive measure is measurable, and derivatives at 0 and 1 are one-sided.
- **Universes.** `HasRNP.{w}` speaks about the probability spaces in the universe `w`. As a hypothesis the theorems use the lowest universe, which contains `[0,1]`. This is the weakest form. By `sec1_conditions` all these forms are equivalent for the spans in the theorems.
- **Means.** A mean is a linear functional on `ℓ^∞(S)` that is nonnegative on nonnegative functions and has the value 1 at the constant function 1. An amenable group is a group with a left invariant mean.
- **Theorem 1.5 (3).** The elements of `L¹[0,1]` are classes of functions, so the bounds and the formula for Alspach's map hold almost everywhere.
- **Theorem 1.5 (4).** The semigroup is the set of all nonempty words in two matrices, inside the matrices with their usual topology.
- **Corollary 1.6.** The unconditional basis is Mathlib's `UnconditionalSchauderBasis` over a countable index set. `ContainsC0` asks for a bounded linear map from `c₀` into `X` that is bounded below, over the scalars of `X`.
- **Theorem 7.3.** The curve is a function on the real line that is 1-Lipschitz on `[0,1]`. It has no derivative within `[0,1]` at almost every point of `[0,1]`. Completeness of the space is not needed.
- **Equivalence of the two forms.** `thm_7_3_abstract` gives a curve if there is no common fixed point. With `prop_B_1` (1) this is impossible if the closed span has the Radon–Nikodým property, which gives back the fixed points of `thm_1_1`.
- **Values that Lean fills in.** The diameter of an unbounded set, the integral of a function that is not integrable and the sum of a series that does not converge are `0` in Lean. None of these cases occurs in the statements: slices are taken of bounded sets, the density in (c) is integrable, and elements of `L¹` and `ℓ¹` are integrable and summable.

## The structure of the proof

1. A minimal invariant set `K` without a fixed point exists by Zorn's lemma. It is scaled to Chebyshev radius 1 (`Proofs/Core.lean`). Propositions 3.1, 4.2, 4.3 and 5.1 are proved for it (`Proofs/Radius.lean`, `Anchor.lean`, `Adaptive.lean`, `Terminal.lean`).
2. The tree of Theorem 6.1 is built from them (`Tree/`).
3. The curve of Theorem 7.3 is a weak limit of piecewise linear curves through the outputs of the tree (`Proofs/CurveOfTree.lean`).
4. Condition (d) excludes such a curve, which gives the fixed point. The retraction follows from the fixed points in the invariant subsets (`Proofs/Retraction.lean`).
5. The relations between (a), (b), (c) and (d) are in `Proofs/Conditions.lean`, the classes of spaces in `Proofs/SeparableDual.lean`, `EllOne.lean` and `Unconditional.lean`, and the remaining theorems of Section 1 in `Proofs/Consequences.lean`.

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Theorem 6.1.** A node is the list of the child numbers on its path. The children are chosen by recursion along the breadth-first order of all nodes (`Tree/Build.lean`), and separate lemmas say on which nodes each output depends (`Tree/Congr.lean`). Nodes of weight zero are kept. The errors of finitely many conditions are bounded by a product of small numbers instead of a minimum.
- **Theorem 7.3.** That almost every point lies on a good branch follows from the fact that almost every point lies in only finitely many of the bad intervals, whose lengths have a finite sum. The set `K` is rescaled, not the norm.
- **Proposition B.1 (2).** Every point is almost a plain average, with repetitions, of far points. So all intervals of one level have the same length (`Proofs/NowhereCurve.lean`).
- **Conditions (b) and (c).** That (b) implies (c) is proved with averages `ν(E)/μ(E)` on small slices (`Proofs/Rieffel.lean`). That (c) implies (b) follows from Proposition B.1: a space that is not dentable contains a Lipschitz curve without derivatives.
- **Condition (a).** A Lipschitz curve lies in a separable closed subspace, which is reflexive and therefore a separable dual space.
- **Corollary 1.6, `ℓ¹(Γ)`.** The Radon–Nikodým property is proved for every set `Γ` by adding the densities of the coordinates in `L¹`. The Schur property is not used.
- **Corollary 1.6, unconditional bases.** The blocks that span a copy of `c₀` are sums over disjoint finite sets of indices, not over consecutive ones, and norming functionals replace the multipliers.
- **Theorem 1.4 (2), commutative semigroups.** Averages over the powers of finitely many translations are almost invariant, and an ultrafilter limit gives the mean.
- **Theorem 1.5 (3).** The set is the image of a weakly compact set in `L²[0,1]`. For a fixed point `f` the function `d(x) = ∫₀ˣ f - x` satisfies `|d(x)| = |d(y)|/2` for some `y`, so it is zero. This replaces the induction over dyadic intervals.
- **Theorem 1.5 (4).** Density uses an idempotent in the compact closure of a principal right ideal instead of a convergent subsequence of powers.
- **Proposition 3.1.** Every nonempty sublevel set of the asymptotic radius equals `K` by minimality, so no minimizer is needed.
- **Proposition 4.3.** Each target is separated weakly from the hulls of the unsuccessful choices, and a weak cluster point gives the contradiction. This replaces the growing family of norming functionals of the paper.
- **Proposition 5.1.** For each finite set of labels and each depth one assignment satisfies all conditions, and an ultrafilter over these pairs is taken.
- **Section 8.** Zorn's lemma is applied to the maps themselves, ordered by the distances of their values, instead of a quotient.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the 48 declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 17 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 17 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/MainTheorems.lean`, `Defs.lean` and `Spaces.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
