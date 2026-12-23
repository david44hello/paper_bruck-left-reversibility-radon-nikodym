# Bruck's (1974) Common Fixed Point Problem Solved in Reflexive Banach Spaces

Lean 4 proofs of all theorems of the paper with this title by Dave Goel (version 2, [doi:10.5281/zenodo.25548482](https://doi.org/10.5281/zenodo.25548482)). No result of another author is assumed.

In 1974 Bruck asked whether his common fixed point theorem for commuting nonexpansive maps extends to left reversible semigroups, in which any two principal right ideals meet. The paper proves that it does on every nonempty weakly compact convex set $`C`$ whose closed real span has the Radon–Nikodým property, in particular on every nonempty bounded closed convex subset of a reflexive space. The maps need not be affine or weakly continuous.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and seventeen theorems. It imports Mathlib only. The library in `lean/BruckLeftReversible/` proves the theorems, and `lean/RegistrySolution.lean` collects them. In items 1 to 5, $`C`$ is a nonempty weakly compact convex set in a real or complex Banach space, and its closed real span has the Radon–Nikodým property.

1. **Theorem 1.1, the main theorem.** Every action of a left reversible semigroup on $`C`$ by nonexpansive maps has a common fixed point. Some nonexpansive retraction of $`C`$ onto the common fixed points maps every closed convex invariant subset of $`C`$ into itself. The same holds for actions on a nonempty nonexpansive retract of $`C`$ (`thm_1_1`). All this applies to every nonempty bounded closed convex subset of a reflexive space (`thm_1_1_reflexive`).
2. **The condition on the space.** For the closed real span $`Z`$ of a nonempty weakly compact convex set $`C`$, the Radon–Nikodým property, dentability, and derivatives of the Lipschitz curves in $`C`$ on sets of positive measure are equivalent, and reflexivity of $`Z`$ implies them (`sec1_conditions`).
3. **Theorem 1.2, groups.** Every group, amenable or not, that acts on $`C`$ or on a nonempty nonexpansive retract of $`C`$ by nonexpansive maps has a common fixed point, with a retraction as in item 1. If the identity acts as the identity map, all maps are surjective isometries (`thm_1_2`).
4. **Theorem 1.3, directed families.** A nonempty downward directed family of nonempty nonexpansive retracts of $`C`$ has a nonempty intersection, which is a nonexpansive retract of $`C`$ (`thm_1_3`).
5. **Theorem 1.4, retractions with $`Q T_s = T_s Q = Q`$.** For actions of a left reversible semigroup on $`C`$ by nonexpansive maps they exist if the semigroup also has a right invariant mean (`thm_1_4_2`), as every amenable group and every commutative semigroup has (`thm_1_4_2_examples`). An action of a semigroup with two elements shows that they need not exist without one (`thm_1_4_1`).
6. **Theorem 1.5, counterexamples** without left reversibility (`thm_1_5_1`), without weak compactness (`thm_1_5_2`), and without the Radon–Nikodým property, by Alspach's map on $`L^1[0,1]`$ (`thm_1_5_3`). A topological form of left reversibility is not enough (`thm_1_5_4`).
7. **Corollary 1.6.** Let $`C`$ be a nonempty bounded closed convex subset of a reflexive space, or a nonempty weakly compact convex subset of a separable dual space, of $`\ell^1(\Gamma)`$, or of a space with a countable unconditional Schauder basis and no copy of $`c_0`$. Then every action of a left reversible semigroup by nonexpansive maps on a nonempty closed convex subset of $`C`$ has a common fixed point (`cor_1_6`).
8. **Theorem 7.3, the curve.** In any normed space, an action of a left reversible semigroup by nonexpansive maps on a nonempty weakly compact convex set without a common fixed point gives a 1-Lipschitz curve in the set that is differentiable almost nowhere, for minimal invariant sets (`thm_7_3`) and for all such sets (`thm_7_3_abstract`). In a Banach space it also gives a Lipschitz curve in the set without a derivative at any point of $`[0,1)`$ (`sec7_nowhere`).
9. **Proposition B.1.** Let $`C`$ be a nonempty bounded closed convex subset of a real Banach space. If the space or the closed span of $`C`$ has the Radon–Nikodým property, every Lipschitz curve in $`C`$ is differentiable almost everywhere. If the closed span does not have it, some Lipschitz curve in $`C`$ has no derivative at any point of $`[0,1)`$ (`prop_B_1`).

The library also proves the results of other authors that the proofs need and that Mathlib does not have, among them the Davis–Phelps theorem and the Radon–Nikodým property of separable dual spaces.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they take another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
