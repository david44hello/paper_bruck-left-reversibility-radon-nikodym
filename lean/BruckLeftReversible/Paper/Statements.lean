-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import BruckLeftReversible.Proofs.Anchor
public import BruckLeftReversible.Proofs.Adaptive
public import BruckLeftReversible.Proofs.Terminal
public import BruckLeftReversible.Proofs.Simplex
public import BruckLeftReversible.Proofs.Shift
public import BruckLeftReversible.Proofs.Scalars
public import BruckLeftReversible.Proofs.Rotations
public import BruckLeftReversible.Proofs.Retraction
public import BruckLeftReversible.Proofs.Reductions
public import BruckLeftReversible.Proofs.Radius
public import BruckLeftReversible.Proofs.Examples
public import BruckLeftReversible.Proofs.Detector
public import BruckLeftReversible.Proofs.Algebra
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Statements of the paper

One theorem per formalized claim, named by the paper's numbering.

Theorem 1.1 (common fixed points of algebraically left reversible semigroups under the
alternative hypotheses (a)–(d)) rests on Sections 3–7: minimal invariant sets, an ultrafilter on
finite labelled trees, finite switching, and four closing arguments through reflexivity,
dentability, the Radon–Nikodým property and almost-everywhere differentiability of Lipschitz
curves. It is not formalized; nor are the results deduced from it (Theorems 1.2 and 1.3 in their
fixed-point conclusions, Theorem 1.4(2), Corollaries 1.6–1.7). Theorem 7.3, the Lipschitz-curve
obstruction used for hypothesis (d), is an independent input to Theorem 1.1 and is not formalized
either.

Formalized here:
* Section 1 and Lemma 2.2: the algebra of left reversibility (commutative semigroups, left amenable
  semigroups and groups; the adjoined identity; tails).
* Lemma 2.1: restriction of scalars from complex to real duals, weak topologies, slices.
* Theorem 1.2: the isometry clauses for group actions.
* Section 9 and Section 8: the reductions behind Theorems 1.3 and 1.1(3), and the Section 8
  implication: if each nonempty invariant closed convex subset contains a common fixed point (an
  explicit hypothesis), then there is an invariant-subset-preserving nonexpansive retraction onto
  the common fixed points.
* Theorem 1.4(1); Theorem 1.5(1) and (4); Theorem 1.5(2) for the simplex, the shift and the failure
  of weak compactness (not the separable-dual clause or properties (b) and (c) of `ℓ¹(ℕ)`); and the
  pointwise identities of Theorem 1.5(3).
* Sections 3, 4 and 5 of the proof of Theorem 1.1, in their own context (a minimal invariant set
  of Chebyshev radius 1): Proposition 3.1, Lemma 3.2, Lemma 4.1, Propositions 4.2 and 4.3, and
  Proposition 5.1.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

/-- Section 1, after (1.3): every commutative semigroup is algebraically left reversible. -/
theorem sec1_comm_left_reversible (S : Type*) [CommSemigroup S] : IsLeftReversible S :=
  sec1_comm_left_reversible_proof S

/-- Section 1, after (1.3): every discrete left amenable semigroup (one with a left invariant mean
on `ℓ^∞(S)`) is algebraically left reversible. -/
theorem sec1_left_amenable_left_reversible (S : Type*) [Semigroup S]
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsLeftInvariantMean S m) : IsLeftReversible S :=
  sec1_left_amenable_left_reversible_proof S m hm

/-- Section 1, after (1.3), and the proof of Theorem 1.2: in every group `aG = G` for every `a`,
so every group is algebraically left reversible. -/
theorem sec1_group_left_reversible (G : Type*) [Group G] :
    (∀ a : G, Set.range (fun x => a * x) = Set.univ) ∧ IsLeftReversible G :=
  sec1_group_left_reversible_proof G

/-- Lemma 2.2(1): adjoining an identity acting as `id` keeps algebraic left reversibility and
the nonexpansive representation, and changes neither the common fixed points nor the invariant
subsets. -/
theorem lemma_2_2_1 {S X : Type*} [Semigroup S] [PseudoMetricSpace X] (C : Set X)
    (T : S → X → X) (hS : IsLeftReversible S) (hT : IsNonexpRep C T) :
    IsLeftReversible (WithOne S) ∧ IsNonexpRep C (extendOne T) ∧
      FixSet C (extendOne T) = FixSet C T ∧
      ∀ M : Set X, IsInvariant M (extendOne T) ↔ IsInvariant M T :=
  lemma_2_2_1_proof C T hS hT

/-- Lemma 2.2(2): in an algebraically left reversible monoid, every finite intersection of tails
`a S` contains a tail. -/
theorem lemma_2_2_2 {M : Type*} [Monoid M] (hM : IsLeftReversible M) (l : List M) :
    ∃ c : M, ∀ a ∈ l, Set.range (fun r => c * r) ⊆ Set.range (fun r => a * r) :=
  lemma_2_2_2_proof hM l

/-- Lemma 2.2(3): for every `p` and every tail `a S` some tail `b S` satisfies `p t ∈ a S` for all
`t ∈ b S`; and `{p t : t ∈ b S} = p b S`. -/
theorem lemma_2_2_3 {M : Type*} [Monoid M] (hM : IsLeftReversible M) :
    (∀ p a : M, ∃ b : M, ∀ t ∈ Set.range (fun r => b * r), p * t ∈ Set.range (fun r => a * r)) ∧
      ∀ p b : M, (fun t => p * t) '' Set.range (fun r => b * r) =
        Set.range (fun r => (p * b) * r) :=
  lemma_2_2_3_proof hM

/-- Lemma 2.1(1): `φ ↦ Re φ` is an isometric real-linear isomorphism from the complex dual onto
the real dual. -/
theorem lemma_2_1_1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ∃ e : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℝ X,
      ∀ (φ : StrongDual ℂ X) (x : X), e φ x = (φ x).re :=
  lemma_2_1_1_proof X

/-- Lemma 2.1(2), the weak topology: the weak topologies of `X` over `ℂ` and over `ℝ` coincide
(the identity is continuous both ways), so weak compactness is the same over `ℂ` and over `ℝ`. -/
theorem lemma_2_1_2_weak (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Continuous (fun y : WeakSpace ℂ X => toWeakSpace ℝ X ((toWeakSpace ℂ X).symm y)) ∧
      Continuous (fun y : WeakSpace ℝ X => toWeakSpace ℂ X ((toWeakSpace ℝ X).symm y)) ∧
      ∀ C : Set X, IsCompact (toWeakSpace ℂ X '' C) ↔ IsCompact (toWeakSpace ℝ X '' C) :=
  lemma_2_1_2_weak_proof X

/-- Lemma 2.1(3): a bounded set has a (nonempty) complex slice `{x ∈ B : Re φ x > a}` of diameter
below `ε` if and only if it has a (nonempty) real slice `{x ∈ B : f x > a}` of diameter below
`ε`. -/
theorem lemma_2_1_3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (B : Set X)
    (hB : Bornology.IsBounded B) (ε : ℝ) :
    (∃ (φ : StrongDual ℂ X) (a : ℝ), {x | x ∈ B ∧ a < (φ x).re}.Nonempty ∧
        Metric.diam {x | x ∈ B ∧ a < (φ x).re} < ε) ↔
      (∃ (f : StrongDual ℝ X) (a : ℝ), {x | x ∈ B ∧ a < f x}.Nonempty ∧
        Metric.diam {x | x ∈ B ∧ a < f x} < ε) :=
  lemma_2_1_3_proof X B hB ε

/-- Theorem 1.2, the isometry clauses: for a nonexpansive representation of a group `G` on `D`,
if the identity acts as `id` then each `T g` is a surjective isometry of `D`; in general `T 1` is a
nonexpansive retraction of `D` onto `D₀ = T 1 (D)`, and each `T g` restricts to a surjective
isometry of `D₀`. -/
theorem thm_1_2_isometries {G X : Type*} [Group G] [PseudoMetricSpace X] (D : Set X)
    (T : G → X → X) (hT : IsNonexpRep D T) :
    ((∀ x ∈ D, T 1 x = x) → ∀ g : G,
        (∀ x ∈ D, ∀ y ∈ D, dist (T g x) (T g y) = dist x y) ∧ Set.SurjOn (T g) D D) ∧
      IsNonexpRetraction D (T 1 '' D) (T 1) ∧
      ∀ g : G, Set.MapsTo (T g) (T 1 '' D) (T 1 '' D) ∧
        (∀ x ∈ T 1 '' D, ∀ y ∈ T 1 '' D, dist (T g x) (T g y) = dist x y) ∧
        Set.SurjOn (T g) (T 1 '' D) (T 1 '' D) :=
  thm_1_2_isometries_proof D T hT

/-- Theorem 1.3, the reduction in its proof (Section 9): for a downward-directed family of
nonempty nonexpansive retracts `F i` of `C` with chosen nonexpansive retractions `ρ i : C → F i`,
the semigroup `S` of self-maps of `C` generated by the `ρ i` under composition is algebraically
left reversible and nonexpansive; its common fixed points are the points of `⋂ F i`; and a subset
of `C` is `S`-invariant if and only if it is invariant under every `ρ i`. -/
theorem thm_1_3_reduction {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι] (C : Set X)
    (F : ι → Set X) (hFC : ∀ i, F i ⊆ C) (hFne : ∀ i, (F i).Nonempty)
    (hdir : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (ρ : ι → Function.End C)
    (hρ : ∀ i, LipschitzWith 1 (ρ i : C → C) ∧ (∀ x : C, ((ρ i : C → C) x : X) ∈ F i) ∧
      ∀ x : C, (x : X) ∈ F i → (ρ i : C → C) x = x) :
    IsLeftReversible (Subsemigroup.closure (Set.range ρ)) ∧
      (∀ w ∈ Subsemigroup.closure (Set.range ρ), LipschitzWith 1 (w : C → C)) ∧
      (∀ x : C, (∀ w ∈ Subsemigroup.closure (Set.range ρ), (w : C → C) x = x) ↔
        (x : X) ∈ ⋂ i, F i) ∧
      ∀ M : Set C, (∀ w ∈ Subsemigroup.closure (Set.range ρ), Set.MapsTo (w : C → C) M M) ↔
        ∀ i, Set.MapsTo (ρ i : C → C) M M :=
  thm_1_3_reduction_proof C F hFC hFne hdir ρ hρ

/-- Theorem 1.1(3), the reduction in its proof (Section 8): for a nonexpansive retraction `R` of
`C` onto `D` and a nonexpansive representation `T` of a nonempty `S` on `D`, the maps
`x ↦ T s (R x)` form a nonexpansive representation of `S` on `C` with the same common fixed points;
`D = {x ∈ C : R x = x}`; and every `S`-invariant subset of `D` is invariant under the new maps. -/
theorem sec8_retract_domain {S X : Type*} [Mul S] [Nonempty S] [PseudoMetricSpace X]
    (C D : Set X) (hDC : D ⊆ C) (R : X → X) (hR : IsNonexpRetraction C D R) (T : S → X → X)
    (hT : IsNonexpRep D T) :
    IsNonexpRep C (fun s x => T s (R x)) ∧ FixSet C (fun s x => T s (R x)) = FixSet D T ∧
      D = {x | x ∈ C ∧ R x = x} ∧
      ∀ M ⊆ D, IsInvariant M T → IsInvariant M (fun s x => T s (R x)) :=
  sec8_retract_domain_proof C D hDC R hR T hT

/-- Section 8, the deduction in the proof of Theorem 1.1(2): on a nonempty convex weakly compact
subset `C` of a real normed space, if every nonempty closed convex subset of `C` invariant under a
family of nonexpansive self-maps `T s` contains a common fixed point, then there is a nonexpansive
retraction `P` of `C` onto the common fixed-point set with `P(M) ⊆ M` for every closed convex
invariant subset `M ⊆ C`. (The hypothesis is what Theorem 1.1(1) supplies; it is not proved
here.) -/
theorem sec8_retraction {S X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X)
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCw : IsCompact (toWeakSpace ℝ X '' C))
    (T : S → X → X) (hT : ∀ s, NonexpansiveOn C (T s))
    (hfix : ∀ M ⊆ C, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T →
      ∃ x ∈ M, ∀ s, T s x = x) :
    ∃ P : X → X, IsNonexpRetraction C (FixSet C T) P ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → Set.MapsTo P M M :=
  sec8_retraction_proof C hCne hCconv hCw T hT hfix

/-- Theorem 1.4(1): the right-zero semigroup `S_r = {s₁, s₂}` is algebraically left reversible
and has no right invariant mean; on `C = [0,1]²` with the sup norm, `R₁(x,y) = (x,0)` and
`R₂(x,y) = (max(x,y),0)` are nonexpansive retractions onto `F = [0,1] × {0}` and form a
nonexpansive representation of `S_r` with `Fix(S_r) = F`; and no map `P` of `C` into `F` that fixes
`F` satisfies `P R₁ = P R₂` on `C`. -/
theorem thm_1_4_1 :
    IsLeftReversible RightZero2 ∧ (¬ ∃ m, IsRightInvariantMean RightZero2 m) ∧
      IsNonexpRep (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (fun s : RightZero2 => if s = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
          else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) ∧
      IsNonexpRetraction (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0})
        (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) ∧
      IsNonexpRetraction (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0})
        (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ))) ∧
      FixSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
          (fun s : RightZero2 => if s = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
            else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) =
        Set.Icc (0 : ℝ) 1 ×ˢ {0} ∧
      ¬ ∃ P : ℝ × ℝ → ℝ × ℝ,
        Set.MapsTo P (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0}) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ), P x = x) ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, P (x.1, 0) = P (max x.1 x.2, 0) :=
  thm_1_4_1_proof

/-- Theorem 1.5(1): the left-zero semigroup `S₀` is right reversible and right amenable but not
algebraically left reversible; every semigroup with a surjective homomorphism onto `S₀` has a
weakly continuous affine nonexpansive representation on `[0,1]` with no common fixed point; every
free semigroup on at least two generators maps onto `S₀`; and a free monoid on at least two
generators has such a representation with the identity acting as `id`. -/
theorem thm_1_5_1 :
    (IsRightReversible LeftZero2 ∧ (∃ m, IsRightInvariantMean LeftZero2 m) ∧
        ¬ IsLeftReversible LeftZero2) ∧
      (∀ (S : Type*) [Semigroup S] (π : S →ₙ* LeftZero2), Function.Surjective π →
        ∃ T : S → ℝ → ℝ, IsNonexpRep (Set.Icc 0 1) T ∧ (∀ s, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T s) ∧
          (∀ s, Continuous (fun y : WeakSpace ℝ ℝ => toWeakSpace ℝ ℝ (T s ((toWeakSpace ℝ ℝ).symm y)))) ∧
          FixSet (Set.Icc 0 1) T = ∅) ∧
      (∀ (α : Type*) [Nontrivial α], ∃ π : FreeSemigroup α →ₙ* LeftZero2, Function.Surjective π) ∧
      (∀ (α : Type*) [Nontrivial α], ∃ T : FreeMonoid α → ℝ → ℝ, IsNonexpRep (Set.Icc 0 1) T ∧
        T 1 = id ∧ (∀ w, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T w) ∧ FixSet (Set.Icc 0 1) T = ∅) :=
  thm_1_5_1_proof

/-- Theorem 1.5(2), the shift: the positive probability simplex `C` of `ℓ¹(ℕ)` is nonempty,
norm-closed, bounded and convex, and the right shift `(x₁, x₂, …) ↦ (0, x₁, x₂, …)` is a linear
(hence affine) isometry mapping `C` into `C` with no fixed point in `C`. -/
theorem thm_1_5_2_shift :
    l1Simplex.Nonempty ∧ IsClosed l1Simplex ∧ Bornology.IsBounded l1Simplex ∧
      Convex ℝ l1Simplex ∧
      ∃ T : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1,
        (∀ x, T x 0 = 0) ∧ (∀ x n, T x (n + 1) = x n) ∧ Set.MapsTo T l1Simplex l1Simplex ∧
          Isometry T ∧ ∀ x ∈ l1Simplex, T x ≠ x :=
  thm_1_5_2_shift_proof

/-- Theorem 1.5(2), weak compactness: the positive probability simplex of `ℓ¹(ℕ)` is not weakly
compact. -/
theorem thm_1_5_2_not_weakly_compact :
    ¬ IsCompact (toWeakSpace ℝ (lp (fun _ : ℕ => ℝ) 1) '' l1Simplex) :=
  thm_1_5_2_not_weakly_compact_proof

/-- Theorem 1.5(3), the pointwise identities behind Alspach's map: `φ₁(u) = min(2, 2u)` and
`φ₂(u) = max(0, 2u - 2)` map `[0,2]` into `[0,2]`, are nondecreasing there, satisfy
`φ₁ + φ₂ = 2u` and `|φ₁ u - φ₁ v| + |φ₂ u - φ₂ v| = 2|u - v|`, and
`(φ₁(u)² + φ₂(u)²)/2 - u²` equals `u²` on `[0,1]`, `(2-u)²` on `[1,2]`, and is positive on
`(0,2)`. -/
theorem thm_1_5_3_pointwise :
    Set.MapsTo (fun u : ℝ => min 2 (2 * u)) (Set.Icc 0 2) (Set.Icc 0 2) ∧
      Set.MapsTo (fun u : ℝ => max 0 (2 * u - 2)) (Set.Icc 0 2) (Set.Icc 0 2) ∧
      MonotoneOn (fun u : ℝ => min 2 (2 * u)) (Set.Icc 0 2) ∧
      MonotoneOn (fun u : ℝ => max 0 (2 * u - 2)) (Set.Icc 0 2) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 2, min 2 (2 * u) + max 0 (2 * u - 2) = 2 * u) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 2, ∀ v ∈ Set.Icc (0 : ℝ) 2,
        |min 2 (2 * u) - min 2 (2 * v)| + |max 0 (2 * u - 2) - max 0 (2 * v - 2)| =
          2 * |u - v|) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = u ^ 2) ∧
      (∀ u ∈ Set.Icc (1 : ℝ) 2,
        ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = (2 - u) ^ 2) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 2, 0 < ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2) :=
  thm_1_5_3_pointwise_proof

/-- Theorem 1.5(4): `A` and `B` of (1.5) lie in `SO(3)`; in the semigroup `S` they generate,
`A S ∩ B S = ∅`; every principal right ideal `s S` is dense in `S`, so every nonempty right ideal
of `S` that is closed in `S` equals `S`; and `S` has an affine nonexpansive representation on
`[0,1]` with no common fixed point. -/
theorem thm_1_5_4 :
    rotA ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ rotB ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Disjoint ((fun t => rotA * t) '' (Subsemigroup.closure {rotA, rotB} : Set _))
        ((fun t => rotB * t) '' (Subsemigroup.closure {rotA, rotB} : Set _)) ∧
      (∀ s ∈ Subsemigroup.closure {rotA, rotB},
        (Subsemigroup.closure {rotA, rotB} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆
          closure ((fun t => s * t) '' (Subsemigroup.closure {rotA, rotB} : Set _))) ∧
      (∀ I : Set (Matrix (Fin 3) (Fin 3) ℝ), I ⊆ Subsemigroup.closure {rotA, rotB} → I.Nonempty →
        (∀ i ∈ I, ∀ t ∈ Subsemigroup.closure {rotA, rotB}, i * t ∈ I) →
        (Subsemigroup.closure {rotA, rotB} : Set _) ∩ closure I ⊆ I →
        I = Subsemigroup.closure {rotA, rotB}) ∧
      ∃ T : Subsemigroup.closure ({rotA, rotB} : Set (Matrix (Fin 3) (Fin 3) ℝ)) → ℝ → ℝ,
        IsNonexpRep (Set.Icc 0 1) T ∧ (∀ s, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T s) ∧
          FixSet (Set.Icc 0 1) T = ∅ :=
  thm_1_5_4_proof

/-- Proposition 3.1: for an inclusion-minimal nonempty closed convex invariant set `K` (weakly compact,
convex) of a nonexpansive representation of a left reversible monoid, with Chebyshev radius
`inf_y sup_z ‖y - z‖ = 1`, every prefix-decreasing family `D` of nonempty subsets of `K` has
variable-input asymptotic radius `R_D(y) = inf_a sup_{u ∈ aS, z ∈ D_u} ‖T_u z - y‖ = 1` at every
`y ∈ K`. -/
theorem prop_3_1 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u) :
    ∀ y ∈ K, IsGLB {r : ℝ | ∃ a : S, ∀ t : S, ∀ z ∈ D (a * t), ‖T (a * t) z - y‖ ≤ r} 1 :=
  prop_3_1_proof hS K hne hcv hw T hT hmin hr D hd hs hdec

/-- Lemma 3.2(1): uniform tail upper bound on a nonempty compact `E ⊆ K`. -/
theorem lemma_3_2_1 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (E : Set X) (he : E ⊆ K) (hen : E.Nonempty) (hek : IsCompact E)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : S, ∀ t : S, ∀ z ∈ K, ∀ y ∈ E, ‖T (a * t) z - y‖ ≤ 1 + δ :=
  lemma_3_2_1_proof hS K hne hcv hw T hT hmin hr E he hen hek δ hδ

/-- Lemma 3.2(2): the barycenter detector — a unit functional norming `x - ȳ` (`ȳ` the barycenter of
a finite `δ/2`-net of `E`) satisfies `f(x - y) ≥ 1 - δ` on `E`. -/
theorem lemma_3_2_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Set X) (δ : ℝ) (hδ : 0 < δ) (N : Finset X) (hn : N.Nonempty)
    (hnet : ∀ y ∈ E, ∃ z ∈ N, ‖z - y‖ ≤ δ / 2)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε < min 1 (δ / (4 * (N.card : ℝ))))
    (x : X) (hfar : 1 - ε ≤ ‖x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z‖)
    (hnear : ∀ z ∈ N, ‖x - z‖ ≤ 1 + ε)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ = 1)
    (hnorm : f (x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z) = ‖x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z‖) :
    ∀ y ∈ E, 1 - δ ≤ f (x - y) :=
  lemma_3_2_2_proof E δ hδ N hn hnet ε hε hsmall x hfar hnear f hf hnorm

/-- Lemma 3.2(3): existence of far transported outputs. -/
theorem lemma_3_2_3 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (E : Set X) (he : E ⊆ K) (hen : E.Nonempty) (hek : IsCompact E)
    (δ : ℝ) (hδ : 0 < δ) (p b : S) :
    ∃ t ∈ Set.range (b * ·), ∃ z ∈ D (p * t), ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧
      ∀ y ∈ E, 1 - δ ≤ f (T (p * t) z - y) ∧ 1 - δ ≤ ‖T (p * t) z - y‖ :=
  lemma_3_2_3_proof hS K hne hcv hw T hT hmin hr D hd hs hdec E he hen hek δ hδ p b

/-- Lemma 4.1: for a prefix-decreasing family `D` of nonempty closed convex subsets of `K`,
(1) `B_p(D)` is nonempty and weakly closed and `F(D)_p = clco(B_p(D))` is a nonempty closed
convex subset of `K`; (2) `B_{qp}(D) ⊆ B_p(D)` and `F(D)_{qp} ⊆ F(D)_p`; (3) `F` is monotone. -/
theorem lemma_4_1 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (_hclosed : ∀ u, IsClosed (D u)) (_hconv : ∀ u, Convex ℝ (D u)) :
    let B := fun D : S → Set X => (fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})})
    let F := fun (D : S → Set X) (p : S) => closedConvexHull ℝ (B D p)
    (∀ p, (B D p).Nonempty ∧ IsClosed (toWeakSpace ℝ X '' B D p) ∧
      (F D p).Nonempty ∧ IsClosed (F D p) ∧ Convex ℝ (F D p) ∧ F D p ⊆ K) ∧
    (∀ q p, B D (q * p) ⊆ B D p ∧ F D (q * p) ⊆ F D p) ∧
    (∀ D' : S → Set X, (∀ u, D u ⊆ D' u) → ∀ p, F D p ⊆ F D' p) :=
  lemma_4_1_proof hS K hne hcv hw T hT hmin hr D hd hs hdec _hclosed _hconv

/-- Proposition 4.2: there is a prefix-decreasing family `D` of nonempty subsets of `K` with
`D_p = F(D)_p = clco(B_p(D))` for every `p`. -/
theorem prop_4_2 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1) :
    ∃ D : S → Set X, (∀ u, (D u).Nonempty) ∧ (∀ u, D u ⊆ K) ∧
      (∀ p u, D (p * u) ⊆ D u) ∧
      ∀ p, D p = closedConvexHull ℝ ((fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})}) p) :=
  prop_4_2_proof hS K hne hcv hw T hT hmin hr

/-- Proposition 4.3: adaptive finite selection — for `x ∈ clco(B_p(D))`, `τ > 0` and any rule
assigning to the earlier pairs a tail `c S`, a nonempty compact `E ⊆ K` and a tolerance `δ > 0`,
there are finitely many pairs `(t_n, z_n)`, `t_n ∈ c_n S`, `z_n ∈ D_{p t_n}`, unit functionals
detecting `E_n`, and convex weights whose combination of the outputs `T_{t_n} z_n` lies within
`τ` of `x`. -/
theorem prop_4_3 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (p : S) (x : X) (hx : x ∈ closedConvexHull ℝ ((fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})}) p))
    (c : List (S × X) → S) (E : List (S × X) → Set X) (δ : List (S × X) → ℝ)
    (he : ∀ L, E L ⊆ K) (hen : ∀ L, (E L).Nonempty)
    (hek : ∀ L, IsCompact (E L)) (hδ : ∀ L, 0 < δ L) (τ : ℝ) (hτ : 0 < τ) :
    ∃ L : List (S × X), L ≠ [] ∧
      (∀ P t z Q, L = P ++ (t, z) :: Q →
        t ∈ Set.range (c P * ·) ∧ z ∈ D (p * t) ∧
        ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ E P, 1 - δ P ≤ f (T (p * t) z - y)) ∧
      ∃ α : Fin L.length → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
        ‖(∑ i, α i • T (L.get i).1 (L.get i).2) - x‖ ≤ τ :=
  prop_4_3_proof hS K hne hcv hw T hT hmin hr D hd hs hdec p x hx c E δ he hen hek hδ τ hτ

/-- Proposition 5.1: an ultrafilter on the assignments `Ω = K^{Σ^{<ω}}`, `Σ = S × ℕ_{>0}`, containing
the exact-lift sets (1), the range sets (2), and the ball sets (3). -/
theorem prop_5_1 {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1) :
    ∃ U : Ultrafilter (List (S × ℕ+) → K),
      (∀ w t m, {b | (b w : X) = T t (b (w ++ [(t, m)]))} ∈ U) ∧
      (∀ w a, {b | (b w : X) ∈ T a '' K} ∈ U) ∧
      (∀ w, ∀ y ∈ K, ∀ δ : ℝ, 0 < δ → {b | ‖(b w : X) - y‖ ≤ 1 + δ} ∈ U) :=
  prop_5_1_proof hS K hne hcv hw T hT hmin hr

end BruckLeftReversible
