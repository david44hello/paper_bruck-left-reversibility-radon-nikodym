-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
public import BruckLeftReversible.Proofs.Consequences
public import BruckLeftReversible.Proofs.Rotations
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The main theorems

The seventeen compared statements: the theorems of Section 1, Theorem 7.3 and Proposition B.1, numbered
as in version 2 of the paper. Banach spaces are over `𝕜 = ℝ` or `ℂ`; convexity, spans and derivatives
are real, as in the paper. No theorem of another author is assumed.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

universe u v w

section Fixed

variable {𝕜 : Type*} {X : Type u} {S : Type v} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- Theorem 1.1. Let `C` be a nonempty weakly compact convex set in a real or complex Banach space
whose closed real span has the Radon–Nikodým property, and let `S` be a left reversible semigroup.
(The property is asked for probability spaces in the lowest universe only, for instance `[0,1]`. This is
the weakest form of the hypothesis; by `sec1_conditions` it implies the property in every universe.)
(1), (2): if `S` acts on `C` by nonexpansive maps, then it has a common fixed point, and there is a
nonexpansive retraction `P` of `C` onto the common fixed points with `P(M) ⊆ M` for every closed
convex invariant `M ⊆ C`. (3): the same for an action on a nonempty nonexpansive retract `D` of
`C`. -/
theorem thm_1_1 [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) (C : Set X)
    (hne : C.Nonempty) (hw : IsWeaklyCompact 𝕜 C) (hcv : Convex ℝ C)
    (hZ : HasRNP.{0} (closedRealSpan C)) :
    (∀ T : S → X → X, IsNonexpRep C T → (FixSet C T).Nonempty ∧
      ∃ P : X → X, IsNonexpRetraction C (FixSet C T) P ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M) ∧
    ∀ D ⊆ C, D.Nonempty → (∃ R, IsNonexpRetraction C D R) →
      ∀ T : S → X → X, IsNonexpRep D T → (FixSet D T).Nonempty ∧
        ∃ P : X → X, IsNonexpRetraction C (FixSet D T) P ∧
          ∀ M ⊆ D, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M := by
  have hw' := hw.real
  have hd := hZ.hasCurveDerivatives
  exact ⟨fun T hT => retraction_of_curves hS hne hcv hw' hd hT,
    fun D hDC _ hD T hT => retraction_on_retract hS hne hcv hw' hd hDC hD hT⟩

/-- Theorem 1.1, the example in its statement: a nonempty bounded closed convex subset `C` of a
reflexive real or complex Banach space is weakly compact, and (1), (2) and (3) hold on it. -/
theorem thm_1_1_reflexive [Semigroup S] [Nonempty S] (hS : IsLeftReversible S)
    (hX : IsReflexive 𝕜 X) (C : Set X) (hne : C.Nonempty) (hb : Bornology.IsBounded C)
    (hcl : IsClosed C) (hcv : Convex ℝ C) :
    IsWeaklyCompact 𝕜 C ∧
    (∀ T : S → X → X, IsNonexpRep C T → (FixSet C T).Nonempty ∧
      ∃ P : X → X, IsNonexpRetraction C (FixSet C T) P ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M) ∧
    ∀ D ⊆ C, D.Nonempty → (∃ R, IsNonexpRetraction C D R) →
      ∀ T : S → X → X, IsNonexpRep D T → (FixSet D T).Nonempty ∧
        ∃ P : X → X, IsNonexpRetraction C (FixSet D T) P ∧
          ∀ M ⊆ D, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M := by
  have hw := isWeaklyCompact_of_isReflexive hX C hb hcl hcv
  have hd : HasCurveDerivatives C :=
    hasCurveDerivatives_of_ae fun γ ⟨_, hL⟩ _ => hX.real.ae_differentiable hL
  exact ⟨hw, fun T hT => retraction_of_curves hS hne hcv hw.real hd hT,
    fun D hDC _ hD T hT => retraction_on_retract hS hne hcv hw.real hd hDC hD hT⟩

/-- The conditions of Section 1.1 on the closed real span `Z` of a nonempty weakly compact convex
set `C`: (b), (c) and (d) are equivalent, and (a) implies them. -/
theorem sec1_conditions (C : Set X) (hne : C.Nonempty) (hw : IsWeaklyCompact 𝕜 C)
    (hcv : Convex ℝ C) :
    (IsDentable (closedRealSpan C) ↔ HasRNP.{w} (closedRealSpan C)) ∧
      (HasRNP.{w} (closedRealSpan C) ↔ HasCurveDerivatives C) ∧
      (IsReflexive ℝ (closedRealSpan C) → HasRNP.{w} (closedRealSpan C)) := by
  obtain ⟨B, hB⟩ := hw.real.exists_bound
  exact conditions_equiv hne (isBounded_iff_forall_norm_le.mpr ⟨B, hB⟩) hw.real.isClosed hcv

/-- Theorem 1.2. Let `C` be as in Theorem 1.1, `D` a nonempty nonexpansive retract of `C` (for
instance `C` itself), and `G` any group acting on `D` by nonexpansive maps. Then `G` has a common
fixed point in `D`, and there is a nonexpansive retraction of `C` onto the common fixed points that
maps every closed convex invariant subset of `D` into itself. If the identity acts as the identity
map, then each `T g` is a surjective isometry of `D`; in general `T 1` is a nonexpansive retraction
of `D` onto `D₀ = T 1 (D)`, and each `T g` restricts to a surjective isometry of `D₀`. -/
theorem thm_1_2 {G : Type v} [Group G] (C : Set X) (hne : C.Nonempty) (hw : IsWeaklyCompact 𝕜 C)
    (hcv : Convex ℝ C) (hZ : HasRNP.{0} (closedRealSpan C)) (D : Set X) (hDC : D ⊆ C)
    (hDne : D.Nonempty) (hD : ∃ R, IsNonexpRetraction C D R) (T : G → X → X)
    (hT : IsNonexpRep D T) :
    ((FixSet D T).Nonempty ∧ ∃ P : X → X, IsNonexpRetraction C (FixSet D T) P ∧
      ∀ M ⊆ D, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M) ∧
    ((∀ x ∈ D, T 1 x = x) → ∀ g : G,
      (∀ x ∈ D, ∀ y ∈ D, dist (T g x) (T g y) = dist x y) ∧ SurjOn (T g) D D) ∧
    IsNonexpRetraction D (T 1 '' D) (T 1) ∧
    ∀ g : G, MapsTo (T g) (T 1 '' D) (T 1 '' D) ∧
      (∀ x ∈ T 1 '' D, ∀ y ∈ T 1 '' D, dist (T g x) (T g y) = dist x y) ∧
      SurjOn (T g) (T 1 '' D) (T 1 '' D) := by
  have hiso := thm_1_2_isometries_proof D T hT
  exact ⟨retraction_on_retract (sec1_group_left_reversible_proof G).2 hne hcv hw.real
    hZ.hasCurveDerivatives hDC hD hT, hiso.1, hiso.2.1, hiso.2.2⟩

/-- Theorem 1.3. Let `C` be as in Theorem 1.1, and let `F i` be a nonempty family of nonempty
nonexpansive retracts of `C`, directed downward, with chosen nonexpansive retractions `ρ i` of `C`
onto `F i`. Then `⋂ F i` is nonempty, and there is a nonexpansive retraction `P` of `C` onto it
with `P(M) ⊆ M` for every closed convex `M ⊆ C` with `ρ i (M) ⊆ M` for all `i`. -/
theorem thm_1_3 {ι : Type v} [Nonempty ι] (C : Set X) (hne : C.Nonempty)
    (hw : IsWeaklyCompact 𝕜 C) (hcv : Convex ℝ C) (hZ : HasRNP.{0} (closedRealSpan C))
    (F : ι → Set X) (hFC : ∀ i, F i ⊆ C) (hFne : ∀ i, (F i).Nonempty)
    (hdir : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (ρ : ι → X → X)
    (hρ : ∀ i, IsNonexpRetraction C (F i) (ρ i)) :
    (⋂ i, F i).Nonempty ∧ ∃ P : X → X, IsNonexpRetraction C (⋂ i, F i) P ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → (∀ i, MapsTo (ρ i) M M) → MapsTo P M M := by
  exact directed_retracts hne hcv hw.real hZ.hasCurveDerivatives F hFC hFne hdir ρ hρ

/-- Theorem 1.4(2). Let `C`, `S` and the action be as in Theorem 1.1, and let `S` have a right
invariant mean on `ℓ^∞(S)`. Then there is a nonexpansive retraction `Q` of `C` onto the common
fixed points with `Q T_s = T_s Q = Q` on `C` for all `s`, and `Q(M) ⊆ M` for every closed convex
invariant `M ⊆ C`. -/
theorem thm_1_4_2 [Semigroup S] [Nonempty S] (hS : IsLeftReversible S)
    (hm : ∃ m, IsRightInvariantMean S m) (C : Set X) (hne : C.Nonempty)
    (hw : IsWeaklyCompact 𝕜 C) (hcv : Convex ℝ C) (hZ : HasRNP.{0} (closedRealSpan C))
    (T : S → X → X) (hT : IsNonexpRep C T) :
    ∃ Q : X → X, IsNonexpRetraction C (FixSet C T) Q ∧
      (∀ s, ∀ x ∈ C, Q (T s x) = Q x ∧ T s (Q x) = Q x) ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo Q M M := by
  exact ergodic_retraction hS hm hne hcv hw.real hZ.hasCurveDerivatives hT

omit [CompleteSpace X] in
/-- Theorem 7.3. Let `K` be an inclusion-minimal nonempty weakly compact convex invariant set for
a nonexpansive representation of a left reversible semigroup `S` on `K` without a common fixed
point, in any Banach space (completeness is not even needed). Then there is a `1`-Lipschitz curve
`[0,1] → K` that is not norm-differentiable at almost every point of `[0,1]`. -/
theorem thm_7_3 [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) (K : Set X)
    (hne : K.Nonempty) (hw : IsWeaklyCompact 𝕜 K) (hcv : Convex ℝ K) (T : S → X → X)
    (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsWeaklyCompact 𝕜 M → Convex ℝ M → IsInvariant M T → M = K)
    (hfix : FixSet K T = ∅) :
    ∃ γ : ℝ → X, LipschitzOnWith 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) K ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  exact curve_of_minimal hS hne hcv hw.real hT
    (fun M hM h1 h2 h3 h4 => hmin M hM h1 (hw.subset hM h2 h3) h3 h4) hfix

omit [CompleteSpace X] in
/-- The equivalent form of the fixed-point theorem in any Banach space (abstract; Theorem 7.3): if
a left reversible semigroup of nonexpansive maps of a nonempty weakly compact convex set `C` has no
common fixed point, then `C` contains a `1`-Lipschitz curve that is norm-differentiable almost
nowhere. (Completeness is not needed.) -/
theorem thm_7_3_abstract [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) (C : Set X)
    (hne : C.Nonempty) (hw : IsWeaklyCompact 𝕜 C) (hcv : Convex ℝ C) (T : S → X → X)
    (hT : IsNonexpRep C T) (hfix : FixSet C T = ∅) :
    ∃ γ : ℝ → X, LipschitzOnWith 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  exact curve_of_fixFree hS hne hcv hw.real hT hfix

/-- The last remark of Section 7: a fixed-point-free action as in Theorem 7.3 forces a Lipschitz
curve in `C` that is norm-differentiable at no point of `[0,1)`. -/
theorem sec7_nowhere [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) (C : Set X)
    (hne : C.Nonempty) (hw : IsWeaklyCompact 𝕜 C) (hcv : Convex ℝ C) (T : S → X → X)
    (hT : IsNonexpRep C T) (hfix : FixSet C T = ∅) :
    ∃ γ : ℝ → X, (∃ L, LipschitzOnWith L γ (Icc 0 1)) ∧ MapsTo γ (Icc 0 1) C ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  obtain ⟨B, hB⟩ := hw.real.exists_bound
  refine exists_nowhere_of_not_hasRNP.{u, 0} hne (isBounded_iff_forall_norm_le.mpr ⟨B, hB⟩)
    hw.real.isClosed hcv fun hZ => ?_
  exact (fix_nonempty hS hne hcv hw.real hZ.hasCurveDerivatives hT).ne_empty hfix

end Fixed

/-- Proposition B.1. Let `C` be a nonempty bounded closed convex subset of a real Banach space
`X`, and `Z` its closed linear span. (1) If `X` or `Z` has the Radon–Nikodým property, then every
Lipschitz curve `[0,1] → C` is norm-differentiable almost everywhere. (2) If `Z` does not have the
Radon–Nikodým property, then some Lipschitz curve `[0,1] → C` is norm-differentiable at no point of
`[0,1)`. -/
theorem prop_B_1 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (C : Set X) (hne : C.Nonempty) (hb : Bornology.IsBounded C) (hcl : IsClosed C)
    (hcv : Convex ℝ C) :
    ((HasRNP.{0} X ∨ HasRNP.{0} (closedRealSpan C)) → ∀ γ : ℝ → X,
      (∃ L, LipschitzOnWith L γ (Icc 0 1)) → MapsTo γ (Icc 0 1) C →
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableWithinAt ℝ γ (Icc 0 1) t) ∧
    (¬ HasRNP.{w} (closedRealSpan C) → ∃ γ : ℝ → X,
      (∃ L, LipschitzOnWith L γ (Icc 0 1)) ∧ MapsTo γ (Icc 0 1) C ∧
        ∀ t ∈ Ico (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t) := by
  refine ⟨?_, exists_nowhere_of_not_hasRNP hne hb hcl hcv⟩
  rintro (h | h) γ ⟨L, hL⟩ hm
  · exact ae_differentiable_of_hasRNP h γ L hL
  · exact ae_differentiable_of_subspace _ (isClosed_closedRealSpan C) h hL
      (hm.mono_right (subset_closedRealSpan C))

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

/-- Theorem 1.4(2), the semigroups named there: every amenable group (a group with a left invariant
mean) and every commutative semigroup has a right invariant mean on `ℓ^∞(S)`. (For two-sided
amenable semigroups, the third example, this is part of the definition.) -/
theorem thm_1_4_2_examples :
    (∀ (G : Type v) [Group G], (∃ m, IsLeftInvariantMean G m) → ∃ m, IsRightInvariantMean G m) ∧
    ∀ (S : Type v) [CommSemigroup S] [Nonempty S], ∃ m, IsRightInvariantMean S m := by
  exact ⟨fun G _ h => group_right_mean h, fun S _ _ => comm_right_mean⟩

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
        T 1 = id ∧ (∀ w, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T w) ∧
        (∀ w, Continuous (fun y : WeakSpace ℝ ℝ => toWeakSpace ℝ ℝ (T w ((toWeakSpace ℝ ℝ).symm y)))) ∧
        FixSet (Set.Icc 0 1) T = ∅) :=
  thm_1_5_1_proof

/-- Theorem 1.5(2). The set `C = {x ∈ ℓ¹(ℕ) : x n ≥ 0, ∑ x n = 1}` is nonempty, closed, bounded and
convex but not weakly compact, and the right shift is a linear (hence affine) isometry that maps `C`
into `C` and has no fixed point in `C`. The space `ℓ¹(ℕ)` is separable and isometric to the dual of
`c₀`, and it has the Radon–Nikodým property, and so has the closed real span of `C`. -/
theorem thm_1_5_2 :
    (TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 1) ∧
      Nonempty (lp (fun _ : ℕ => ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) ∧
      HasRNP.{w} (lp (fun _ : ℕ => ℝ) 1) ∧ HasRNP.{w} (closedRealSpan l1Simplex)) ∧
    (l1Simplex.Nonempty ∧ IsClosed l1Simplex ∧ Bornology.IsBounded l1Simplex ∧
      Convex ℝ l1Simplex ∧ ¬ IsWeaklyCompact ℝ l1Simplex) ∧
    ∃ T : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1,
      (∀ x, T x 0 = 0) ∧ (∀ x n, T x (n + 1) = x n) ∧ MapsTo T l1Simplex l1Simplex ∧
        Isometry T ∧ ∀ x ∈ l1Simplex, T x ≠ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm_1_5_2_shift_proof
  exact ⟨⟨separableSpace_ellOne, ellOne_equiv_dual, hasRNP_ellOne ℝ ℕ,
      (hasCurveDerivatives_of_space (hasRNP_ellOne ℝ ℕ) l1Simplex).hasRNP h1 h3 h2 h4⟩,
    ⟨h1, h2, h3, h4, thm_1_5_2_not_weakly_compact_proof⟩, h5⟩

/-- Theorem 1.5(3). The set `C = {f ∈ L¹[0,1] : 0 ≤ f ≤ 2 a.e., ∫ f = 1}` is nonempty, weakly
compact and convex, and its closed real span does not have the Radon–Nikodým property. Alspach's
map is an isometry of `C` into itself without a fixed point. -/
theorem thm_1_5_3 :
    (alspachSet.Nonempty ∧ IsWeaklyCompact ℝ alspachSet ∧ Convex ℝ alspachSet ∧
      ¬ HasRNP.{0} (closedRealSpan alspachSet)) ∧
    ∃ T : L1 → L1,
      (∀ f, T f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] alspachFormula f) ∧
      MapsTo T alspachSet alspachSet ∧
      (∀ f ∈ alspachSet, ∀ g ∈ alspachSet, dist (T f) (T g) = dist f g) ∧
      ∀ f ∈ alspachSet, T f ≠ f := by
  obtain ⟨h1, h2, h3⟩ := alspachSet_basic
  exact ⟨⟨h1, h2, h3, alspach_not_hasRNP⟩, alspach_map⟩

/-- Theorem 1.5(4): `A` and `B` of (C.14) lie in `SO(3)`; in the semigroup `S` they generate,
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

/-- Corollary 1.6. Let `C` be a nonempty bounded closed convex subset of a reflexive real or
complex Banach space, or a nonempty weakly compact convex subset of a separable dual space, of
`ℓ¹(Γ)`, or of a Banach space with a countable unconditional Schauder basis that contains no
isomorphic copy of `c₀`. Then every nonexpansive representation of a left reversible semigroup on a
nonempty closed convex subset `M` of `C` has a common fixed point. (An action on `C` restricts to
every invariant `M`, which is the last sentence of the corollary.) -/
theorem cor_1_6 {𝕜 : Type*} {X : Type u} {S : Type v} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) (C : Set X) (hcv : Convex ℝ C)
    (hC : (IsReflexive 𝕜 X ∧ Bornology.IsBounded C ∧ IsClosed C) ∨
      (IsWeaklyCompact 𝕜 C ∧
        ((TopologicalSpace.SeparableSpace X ∧ ∃ (E : Type w) (_ : NormedAddCommGroup E)
            (_ : NormedSpace 𝕜 E), Nonempty (X ≃ₗᵢ[𝕜] StrongDual 𝕜 E)) ∨
          (∃ Γ : Type w, Nonempty (X ≃ₗᵢ[𝕜] lp (fun _ : Γ => 𝕜) 1)) ∨
          ((∃ β : Type w, Countable β ∧ Nonempty (UnconditionalSchauderBasis β 𝕜 X)) ∧
            ¬ ContainsC0 𝕜 X)))) :
    (∀ M ⊆ C, M.Nonempty → IsClosed M → Convex ℝ M → ∀ T : S → X → X, IsNonexpRep M T →
      (FixSet M T).Nonempty) ∧
    ∀ T : S → X → X, IsNonexpRep C T → ∀ M ⊆ C, M.Nonempty → IsClosed M → Convex ℝ M →
      IsInvariant M T → ∃ x ∈ M, ∀ s, T s x = x := by
  obtain ⟨hw, hd⟩ := classes_conditions hcv hC
  have key : ∀ M ⊆ C, M.Nonempty → IsClosed M → Convex ℝ M → ∀ T : S → X → X, IsNonexpRep M T →
      (FixSet M T).Nonempty := fun M hM h1 h2 h3 T hT =>
    fix_nonempty hS h1 h3 (hw.subset hM h2 h3) (hd.mono hM) hT
  refine ⟨key, fun T hT M hM h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, hx⟩ := key M hM h1 h2 h3 T ⟨fun s => ⟨h4 s, fun x hx y hy =>
    (hT.1 s).2 x (hM hx) y (hM hy)⟩, fun p u x hx => hT.2 p u x (hM hx)⟩
  exact ⟨x, hx.1, hx.2⟩

end BruckLeftReversible
