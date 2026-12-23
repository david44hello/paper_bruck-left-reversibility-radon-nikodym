-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Proofs.Core
public import BruckLeftReversible.Proofs.Conditions
public import BruckLeftReversible.Proofs.Averaging
public import BruckLeftReversible.Proofs.Means
public import BruckLeftReversible.Proofs.Alspach
public import BruckLeftReversible.Proofs.EllOne
public import BruckLeftReversible.Proofs.Unconditional
public import BruckLeftReversible.Proofs.Examples
public import BruckLeftReversible.Proofs.Simplex
public import BruckLeftReversible.Proofs.Shift
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic

/-!
# The theorems of Section 1 from the curve theorem

Sections 8 and 9 of the paper: groups, directed families of retracts, retractions from invariant
means, the counterexamples, and the classes of spaces of Corollary 1.6.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

universe u v w

section Fixed

variable {X : Type u} {S : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Theorem 1.3 under condition (d). -/
theorem directed_retracts {ι : Type v} [Nonempty ι] {C : Set X} (hne : C.Nonempty)
    (hcv : Convex ℝ C) (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C)
    (F : ι → Set X) (hFC : ∀ i, F i ⊆ C) (hFne : ∀ i, (F i).Nonempty)
    (hdir : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (ρ : ι → X → X)
    (hρ : ∀ i, IsNonexpRetraction C (F i) (ρ i)) :
    (⋂ i, F i).Nonempty ∧ ∃ P : X → X, IsNonexpRetraction C (⋂ i, F i) P ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → (∀ i, MapsTo (ρ i) M M) → MapsTo P M M := by
  classical
  let ρ' : ι → Function.End C := fun i x => ⟨ρ i x, (hρ i).1.1 x.2⟩
  have hρ' : ∀ i (x : C), (((ρ' i : C → C) x : C) : X) = ρ i x := fun i x => rfl
  obtain ⟨h1, h2, h3, h4⟩ := thm_1_3_reduction_proof C F hFC hFne hdir ρ' fun i =>
    ⟨LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one, one_mul]
        exact (hρ i).1.2 x x.2 y y.2, fun x => (hρ i).2.1 x.2,
      fun x hx => Subtype.ext ((hρ i).2.2 x hx)⟩
  let W := Subsemigroup.closure (range ρ')
  have : Nonempty W := ⟨⟨ρ' (Classical.arbitrary ι), Subsemigroup.subset_closure ⟨_, rfl⟩⟩⟩
  let T : W → X → X := fun g x => if hx : x ∈ C then (((g : Function.End C) : C → C) ⟨x, hx⟩ : C) else x
  have hTC : ∀ (g : W) x (hx : x ∈ C), T g x = (((g : Function.End C) : C → C) ⟨x, hx⟩ : C) :=
    fun g x hx => dite_eq_left hx
  have hT : IsNonexpRep C T := by
    refine ⟨fun g => ⟨fun x hx => by rw [hTC g x hx]; exact Subtype.prop _, fun x hx y hy => ?_⟩,
      fun p q x hx => ?_⟩
    · rw [hTC g x hx, hTC g y hy]
      have h5 := (h2 g g.2).dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
      rw [NNReal.coe_one, one_mul] at h5
      exact h5
    · rw [hTC _ x hx, hTC q x hx, hTC p _ (Subtype.prop _)]
      rfl
  have hFix : FixSet C T = ⋂ i, F i := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact (h3 ⟨x, hx⟩).mp fun g hg => Subtype.ext (by
        have := hx' ⟨g, hg⟩
        rwa [hTC _ x hx] at this)
    · intro hx
      have hxC : x ∈ C := hFC _ (mem_iInter.mp hx (Classical.arbitrary ι))
      refine ⟨hxC, fun g => ?_⟩
      rw [hTC g x hxC, (h3 ⟨x, hxC⟩).mpr hx g g.2]
  have h1' : IsLeftReversible W := h1
  obtain ⟨h5, P, h6, h7⟩ := retraction_of_curves h1' hne hcv hw hd hT
  rw [hFix] at h5 h6
  refine ⟨h5, P, h6, fun M hM h8 h9 h10 => h7 M hM h8 h9 fun g x hx => ?_⟩
  have h11 := (h4 {y : C | (y : X) ∈ M}).mpr (fun i y hy => h10 i hy) g g.2
  rw [hTC g x (hM hx)]
  exact h11 (show (⟨x, hM hx⟩ : C) ∈ {y : C | (y : X) ∈ M} from hx)

/-- Theorem 1.4(2) under condition (d). -/
theorem ergodic_retraction [Semigroup S] [Nonempty S] (hS : IsLeftReversible S)
    (hm : ∃ m, IsRightInvariantMean S m) {C : Set X} (hne : C.Nonempty) (hcv : Convex ℝ C)
    (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C) {T : S → X → X}
    (hT : IsNonexpRep C T) :
    ∃ Q : X → X, IsNonexpRetraction C (FixSet C T) Q ∧
      (∀ s, ∀ x ∈ C, Q (T s x) = Q x ∧ T s (Q x) = Q x) ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo Q M M := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_averaging_map hm C hw hcv T hT
  obtain ⟨-, P, ⟨h5, h6, h7⟩, h8⟩ := retraction_of_curves hS hne hcv hw hd hT
  refine ⟨P ∘ B, ⟨⟨h5.1.comp h1.1, fun x hx y hy => ?_⟩, h6.comp h1.1, fun x hx => ?_⟩,
    fun s x hx => ⟨?_, (h6 (h1.1 hx)).2 s⟩, fun M hM h9 h10 h11 =>
      (h8 M hM h9 h10 h11).comp (h4 M hM h9 h10 h11)⟩
  · exact (h5.2 _ (h1.1 hx) _ (h1.1 hy)).trans (h1.2 x hx y hy)
  · rw [Function.comp_apply, h2 x hx, h7 x hx]
  · rw [Function.comp_apply, Function.comp_apply, h3 s x hx]

/-- The case of one map: `S = ℕ`. -/
theorem single_map_fix {C : Set X} (hne : C.Nonempty) (hcv : Convex ℝ C)
    (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C) {f : X → X} (hf : NonexpansiveOn C f) :
    ∃ x ∈ C, f x = x := by
  have h1 : ∀ n : ℕ, NonexpansiveOn C f^[n] := by
    intro n
    induction n with
    | zero => exact ⟨fun x hx => hx, fun x _ y _ => le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ']
      exact ⟨hf.1.comp ih.1, fun x hx y hy =>
        (hf.2 _ (ih.1 hx) _ (ih.1 hy)).trans (ih.2 x hx y hy)⟩
  obtain ⟨x, hx, hx'⟩ := fix_nonempty (S := Multiplicative ℕ) (sec1_comm_left_reversible_proof _)
    hne hcv hw hd (T := fun n => f^[n.toAdd]) ⟨fun n => h1 _, fun p q x _ =>
      Function.iterate_add_apply f p.toAdd q.toAdd x⟩
  exact ⟨x, hx, hx' (Multiplicative.ofAdd 1)⟩

end Fixed

section Classes

variable {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- A linear homeomorphism over `𝕜` as one over `ℝ`. -/
def realEquiv {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ 𝕜 Z] (e : Y ≃L[𝕜] Z) : Y ≃L[ℝ] Z :=
  { e.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := e.continuous
    continuous_invFun := e.symm.continuous }

/-- A separable space that is linearly homeomorphic to a dual space over `𝕜` has the
Radon–Nikodým property. -/
theorem hasRNP_of_equiv_dual [TopologicalSpace.SeparableSpace X] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (e : X ≃L[𝕜] StrongDual 𝕜 E) : HasRNP.{w} X := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e₂ : StrongDual ℝ E ≃L[ℝ] StrongDual 𝕜 E :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).toContinuousLinearEquiv
  let e₁ : X ≃L[ℝ] StrongDual 𝕜 E := realEquiv e
  let e₃ : StrongDual ℝ E ≃L[ℝ] X := e₂.trans e₁.symm
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
    e₃.symm.surjective.denseRange.separableSpace e₃.symm.continuous
  exact (hasRNP_of_separable_dual E).of_equiv e₃

/-- In a Banach space with the Radon–Nikodým property every set satisfies condition (d). -/
theorem hasCurveDerivatives_of_space (h : HasRNP.{0} X) (C : Set X) : HasCurveDerivatives C :=
  hasCurveDerivatives_of_ae fun γ ⟨_, hL⟩ _ => ae_differentiable_of_hasRNP h γ _ hL

/-- The sets of Corollary 1.6 are weakly compact and satisfy condition (d). -/
theorem classes_conditions {C : Set X} (hcv : Convex ℝ C)
    (hC : (IsReflexive 𝕜 X ∧ Bornology.IsBounded C ∧ IsClosed C) ∨
      (IsWeaklyCompact 𝕜 C ∧
        ((TopologicalSpace.SeparableSpace X ∧ ∃ (E : Type w) (_ : NormedAddCommGroup E)
            (_ : NormedSpace 𝕜 E), Nonempty (X ≃ₗᵢ[𝕜] StrongDual 𝕜 E)) ∨
          (∃ Γ : Type w, Nonempty (X ≃ₗᵢ[𝕜] lp (fun _ : Γ => 𝕜) 1)) ∨
          ((∃ β : Type w, Countable β ∧ Nonempty (UnconditionalSchauderBasis β 𝕜 X)) ∧
            ¬ ContainsC0 𝕜 X)))) :
    IsWeaklyCompact ℝ C ∧ HasCurveDerivatives C := by
  rcases hC with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact ⟨(isWeaklyCompact_of_isReflexive h1 C h2 h3 hcv).real,
      hasCurveDerivatives_of_ae fun γ ⟨_, hL⟩ _ => h1.real.ae_differentiable hL⟩
  · refine ⟨h1.real, hasCurveDerivatives_of_space ?_ C⟩
    rcases h2 with ⟨h3, E, _, _, ⟨e⟩⟩ | ⟨Γ, ⟨e⟩⟩ | ⟨⟨β, h3, ⟨b⟩⟩, h4⟩
    · exact hasRNP_of_equiv_dual E e.toContinuousLinearEquiv
    · exact (hasRNP_ellOne 𝕜 Γ).of_equiv (realEquiv e.symm.toContinuousLinearEquiv)
    · obtain ⟨h5, V, _, _, ⟨e⟩⟩ := exists_equiv_dual_of_unconditional b h4
      exact hasRNP_of_equiv_dual V e

end Classes

/-- The closed real span of the set of Theorem 1.5(3) does not have the Radon–Nikodým property,
because Alspach's map has no fixed point. -/
theorem alspach_not_hasRNP : ¬ HasRNP.{0} (closedRealSpan alspachSet) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := alspachSet_basic
  obtain ⟨T, -, h4, h5, h6⟩ := alspach_map
  obtain ⟨f, hf, hf'⟩ := single_map_fix h1 h3 h2 h.hasCurveDerivatives (f := T)
    ⟨h4, fun f hf g hg => (h5 f hf g hg).le⟩
  exact h6 f hf hf'

end BruckLeftReversible
