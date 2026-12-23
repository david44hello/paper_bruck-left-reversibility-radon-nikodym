-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Tactic

/-!
# Reflexive spaces

Weak compactness of bounded closed convex sets, closed subspaces, and separability of the dual.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set

private theorem reflexive_weakBidual_surjective {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : IsReflexive 𝕜 X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak 𝕜 X) := by
  intro F
  obtain ⟨x, hx⟩ := h F
  exact ⟨toWeakSpace 𝕜 X x, hx⟩

/-- A bounded closed convex subset of a reflexive space is weakly compact. -/
theorem isWeaklyCompact_of_isReflexive {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] (h : IsReflexive 𝕜 X) (C : Set X)
    (hb : Bornology.IsBounded C) (hcl : IsClosed C) (hcv : Convex ℝ C) : IsWeaklyCompact 𝕜 C := by
  have hsurj := reflexive_weakBidual_surjective h
  have hcompact : IsCompact (closure (toWeakSpace 𝕜 X '' C)) := by
    apply NormedSpace.isCompact_closure_of_isBounded 𝕜 X
    · apply hb.subset
      rintro x ⟨y, hy, hyx⟩
      have hyx' : y = x := (toWeakSpace 𝕜 X).injective hyx
      exact hyx' ▸ hy
    · intro F _
      exact hsurj F
  have hclosure :
      closure (toWeakSpace 𝕜 X '' C) = toWeakSpace 𝕜 X '' C := by
    simpa only [hcl.closure_eq] using (hcv.toWeakSpace_closure 𝕜).symm
  change IsCompact (toWeakSpace 𝕜 X '' C)
  simpa only [hclosure] using hcompact

private theorem closed_submodule_dual_separates {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    (x : X) (hx : x ∉ Y) :
    ∃ f : StrongDual ℝ X, (∀ y : Y, f (y : X) = 0) ∧ f x ≠ 0 := by
  obtain ⟨f, u, hu, hux⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ) Y.convex hY hx
  have hu' : ∀ y : Y, f (y : X) < u := by
    intro y
    simpa using hu (y : X) y.property
  refine ⟨f, ?_, ?_⟩
  · intro y
    by_contra hy
    let t : ℝ := (u + 1) / f (y : X)
    have ht := hu' (t • y)
    have heq : f ((t • y : Y) : X) = u + 1 := by
      change f (t • (y : X)) = u + 1
      rw [map_smul]
      change t * f (y : X) = u + 1
      dsimp [t]
      exact div_mul_cancel₀ _ hy
    rw [heq] at ht
    linarith
  · have hu0 : (0 : ℝ) < u := by
      simpa using hu' 0
    have hxpos : 0 < f x := by
      have hux' : u < f x := by simpa using hux
      exact lt_trans hu0 hux'
    exact ne_of_gt hxpos

private theorem submodule_dual_extension {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (f : StrongDual ℝ Y) :
    ∃ g : StrongDual ℝ X, g.comp Y.subtypeL = f := by
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq Y f
  refine ⟨g, ?_⟩
  ext y
  exact hg y

/-- A closed subspace of a reflexive space is reflexive. -/
theorem IsReflexive.submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsReflexive ℝ X) (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X)) : IsReflexive ℝ Y := by
  intro F
  let R : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y := Y.subtypeL.precomp ℝ
  obtain ⟨x, hx⟩ := h (F.comp R)
  have hx_apply (φ : StrongDual ℝ X) :
      φ x = F (φ.comp Y.subtypeL) := by
    exact congrArg (fun G : StrongDual ℝ (StrongDual ℝ X) => G φ) hx
  have hxY : x ∈ Y := by
    by_contra hxY
    obtain ⟨φ, hφ, hφx⟩ := closed_submodule_dual_separates Y hY x hxY
    have hφzero : φ.comp Y.subtypeL = 0 := by
      ext y
      exact hφ y
    apply hφx
    rw [hx_apply φ, hφzero, map_zero]
  refine ⟨⟨x, hxY⟩, ?_⟩
  ext ψ
  obtain ⟨φ, hφ⟩ := submodule_dual_extension Y ψ
  change ψ ⟨x, hxY⟩ = F ψ
  rw [← hφ]
  exact hx_apply φ

/-- A reflexive space over `𝕜` is reflexive as a real space. -/
theorem IsReflexive.real {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] (h : IsReflexive 𝕜 X) : IsReflexive ℝ X := by
  intro F
  let e : StrongDual ℝ X ≃L[ℝ] StrongDual 𝕜 X :=
    StrongDual.extendRCLikeL
  let H : StrongDual ℝ (StrongDual 𝕜 X) :=
    F.comp e.symm.toContinuousLinearMap
  let G : StrongDual 𝕜 (StrongDual 𝕜 X) := H.extendRCLike
  obtain ⟨x, hx⟩ := h G
  have hx_apply (φ : StrongDual 𝕜 X) : φ x = G φ := by
    exact congrArg (fun T : StrongDual 𝕜 (StrongDual 𝕜 X) => T φ) hx
  refine ⟨x, ?_⟩
  ext f
  change f x = F f
  calc
    f x = RCLike.re ((e f) x) := by
      change f x = RCLike.re ((f.extendRCLike : StrongDual 𝕜 X) x)
      simp
    _ = RCLike.re (G (e f)) :=
      congrArg RCLike.re (hx_apply (e f))
    _ = H (e f) := by
      simp [G]
    _ = F f := by
      change F (e.symm (e f)) = F f
      rw [e.symm_apply_apply]

private theorem dual_half_norm_witness {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StrongDual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f‖ / 2 ≤ ‖f x‖ := by
  classical
  by_cases hf : ‖f‖ = 0
  · exact ⟨0, by simp, by simp [hf]⟩
  have hfpos : 0 < ‖f‖ :=
    lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
  by_contra hn
  push Not at hn
  have hbound : ‖f‖ ≤ ‖f‖ / 2 := by
    apply f.opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hunit : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
      calc
        ‖(‖x‖⁻¹ : ℝ) • x‖ = ‖x‖⁻¹ * ‖x‖ := by
          rw [norm_smul, norm_inv, norm_norm]
        _ = 1 := inv_mul_cancel₀ hxnorm
        _ ≤ 1 := le_rfl
    have hsmall := hn ((‖x‖⁻¹ : ℝ) • x) hunit
    have hsmall' : ‖x‖⁻¹ * ‖f x‖ ≤ ‖f‖ / 2 := by
      simpa only [map_smul, norm_smul, norm_inv, norm_norm] using hsmall.le
    calc
      ‖f x‖ = ‖x‖ * (‖x‖⁻¹ * ‖f x‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hxnorm, one_mul]
      _ ≤ ‖x‖ * (‖f‖ / 2) :=
        mul_le_mul_of_nonneg_left hsmall' (norm_nonneg x)
      _ = ‖f‖ / 2 * ‖x‖ := mul_comm _ _
  linarith

private theorem dense_dual_witness_closed_span_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → StrongDual ℝ E) (hf : DenseRange f)
    (x : ℕ → E) (hxnorm : ∀ n, ‖x n‖ ≤ 1)
    (hxval : ∀ n, ‖f n‖ / 2 ≤ ‖(f n) (x n)‖) :
    (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ := by
  classical
  let Y : Submodule ℝ E :=
    (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hY : IsClosed (Y : Set E) := by
    change IsClosed
      (closure ((Submodule.span ℝ (Set.range x) : Submodule ℝ E) : Set E))
    exact isClosed_closure
  have hxnY (n : ℕ) : x n ∈ Y := by
    change x n ∈
      closure ((Submodule.span ℝ (Set.range x) : Submodule ℝ E) : Set E)
    exact subset_closure (Submodule.subset_span ⟨n, rfl⟩)
  change Y = ⊤
  apply top_unique
  intro z _
  by_contra hz
  obtain ⟨g, hgY, hgz⟩ := closed_submodule_dual_separates Y hY z hz
  have hgxn (n : ℕ) : g (x n) = 0 :=
    hgY ⟨x n, hxnY n⟩
  have hsub :
      Set.range f ⊆ {φ : StrongDual ℝ E | ‖φ‖ / 2 ≤ ‖φ - g‖} := by
    rintro _ ⟨n, rfl⟩
    change ‖f n‖ / 2 ≤ ‖f n - g‖
    calc
      ‖f n‖ / 2 ≤ ‖(f n) (x n)‖ := hxval n
      _ = ‖(f n - g) (x n)‖ := by simp [hgxn n]
      _ ≤ ‖f n - g‖ * ‖x n‖ := (f n - g).le_opNorm (x n)
      _ ≤ ‖f n - g‖ * 1 :=
        mul_le_mul_of_nonneg_left (hxnorm n) (norm_nonneg _)
      _ = ‖f n - g‖ := mul_one _
  have hclosed :
      IsClosed {φ : StrongDual ℝ E | ‖φ‖ / 2 ≤ ‖φ - g‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hineq : ‖g‖ / 2 ≤ ‖g - g‖ :=
    (closure_minimal hsub hclosed) (hf g)
  have hhalf : ‖g‖ / 2 ≤ 0 := by
    simpa only [sub_self, norm_zero] using hineq
  have hgzero : g = 0 := by
    apply norm_eq_zero.mp
    linarith [norm_nonneg g]
  exact hgz (by simp [hgzero])

/-- A normed space with a separable dual is separable. -/
theorem separableSpace_of_dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] : TopologicalSpace.SeparableSpace E := by
  classical
  let f : ℕ → StrongDual ℝ E :=
    TopologicalSpace.denseSeq (StrongDual ℝ E)
  have hf : DenseRange f :=
    TopologicalSpace.denseRange_denseSeq (StrongDual ℝ E)
  choose x hxnorm hxval using
    (fun n : ℕ => dual_half_norm_witness (f n))
  have htop :
      (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
    dense_dual_witness_closed_span_eq_top f hf x hxnorm hxval
  have hs : TopologicalSpace.IsSeparable
      ((Submodule.span ℝ (Set.range x)).topologicalClosure : Set E) := by
    change TopologicalSpace.IsSeparable
      (closure ((Submodule.span ℝ (Set.range x) : Submodule ℝ E) : Set E))
    exact (Set.countable_range x).isSeparable.span.closure
  rw [htop] at hs
  change TopologicalSpace.IsSeparable (Set.univ : Set E) at hs
  rcases hs with ⟨s, hs_countable, hs_dense⟩
  constructor
  refine ⟨s, hs_countable, ?_⟩
  intro z
  exact hs_dense (Set.mem_univ z)

end BruckLeftReversible
