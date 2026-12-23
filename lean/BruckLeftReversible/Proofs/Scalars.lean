-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Restriction of scalars from complex to real duals

Lemma 2.1: taking real parts `φ ↦ Re φ` is an isometric real-linear isomorphism of the complex
dual onto the real dual (with inverse `StrongDual.extendRCLike`), so the weak topologies over `ℂ`
and over `ℝ` coincide and complex slices are exactly real slices.
-/

namespace BruckLeftReversible

public theorem lemma_2_1_1_proof (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ∃ e : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℝ X,
      ∀ (φ : StrongDual ℂ X) (x : X), e φ x = (φ x).re :=
  ⟨(StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := X)).symm, fun _ _ => rfl⟩

/-- Every real functional is the real part of a complex one, hence weakly continuous over `ℂ`. -/
private theorem continuous_weak_complex_to_real (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    Continuous (fun y : WeakSpace ℂ X => toWeakSpace ℝ X ((toWeakSpace ℂ X).symm y)) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun f => ?_
  have h : Continuous fun y : WeakSpace ℂ X =>
      (StrongDual.extendRCLike (𝕜 := ℂ) f) ((toWeakSpace ℂ X).symm y) :=
    WeakBilin.eval_continuous (topDualPairing ℂ X).flip (StrongDual.extendRCLike f)
  refine (Complex.continuous_re.comp h).congr fun y => ?_
  change ((StrongDual.extendRCLike (𝕜 := ℂ) f) ((toWeakSpace ℂ X).symm y)).re =
    f ((toWeakSpace ℂ X).symm y)
  exact RCLike.re_to_complex.symm.trans (StrongDual.re_extendRCLike_apply f _)

/-- A complex functional is assembled from its real and imaginary parts, which are real
functionals, hence it is weakly continuous over `ℝ`. -/
private theorem continuous_weak_real_to_complex (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    Continuous (fun y : WeakSpace ℝ X => toWeakSpace ℂ X ((toWeakSpace ℝ X).symm y)) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun φ => ?_
  have hre : Continuous fun y : WeakSpace ℝ X =>
      (Complex.reCLM.comp (φ.restrictScalars ℝ)) ((toWeakSpace ℝ X).symm y) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip
      (Complex.reCLM.comp (φ.restrictScalars ℝ))
  have him : Continuous fun y : WeakSpace ℝ X =>
      (Complex.imCLM.comp (φ.restrictScalars ℝ)) ((toWeakSpace ℝ X).symm y) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip
      (Complex.imCLM.comp (φ.restrictScalars ℝ))
  refine ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))).congr
    fun y => ?_
  change ((φ ((toWeakSpace ℝ X).symm y)).re : ℂ) +
    ((φ ((toWeakSpace ℝ X).symm y)).im : ℂ) * Complex.I = φ ((toWeakSpace ℝ X).symm y)
  exact Complex.re_add_im _

public theorem lemma_2_1_2_weak_proof (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Continuous (fun y : WeakSpace ℂ X => toWeakSpace ℝ X ((toWeakSpace ℂ X).symm y)) ∧
      Continuous (fun y : WeakSpace ℝ X => toWeakSpace ℂ X ((toWeakSpace ℝ X).symm y)) ∧
      ∀ C : Set X, IsCompact (toWeakSpace ℂ X '' C) ↔ IsCompact (toWeakSpace ℝ X '' C) := by
  have h₁ := continuous_weak_complex_to_real X
  have h₂ := continuous_weak_real_to_complex X
  refine ⟨h₁, h₂, fun C => ⟨fun hK => ?_, fun hK => ?_⟩⟩
  · simpa [Set.image_image] using hK.image h₁
  · simpa [Set.image_image] using hK.image h₂

-- The boundedness hypothesis of the paper is not needed: the two families of slices coincide.
set_option linter.unusedVariables false in
public theorem lemma_2_1_3_proof (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (B : Set X)
    (hB : Bornology.IsBounded B) (ε : ℝ) :
    (∃ (φ : StrongDual ℂ X) (a : ℝ), {x | x ∈ B ∧ a < (φ x).re}.Nonempty ∧
        Metric.diam {x | x ∈ B ∧ a < (φ x).re} < ε) ↔
      (∃ (f : StrongDual ℝ X) (a : ℝ), {x | x ∈ B ∧ a < f x}.Nonempty ∧
        Metric.diam {x | x ∈ B ∧ a < f x} < ε) := by
  constructor
  · rintro ⟨φ, a, hne, hdiam⟩
    exact ⟨Complex.reCLM.comp (φ.restrictScalars ℝ), a, hne, hdiam⟩
  · rintro ⟨f, a, hne, hdiam⟩
    have hset : {x | x ∈ B ∧ a < ((StrongDual.extendRCLike (𝕜 := ℂ) f) x).re} =
        {x | x ∈ B ∧ a < f x} := by
      ext x
      have hre : ((StrongDual.extendRCLike (𝕜 := ℂ) f) x).re = f x :=
        RCLike.re_to_complex.symm.trans (StrongDual.re_extendRCLike_apply f x)
      simp only [Set.mem_ofPred_eq, hre]
    exact ⟨StrongDual.extendRCLike f, a, hset ▸ hne, hset ▸ hdiam⟩

/-- The norm of a scalar is at most the sum of the absolute values of its two parts. -/
public theorem norm_le_abs_re_add_abs_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have h := RCLike.norm_sq_eq_def (z := z)
  have h1 := sq_abs (RCLike.re z)
  have h2 := sq_abs (RCLike.im z)
  have h3 := mul_nonneg (abs_nonneg (RCLike.re z)) (abs_nonneg (RCLike.im z))
  refine le_of_not_gt fun hlt => ?_
  have h4 := mul_self_lt_mul_self (by positivity) hlt
  nlinarith

end BruckLeftReversible
