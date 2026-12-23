-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The conditions on the space

The notions of Section 1 that concern the Banach space: weak compactness, the closed real span
`Z` of `C`, and the conditions (a) reflexivity, (b) dentability, (c) the Radon–Nikodým property
and (d) derivatives of Lipschitz curves; also the set and the map of Theorem 1.5(3), and what it
means to contain an isomorphic copy of `c₀`.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

/-- `C` is weakly compact: compact in the weak topology of the normed space `X` over `𝕜`. -/
def IsWeaklyCompact (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (C : Set X) : Prop :=
  IsCompact (toWeakSpace 𝕜 X '' C)

/-- The closed real span `Z` of `C`. -/
def closedRealSpan {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) :
    Submodule ℝ X :=
  (Submodule.span ℝ C).topologicalClosure

/-- Condition (a): `Z` is reflexive, the canonical map into the bidual is onto. -/
def IsReflexive (𝕜 Z : Type*) [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Z)

/-- Condition (b), dentability: every nonempty bounded subset `B` of `Z` has nonempty real-linear
slices `{x ∈ B : f x > a}` of arbitrarily small diameter. -/
def IsDentable (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∀ B : Set Z, B.Nonempty → Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
    ∃ (f : StrongDual ℝ Z) (a : ℝ), {x | x ∈ B ∧ a < f x}.Nonempty ∧
      Metric.diam {x | x ∈ B ∧ a < f x} < ε

/-- Condition (c), the Radon–Nikodým property: every countably additive `Z`-valued vector measure
`ν` on a probability space `(Ω, Σ, μ)` with `‖ν E‖ ≤ μ E` for all `E ∈ Σ` has a Bochner integrable
density `H`. The probability spaces range over one universe `w`. -/
def HasRNP.{w, u} (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : VectorMeasure Ω Z), (∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E) →
      ∃ H : Ω → Z, Integrable H μ ∧ ∀ E, MeasurableSet E → ν E = ∫ x in E, H x ∂μ

/-- Condition (d): every Lipschitz curve `γ : [0,1] → C` is norm-differentiable at every point of
some set of positive Lebesgue measure. -/
def HasCurveDerivatives {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) : Prop :=
  ∀ γ : ℝ → X, (∃ L, LipschitzOnWith L γ (Icc 0 1)) → MapsTo γ (Icc 0 1) C →
    ∃ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E ∧ 0 < volume E ∧
      ∀ t ∈ E, DifferentiableWithinAt ℝ γ (Icc 0 1) t

/-- `X` contains an isomorphic copy of `c₀`: a bounded linear map from `c₀` into `X` that is
bounded below. -/
def ContainsC0 (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (J : ZeroAtInftyContinuousMap ℕ 𝕜 →L[𝕜] X) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖J x‖

/-- `L¹[0,1]`, for Lebesgue measure. -/
abbrev L1 : Type := Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))

/-- The set `C` of Theorem 1.5(3): the functions `f ∈ L¹[0,1]` with `0 ≤ f ≤ 2` almost everywhere
and integral `1`. -/
def alspachSet : Set L1 :=
  {f | (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f t ∧ f t ≤ 2) ∧
    ∫ t in Icc (0 : ℝ) 1, f t = 1}

/-- The formula of Alspach's map in Theorem 1.5(3): `min(2, 2 f(2t))` on `[0,1/2)` and
`max(0, 2 f(2t-1) - 2)` on `[1/2,1]`. -/
def alspachFormula (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 1 / 2 then min 2 (2 * f (2 * t)) else max 0 (2 * f (2 * t - 1) - 2)

end BruckLeftReversible
