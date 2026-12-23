-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
public import BruckLeftReversible.Proofs.SeparableDual
public import BruckLeftReversible.Proofs.Rieffel
public import BruckLeftReversible.Proofs.LipschitzCurve
public import BruckLeftReversible.Proofs.NowhereCurve
public import BruckLeftReversible.Proofs.Reflexive
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-!
# Conditions (a)–(d)

Section 1.1 and Proposition B.1 of the paper: conditions (b), (c) and (d) on the closed real span of
a bounded closed convex set are equivalent, and reflexivity implies them.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

universe u v w w'

section RNP

variable {Y : Type u} {Z : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The Radon–Nikodým property for the probability spaces of one universe gives it for those of the
smallest universe. -/
theorem HasRNP.zero (h : HasRNP.{w} Z) : HasRNP.{0} Z := by
  intro Ω _ μ _ ν hν
  let up : Ω → ULift.{w} Ω := ULift.up
  have hup : Measurable up := measurable_up
  have hdown : Measurable (ULift.down : ULift.{w} Ω → Ω) := measurable_down
  have : IsProbabilityMeasure (μ.map up) := ⟨by rw [Measure.map_apply hup .univ]; simp⟩
  obtain ⟨H, hH, hH'⟩ := h (ULift.{w} Ω) (μ.map up) (ν.map up) fun E hE => by
    rw [VectorMeasure.map_apply _ hup hE, map_measureReal_apply hup hE]
    exact hν _ (hup hE)
  refine ⟨H ∘ up, hH.comp_measurable hup, fun E hE => ?_⟩
  have h1 := hH' (ULift.down ⁻¹' E) (hdown hE)
  rw [VectorMeasure.map_apply _ hup (hdown hE)] at h1
  have h2 : up ⁻¹' (ULift.down ⁻¹' E) = E := rfl
  rw [h2] at h1
  rw [h1, setIntegral_map (hdown hE) hH.aestronglyMeasurable hup.aemeasurable, h2]
  rfl

/-- The Radon–Nikodým property passes to finite products. -/
theorem HasRNP.prod [CompleteSpace Y] [CompleteSpace Z] (hY : HasRNP.{w} Y) (hZ : HasRNP.{w} Z) :
    HasRNP.{w} (Y × Z) := by
  intro Ω _ μ _ ν hν
  let ν₁ := ν.mapRange (AddMonoidHom.fst Y Z) continuous_fst
  let ν₂ := ν.mapRange (AddMonoidHom.snd Y Z) continuous_snd
  obtain ⟨H₁, h1, h1'⟩ := hY Ω μ ν₁ fun E hE => (norm_fst_le _).trans (hν E hE)
  obtain ⟨H₂, h2, h2'⟩ := hZ Ω μ ν₂ fun E hE => (norm_snd_le _).trans (hν E hE)
  refine ⟨fun x => (H₁ x, H₂ x), h1.prodMk h2, fun E hE => ?_⟩
  rw [integral_pair h1.integrableOn h2.integrableOn, ← h1' E hE, ← h2' E hE]
  rfl

/-- The real line has the Radon–Nikodým property. -/
theorem hasRNP_real : HasRNP.{w} ℝ := by
  let e : StrongDual ℝ ℝ ≃L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ).symm.toContinuousLinearEquiv
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ ℝ) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  exact (hasRNP_of_separable_dual ℝ).of_equiv e

end RNP

section Curves

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma isClosed_closedRealSpan (C : Set X) : IsClosed (closedRealSpan C : Set X) :=
  Submodule.isClosed_topologicalClosure _

lemma subset_closedRealSpan (C : Set X) : C ⊆ closedRealSpan C :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

/-- A Lipschitz curve in a closed subspace with the Radon–Nikodým property has a derivative almost
everywhere. -/
theorem ae_differentiable_of_subspace [CompleteSpace X] (Z : Submodule ℝ X)
    (hZc : IsClosed (Z : Set X)) (hZ : HasRNP.{0} Z) {γ : ℝ → X} {L : NNReal}
    (hγ : LipschitzOnWith L γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) Z) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  have : CompleteSpace Z := hZc.completeSpace_coe
  let γ' : ℝ → Z := fun t => ⟨γ (projIcc 0 1 zero_le_one t), hm (projIcc 0 1 zero_le_one t).2⟩
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (γ' t : X) = γ t := fun t ht => by
    simp [γ', projIcc_of_mem zero_le_one ht]
  have h2 : LipschitzOnWith L γ' (Icc 0 1) := fun s hs t ht => by
    have h3 := hγ hs ht
    rw [← h1 s hs, ← h1 t ht] at h3
    exact h3
  filter_upwards [ae_differentiable_of_hasRNP hZ γ' L h2, ae_restrict_mem measurableSet_Icc]
    with t ht htI
  exact (Z.subtypeL.differentiableAt.comp_differentiableWithinAt t ht).congr
    (fun s hs => (h1 s hs).symm) (h1 t htI).symm

/-- Derivatives almost everywhere give condition (d). -/
theorem hasCurveDerivatives_of_ae {C : Set X} (h : ∀ γ : ℝ → X,
    (∃ L, LipschitzOnWith L γ (Icc 0 1)) → MapsTo γ (Icc 0 1) C →
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableWithinAt ℝ γ (Icc 0 1) t) :
    HasCurveDerivatives C := by
  intro γ hγ hm
  have h1 := h γ hγ hm
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at h1
  let B := toMeasurable volume {t : ℝ | ¬ (t ∈ Icc (0 : ℝ) 1 → DifferentiableWithinAt ℝ γ (Icc 0 1) t)}
  have hB : volume B = 0 := by rw [measure_toMeasurable]; exact h1
  refine ⟨Icc 0 1 \ B, sdiff_subset, measurableSet_Icc.diff (measurableSet_toMeasurable _ _), ?_,
    fun t ht => ?_⟩
  · rw [measure_sdiff_null hB]; simp
  · by_contra hcon
    exact ht.2 (subset_toMeasurable _ _ fun h2 => hcon (h2 ht.1))

/-- Condition (c) implies condition (d). -/
theorem HasRNP.hasCurveDerivatives [CompleteSpace X] {C : Set X}
    (h : HasRNP.{0} (closedRealSpan C)) : HasCurveDerivatives C :=
  hasCurveDerivatives_of_ae fun _ ⟨_, hL⟩ hm => ae_differentiable_of_subspace _
    (isClosed_closedRealSpan C) h hL (hm.mono_right (subset_closedRealSpan C))

/-- A separable reflexive space has the Radon–Nikodým property. -/
theorem IsReflexive.hasRNP_of_separable [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (h : IsReflexive ℝ X) : HasRNP.{w} X := by
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) h
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) :=
    e.surjective.denseRange.separableSpace e.continuous
  exact (hasRNP_of_separable_dual (StrongDual ℝ X)).of_equiv e.symm.toContinuousLinearEquiv

/-- In a reflexive space every Lipschitz curve has a derivative almost everywhere. -/
theorem IsReflexive.ae_differentiable [CompleteSpace X] (h : IsReflexive ℝ X) {γ : ℝ → X}
    {L : NNReal} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  let Z := closedRealSpan (γ '' Icc 0 1)
  have hZc : IsClosed (Z : Set X) := isClosed_closedRealSpan _
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (Z : Set X) := by
    have h1 : TopologicalSpace.IsSeparable (γ '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isSeparable
    exact h1.span.closure
  have : TopologicalSpace.SeparableSpace Z := hsep.separableSpace
  exact ae_differentiable_of_subspace Z hZc (h.submodule Z hZc).hasRNP_of_separable hγ
    fun t ht => subset_closedRealSpan _ (mem_image_of_mem γ ht)

end Curves

section NotDentable

/-- In a space that is not dentable there is a bounded set none of whose points can be cut off. -/
theorem exists_undented {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : ¬ IsDentable Z) :
    ∃ (A : Set Z) (δ : ℝ), A.Nonempty ∧ Bornology.IsBounded A ∧ 0 < δ ∧
      ∀ x ∈ A, x ∈ closure (convexHull ℝ (A \ Metric.closedBall x (4 * δ))) := by
  rw [IsDentable] at h
  push Not at h
  obtain ⟨B, hB1, hB2, ε, hε, h⟩ := h
  refine ⟨B, ε / 9, hB1, hB2, by positivity, fun x hx => ?_⟩
  by_contra hcon
  obtain ⟨f, a, h1, h2⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (B \ Metric.closedBall x (4 * (ε / 9)))).closure isClosed_closure hcon
  have h3 : {y | y ∈ B ∧ a < f y} ⊆ Metric.closedBall x (4 * (ε / 9)) := by
    rintro y ⟨hy, hya⟩
    by_contra hyb
    exact (h1 y (subset_closure (subset_convexHull ℝ _ ⟨hy, hyb⟩))).not_gt hya
  have h4 := h f a ⟨x, hx, h2⟩
  have h5 := (Metric.diam_mono h3 Metric.isBounded_closedBall).trans
    (Metric.diam_closedBall (by positivity))
  linarith

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The linear span of the differences of the points of `C`. -/
def diffSpan (C : Set X) : Submodule ℝ X :=
  (Submodule.span ℝ {z | ∃ c ∈ C, ∃ c' ∈ C, z = c - c'}).topologicalClosure

/-- If the closed span of the differences has the Radon–Nikodým property, so does the closed span:
its codimension is at most one. -/
theorem hasRNP_of_diffSpan [CompleteSpace X] {C : Set X} (hne : C.Nonempty)
    (h : HasRNP.{w} (diffSpan C)) : HasRNP.{w} (closedRealSpan C) := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hDc : IsClosed (diffSpan C : Set X) := Submodule.isClosed_topologicalClosure _
  have hsub : ∀ c ∈ C, c - c₀ ∈ diffSpan C := fun c hc =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, hc, c₀, hc₀, rfl⟩)
  have hle : diffSpan C ≤ closedRealSpan C := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨c, hc, c', hc', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hc) (Submodule.subset_span hc')
  by_cases hmem : c₀ ∈ diffSpan C
  · have h1 : closedRealSpan C = diffSpan C := by
      refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hDc) hle
      intro c hc
      simpa using Submodule.add_mem _ (hsub c hc) hmem
    rw [h1]
    exact h
  · -- a functional that vanishes on the differences and is one at `c₀`
    obtain ⟨g, a, h1, h2⟩ := geometric_hahn_banach_closed_point (diffSpan C).convex hDc hmem
    have h3 : ∀ y ∈ diffSpan C, g y = 0 := by
      intro y hy
      by_contra hy0
      have h4 := h1 (((a + 1) / g y) • y) (Submodule.smul_mem _ _ hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy0] at h4
      linarith
    have h5 : 0 < g c₀ := by
      have := h1 0 (Submodule.zero_mem _)
      rw [map_zero] at this
      exact this.trans h2
    let f : X →L[ℝ] ℝ := (g c₀)⁻¹ • g
    have hf0 : ∀ y ∈ diffSpan C, f y = 0 := fun y hy => by simp [f, h3 y hy]
    have hf1 : f c₀ = 1 := by simp [f, h5.ne']
    have hproj : ∀ z ∈ closedRealSpan C, z - f z • c₀ ∈ diffSpan C := by
      let p : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - f.smulRight c₀
      have h6 : closedRealSpan C ≤ (diffSpan C).comap p.toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun c hc => ?_)
          (hDc.preimage p.continuous)
        have h7 : f c = 1 := by
          have := hf0 _ (hsub c hc)
          rw [map_sub, hf1] at this
          linarith
        show c - f c • c₀ ∈ diffSpan C
        rw [h7, one_smul]
        exact hsub c hc
      exact fun z hz => h6 hz
    have hc₀Z : c₀ ∈ closedRealSpan C := subset_closedRealSpan C hc₀
    have : CompleteSpace (diffSpan C) := hDc.completeSpace_coe
    have : CompleteSpace (closedRealSpan C) := (isClosed_closedRealSpan C).completeSpace_coe
    let F : (diffSpan C × ℝ) →L[ℝ] closedRealSpan C :=
      ((diffSpan C).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.snd ℝ (diffSpan C) ℝ).smulRight c₀).codRestrict (closedRealSpan C)
        fun x => Submodule.add_mem _ (hle x.1.2) (Submodule.smul_mem _ _ hc₀Z)
    let G : closedRealSpan C →L[ℝ] (diffSpan C × ℝ) :=
      (((ContinuousLinearMap.id ℝ X - f.smulRight c₀).comp (closedRealSpan C).subtypeL).codRestrict
        (diffSpan C) fun z => hproj z z.2).prod (f.comp (closedRealSpan C).subtypeL)
    have hF : ∀ x, ((F x : closedRealSpan C) : X) = x.1 + x.2 • c₀ := fun x => rfl
    have hG1 : ∀ z, (((G z).1 : diffSpan C) : X) = z - f z • c₀ := fun z => rfl
    have hG2 : ∀ z, (G z).2 = f z := fun z => rfl
    let e : (diffSpan C × ℝ) ≃L[ℝ] closedRealSpan C :=
      ContinuousLinearEquiv.equivOfInverse F G
        (fun x => by
          have h8 : f ((F x : closedRealSpan C) : X) = x.2 := by
            rw [hF, map_add, map_smul, hf0 _ x.1.2, hf1]; simp
          refine Prod.ext (Subtype.ext ?_) ?_
          · rw [hG1, h8, hF]; abel
          · rw [hG2, h8])
        (fun z => Subtype.ext (by rw [hF, hG1, hG2]; abel))
    exact (h.prod hasRNP_real).of_equiv e

/-- Proposition B.1(2): without the Radon–Nikodým property there is a Lipschitz curve in `C` that
is differentiable at no point of `[0,1)`. -/
theorem exists_nowhere_of_not_hasRNP [CompleteSpace X] {C : Set X} (hne : C.Nonempty)
    (hb : Bornology.IsBounded C) (hcl : IsClosed C) (hcv : Convex ℝ C)
    (h : ¬ HasRNP.{w} (closedRealSpan C)) :
    ∃ γ : ℝ → X, (∃ L, LipschitzOnWith L γ (Icc 0 1)) ∧ MapsTo γ (Icc 0 1) C ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  have hDc : IsClosed (diffSpan C : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (diffSpan C) := hDc.completeSpace_coe
  obtain ⟨A, δ, hA1, hA2, hδ, hA3⟩ := exists_undented (Z := diffSpan C)
    fun h1 => h (hasRNP_of_diffSpan hne (hasRNP_of_isDentable _ h1))
  refine exists_nowhere_differentiable_curve C hne hb hcl hcv ((↑) '' A) (hA1.image _)
    ((diffSpan C).subtypeL.lipschitzWith.isBounded_image hA2) ?_ δ hδ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := image_closure_subset_closure_image (diffSpan C).subtypeL.continuous
      (mem_image_of_mem _ (hA3 x hx))
    refine closure_mono ?_ h1
    rw [show ((diffSpan C).subtypeL : diffSpan C → X) = (diffSpan C).subtype from rfl,
      LinearMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hy'⟩

/-- Condition (c) implies condition (b). -/
theorem HasRNP.isDentable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (h : HasRNP.{0} Z) : IsDentable Z := by
  by_contra hcon
  obtain ⟨A, δ, hA1, hA2, hδ, hA3⟩ := exists_undented hcon
  obtain ⟨γ, ⟨L, hL⟩, -, h1⟩ := exists_nowhere_differentiable_curve (Metric.closedBall (0 : Z) 1)
    ⟨0, by simp⟩ Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall _ _) A hA1
    hA2 (fun x _ => by
      refine subset_closure ?_
      have h2 : (‖x‖ + 1)⁻¹ • x ∈ Metric.closedBall (0 : Z) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ (by positivity)]
        linarith
      have h3 : x = (‖x‖ + 1) • ((‖x‖ + 1)⁻¹ • x - 0) := by
        rw [sub_zero, smul_inv_smul₀ (by positivity)]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, 0, by simp, rfl⟩)) δ hδ hA3
  have h2 := ae_differentiable_of_hasRNP h γ L hL
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at h2
  have h3 : volume (Ico (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (fun t ht => ?_) h2
    exact fun h4 => h1 t ht (h4 (Ico_subset_Icc_self ht))
  simp at h3

/-- Condition (d) implies condition (c). -/
theorem HasCurveDerivatives.hasRNP [CompleteSpace X] {C : Set X} (hne : C.Nonempty)
    (hb : Bornology.IsBounded C) (hcl : IsClosed C) (hcv : Convex ℝ C) (h : HasCurveDerivatives C) :
    HasRNP.{w} (closedRealSpan C) := by
  by_contra hcon
  obtain ⟨γ, hL, hm, h1⟩ := exists_nowhere_of_not_hasRNP hne hb hcl hcv hcon
  obtain ⟨E, hE1, -, hE3, hE4⟩ := h γ hL hm
  refine hE3.ne' (measure_mono_null (t := {1}) (fun t ht => ?_) (by simp))
  by_contra hne1
  exact h1 t ⟨(hE1 ht).1, lt_of_le_of_ne (hE1 ht).2 hne1⟩ (hE4 t ht)

/-- Conditions (b), (c), (d) are equivalent, and (a) implies them. -/
theorem conditions_equiv [CompleteSpace X] {C : Set X} (hne : C.Nonempty)
    (hb : Bornology.IsBounded C) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    (IsDentable (closedRealSpan C) ↔ HasRNP.{w} (closedRealSpan C)) ∧
      (HasRNP.{w} (closedRealSpan C) ↔ HasCurveDerivatives C) ∧
      (IsReflexive ℝ (closedRealSpan C) → HasRNP.{w} (closedRealSpan C)) := by
  have : CompleteSpace (closedRealSpan C) := (isClosed_closedRealSpan C).completeSpace_coe
  refine ⟨⟨fun h => hasRNP_of_isDentable _ h, fun h => h.zero.isDentable⟩,
    ⟨fun h => h.zero.hasCurveDerivatives, fun h => h.hasRNP hne hb hcl hcv⟩, fun h => ?_⟩
  by_contra hcon
  have h1 : ¬ IsDentable (closedRealSpan C) := fun h2 => hcon (hasRNP_of_isDentable _ h2)
  refine h1 (HasRNP.isDentable ?_)
  refine HasCurveDerivatives.hasRNP hne hb hcl hcv (hasCurveDerivatives_of_ae ?_)
  rintro γ ⟨L, hL⟩ hm
  let Z := closedRealSpan C
  let γ' : ℝ → Z := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, subset_closedRealSpan C (hm ht)⟩
    else 0
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, (γ' t : X) = γ t := fun t ht => by simp only [γ', dite_eq_left ht]
  have h4 : LipschitzOnWith L γ' (Icc 0 1) := fun s hs t ht => by
    have h5 := hL hs ht
    rw [← h3 s hs, ← h3 t ht] at h5
    exact h5
  filter_upwards [h.ae_differentiable h4, ae_restrict_mem measurableSet_Icc] with t ht htI
  exact (Z.subtypeL.differentiableAt.comp_differentiableWithinAt t ht).congr
    (fun s hs => (h3 s hs).symm) (h3 t htI).symm

end NotDentable

end BruckLeftReversible
