-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import BruckLeftReversible.Proofs.Reflexive
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-!
# Separable dual spaces have the Radon–Nikodým property

Appendix A.1 of the paper. The scalar densities are almost everywhere additive and bounded on a
countable dense subgroup, and they extend to a functional there. The map into the dual is measurable
because closed balls are countable intersections of conditions on the values at the dense subgroup.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set Filter
open scoped Topology NNReal

private theorem exists_mapped_vectorMeasure
    {Ω Y Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Z →L[ℝ] Y) (ν : VectorMeasure Ω Z) :
    ∃ ν' : VectorMeasure Ω Y, ∀ A, ν' A = T (ν A) := by
  exact ⟨ν.mapRange T.toLinearMap.toAddMonoidHom T.continuous, fun _ => rfl⟩

private theorem normalized_symm_norm_le
    {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃L[ℝ] Z) (z : Z) :
    ‖(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ • e.symm z‖ ≤ ‖z‖ := by
  let c : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hn : ‖e.symm.toContinuousLinearMap‖ ≤ c := by
    dsimp [c]
    linarith
  have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  change ‖c⁻¹ • e.symm z‖ ≤ ‖z‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcinv]
  calc
    c⁻¹ * ‖e.symm z‖
        ≤ c⁻¹ * (‖e.symm.toContinuousLinearMap‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left
        (e.symm.toContinuousLinearMap.le_opNorm z) hcinv
    _ ≤ c⁻¹ * (c * ‖z‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hn (norm_nonneg z)) hcinv
    _ = ‖z‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]

private theorem undo_normalized_symm
    {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃L[ℝ] Z) (c : ℝ) (hc : c ≠ 0) (z : Z) :
    c • e (c⁻¹ • e.symm z) = z := by
  rw [map_smul, e.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- The Radon–Nikodým property passes across linear homeomorphisms. -/
theorem HasRNP.of_equiv.{w, u, v} {Y : Type u} {Z : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace Z] (e : Y ≃L[ℝ] Z)
    (h : HasRNP.{w} Y) : HasRNP.{w} Z := by
  intro Ω _ μ _ ν hν
  let c : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let T : Z →L[ℝ] Y := c⁻¹ • e.symm.toContinuousLinearMap
  let S : Y →L[ℝ] Z := c • e.toContinuousLinearMap
  have hT (z : Z) : ‖T z‖ ≤ ‖z‖ := by
    change ‖c⁻¹ • e.symm z‖ ≤ ‖z‖
    exact normalized_symm_norm_le e z
  have hST (z : Z) : S (T z) = z := by
    change c • e (c⁻¹ • e.symm z) = z
    exact undo_normalized_symm e c (ne_of_gt hc) z
  obtain ⟨ν', hν'⟩ := exists_mapped_vectorMeasure T ν
  have hdom (A : Set Ω) (hA : MeasurableSet A) :
      ‖ν' A‖ ≤ μ.real A := by
    rw [hν' A]
    exact (hT (ν A)).trans (hν A hA)
  obtain ⟨G, hG, hGν⟩ := h Ω μ ν' hdom
  refine ⟨fun x => S (G x), ?_, ?_⟩
  · exact S.integrable_comp hG
  · intro A hA
    have hGA : Integrable G (μ.restrict A) := hG.restrict
    calc
      ν A = S (T (ν A)) := (hST (ν A)).symm
      _ = S (ν' A) := by rw [hν' A]
      _ = S (∫ x in A, G x ∂μ) := by rw [hGν A hA]
      _ = ∫ x in A, S (G x) ∂μ := by
        exact (S.integral_comp_comm hGA).symm

/-- Evaluation at a fixed vector, viewed as a continuous linear map on the dual. -/
private noncomputable def dualEvaluation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    StrongDual ℝ E →L[ℝ] ℝ := by
  let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
    { toFun := fun f => f u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ev.mkContinuous ‖u‖ (by
    intro f
    change ‖f u‖ ≤ ‖u‖ * ‖f‖
    calc
      ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
      _ = ‖u‖ * ‖f‖ := mul_comm _ _)

/-- Scalar evaluations of a dominated dual-valued vector measure are dominated
signed measures. -/
private theorem exists_dominated_scalar_measure
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ν : VectorMeasure Ω (StrongDual ℝ E))
    (hν : ∀ A, MeasurableSet A → ‖ν A‖ ≤ μ.real A)
    (u : E) :
    ∃ s : SignedMeasure Ω,
      (∀ A, s A = (ν A) u) ∧
      ∀ A, MeasurableSet A → |s A| ≤ ‖u‖ * μ.real A := by
  obtain ⟨s, hs⟩ := exists_mapped_vectorMeasure (dualEvaluation u) ν
  have hs' (A : Set Ω) : s A = (ν A) u := by
    exact hs A
  refine ⟨s, hs', ?_⟩
  intro A hA
  calc
    |s A| = ‖(ν A) u‖ := by rw [hs' A, Real.norm_eq_abs]
    _ ≤ ‖ν A‖ * ‖u‖ := (ν A).le_opNorm u
    _ ≤ μ.real A * ‖u‖ :=
      mul_le_mul_of_nonneg_right (hν A hA) (norm_nonneg u)
    _ = ‖u‖ * μ.real A := mul_comm _ _

/-- The norm bound needed for the density gives Bochner integrability. -/
private theorem integrable_dual_of_ae_norm_le_one
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → StrongDual ℝ E)
    (hmeas : AEStronglyMeasurable H μ)
    (hbound : ∀ᵐ x ∂μ, ‖H x‖ ≤ 1) :
    Integrable H μ := by
  have hconst : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  exact hconst.mono' hmeas hbound

/-- Scalar integral identities determine the dual-valued integral. -/
private theorem dual_integral_eq_of_evaluations
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ν : VectorMeasure Ω (StrongDual ℝ E))
    (H : Ω → StrongDual ℝ E) (hH : Integrable H μ)
    (hscalar : ∀ (u : E) (A : Set Ω), MeasurableSet A →
      (ν A) u = ∫ x in A, (H x) u ∂μ) :
    ∀ A, MeasurableSet A → ν A = ∫ x in A, H x ∂μ := by
  intro A hA
  apply ContinuousLinearMap.ext
  intro u
  calc
    (ν A) u = ∫ x in A, (H x) u ∂μ := hscalar u A hA
    _ = (∫ x in A, H x ∂μ) u := by
      change (∫ x in A, dualEvaluation u (H x) ∂μ) =
        dualEvaluation u (∫ x in A, H x ∂μ)
      have hHA : Integrable H (μ.restrict A) := hH.restrict
      exact (dualEvaluation u).integral_comp_comm hHA

/-- Domination gives the absolute continuity needed for the scalar
Radon–Nikodým theorem. -/
private theorem dominated_signed_measure_rnDeriv_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : SignedMeasure Ω) (C : ℝ)
    (hdom : ∀ A, MeasurableSet A → |s A| ≤ C * μ.real A) :
    μ.withDensityᵥ (s.rnDeriv μ) = s := by
  have hzero (A : Set Ω) (hA : MeasurableSet A) (hμA : μ A = 0) :
      s A = 0 := by
    have hb := hdom A hA
    have hm : μ.real A = 0 := by
      simp [measureReal_def, hμA]
    rw [hm, mul_zero] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  intro A hA
  by_cases hAm : MeasurableSet A
  · apply hzero A hAm
    simpa [hAm] using hA
  · exact s.not_measurable hAm

/-- A scalar density inherits a uniform absolute-value bound from the
corresponding bounds on all its set integrals. -/
private theorem ae_abs_le_of_setIntegral_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hg : Integrable g μ) (C : ℝ)
    (hbound : ∀ A, MeasurableSet A →
      |∫ x in A, g x ∂μ| ≤ C * μ.real A) :
    ∀ᵐ x ∂μ, |g x| ≤ C := by
  have hu : g ≤ᵐ[μ] fun _ => C := by
    apply ae_le_of_forall_setIntegral_le hg (integrable_const C)
    intro A hA hfin
    calc
      (∫ x in A, g x ∂μ) ≤ |∫ x in A, g x ∂μ| := le_abs_self _
      _ ≤ C * μ.real A := hbound A hA
      _ = ∫ _ in A, C ∂μ := by
        simp [measureReal_def, mul_comm]
  have hl : (fun _ : Ω => -C) ≤ᵐ[μ] g := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-C)) hg
    intro A hA hfin
    calc
      (∫ _ in A, -C ∂μ) = -(C * μ.real A) := by
        simp [measureReal_def, mul_comm]
      _ ≤ ∫ x in A, g x ∂μ := (abs_le.mp (hbound A hA)).1
  filter_upwards [hu, hl] with x hx hnx
  exact abs_le.mpr ⟨hnx, hx⟩

/-- Uniqueness of scalar densities gives additivity almost everywhere,
with a null set that may initially depend on the two vectors. -/
private theorem scalar_densities_ae_add
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : VectorMeasure Ω (StrongDual ℝ E))
    (g : E → Ω → ℝ)
    (hg : ∀ u, Integrable (g u) μ)
    (hscalar : ∀ (u : E) (A : Set Ω), MeasurableSet A →
      (ν A) u = ∫ x in A, g u x ∂μ)
    (u v : E) :
    g (u + v) =ᵐ[μ] fun x => g u x + g v x := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hfin
    exact (hg (u + v)).restrict
  · intro A hA hfin
    exact ((hg u).add (hg v)).restrict
  · intro A hA hfin
    calc
      (∫ x in A, g (u + v) x ∂μ) = (ν A) (u + v) :=
        (hscalar (u + v) A hA).symm
      _ = (ν A) u + (ν A) v := (ν A).map_add u v
      _ = (∫ x in A, g u x ∂μ) + ∫ x in A, g v x ∂μ := by
        rw [hscalar u A hA, hscalar v A hA]
      _ = ∫ x in A, g u x + g v x ∂μ :=
        (integral_add (hg u).restrict (hg v).restrict).symm

/-- The scalar family is almost everywhere nonexpansive for each fixed
pair of vectors. -/
private theorem scalar_family_ae_sub_bound
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (g : E → Ω → ℝ)
    (hgbound : ∀ u, ∀ᵐ x ∂μ, |g u x| ≤ ‖u‖)
    (hgadd : ∀ u v, g (u + v) =ᵐ[μ] fun x => g u x + g v x)
    (u v : E) :
    ∀ᵐ x ∂μ, |g u x - g v x| ≤ ‖u - v‖ := by
  filter_upwards [hgbound (u - v), hgadd v (u - v)] with x hb ha
  have huv : v + (u - v) = u := by abel
  rw [huv] at ha
  have heq : g u x - g v x = g (u - v) x := by
    linarith
  rw [heq]
  exact hb

/-- Agreement with a dual-valued function propagates along any convergent
sequence of vectors. This will extend agreement on a dense subgroup to all
of the original space. -/
private theorem scalar_family_ae_eval_of_tendsto
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (g : E → Ω → ℝ)
    (hgbound : ∀ u, ∀ᵐ x ∂μ, |g u x| ≤ ‖u‖)
    (hgadd : ∀ u v, g (u + v) =ᵐ[μ] fun x => g u x + g v x)
    (H : Ω → StrongDual ℝ E) (u : E) (v : ℕ → E)
    (hv : Filter.Tendsto v Filter.atTop (𝓝 u))
    (heq : ∀ n, (fun x => (H x) (v n)) =ᵐ[μ] g (v n)) :
    (fun x => (H x) u) =ᵐ[μ] g u := by
  have hb : ∀ᵐ x ∂μ, ∀ n : ℕ,
      |g (v n) x - g u x| ≤ ‖v n - u‖ :=
    ae_all_iff.mpr fun n =>
      scalar_family_ae_sub_bound μ g hgbound hgadd (v n) u
  have he : ∀ᵐ x ∂μ, ∀ n : ℕ, (H x) (v n) = g (v n) x :=
    ae_all_iff.mpr heq
  filter_upwards [hb, he] with x hbx hex
  have hl : Filter.Tendsto
      (fun n => |(H x) (v n) - g u x|)
      Filter.atTop (𝓝 |(H x) u - g u x|) := by
    exact ((((H x).continuous.tendsto u).comp hv).sub
      tendsto_const_nhds).abs
  have hr : Filter.Tendsto
      (fun n => ‖v n - u‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using
      (hv.sub (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ => u) Filter.atTop (𝓝 u))).norm
  have hle : |(H x) u - g u x| ≤ 0 := by
    apply le_of_tendsto_of_tendsto hl hr
    exact Filter.Eventually.of_forall fun n => by
      change |(H x) (v n) - g u x| ≤ ‖v n - u‖
      rw [hex n]
      exact hbx n
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- On a countable additive subgroup, take one common conull set for
additivity and the norm bounds. Setting the functions to zero elsewhere
gives everywhere-defined nonexpansive additive maps.

Only additivity is needed here: continuous additive extensions to real
vector spaces are automatically real-linear. -/
private theorem countable_additive_scalar_models
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (g : E → Ω → ℝ)
    (hgbound : ∀ u, ∀ᵐ x ∂μ, |g u x| ≤ ‖u‖)
    (hgadd : ∀ u v, g (u + v) =ᵐ[μ] fun x => g u x + g v x)
    (D : AddSubgroup E) [Countable D] :
    ∃ F : Ω → (D →+ ℝ),
      (∀ x u, ‖F x u‖ ≤ ‖u‖) ∧
      (∀ x, LipschitzWith 1 (F x)) ∧
      ∀ u : D, (fun x => F x u) =ᵐ[μ] g (u : E) := by
  classical
  let Good : Ω → Prop := fun x =>
    (∀ u : D, |g (u : E) x| ≤ ‖u‖) ∧
    ∀ u v : D, g ((u + v : D) : E) x =
      g (u : E) x + g (v : E) x
  have hgood : ∀ᵐ x ∂μ, Good x := by
    have hb : ∀ᵐ x ∂μ, ∀ u : D, |g (u : E) x| ≤ ‖u‖ :=
      ae_all_iff.mpr fun u => hgbound (u : E)
    have ha : ∀ᵐ x ∂μ, ∀ u v : D,
        g ((u + v : D) : E) x = g (u : E) x + g (v : E) x :=
      ae_all_iff.mpr fun u =>
        ae_all_iff.mpr fun v => hgadd (u : E) (v : E)
    exact hb.and ha
  let F : Ω → (D →+ ℝ) := fun x =>
    if hx : Good x then
      { toFun := fun u => g (u : E) x
        map_zero' := by
          have hz := hx.2 (0 : D) (0 : D)
          simp only [zero_add] at hz
          change g (0 : E) x = g (0 : E) x + g (0 : E) x at hz
          change g (0 : E) x = 0
          linarith
        map_add' := fun u v => hx.2 u v }
    else 0
  have hFbound (x : Ω) (u : D) : ‖F x u‖ ≤ ‖u‖ := by
    by_cases hx : Good x
    · dsimp only [F]
      rw [dite_eq_left hx]
      change ‖g (u : E) x‖ ≤ ‖u‖
      simpa only [Real.norm_eq_abs] using hx.1 u
    · simp [F, hx]
  refine ⟨F, hFbound, ?_, ?_⟩
  · intro x
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    calc
      dist (F x u) (F x v) = ‖F x (u - v)‖ := by
        rw [dist_eq_norm, map_sub]
      _ ≤ ‖u - v‖ := hFbound x (u - v)
      _ = ((1 : ℝ≥0) : ℝ) * dist u v := by
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  · intro u
    filter_upwards [hgood] with x hx
    simp only [F, dite_eq_left hx]
    rfl

/-- A separable normed space has a countable dense additive subgroup. -/
private theorem exists_countable_dense_subgroup (E : Type*) [NormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ D : AddSubgroup E, Countable D ∧ Dense (D : Set E) := by
  let φ : (ℕ →₀ ℤ) →ₗ[ℤ] E := Finsupp.linearCombination ℤ (TopologicalSpace.denseSeq E)
  refine ⟨φ.toAddMonoidHom.range, (countable_range φ).to_subtype, ?_⟩
  refine (TopologicalSpace.denseRange_denseSeq E).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨Finsupp.single n 1, by simp [φ]⟩

/-- A bounded additive functional on a dense subgroup extends to a continuous linear functional. -/
private theorem exists_dual_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : AddSubgroup E) (hD : Dense (D : Set E)) (φ : D →+ ℝ) (hφ : ∀ u, ‖φ u‖ ≤ ‖u‖) :
    ∃ ψ : StrongDual ℝ E, ‖ψ‖ ≤ 1 ∧ ∀ u : D, ψ (u : E) = φ u := by
  classical
  let f : E → ℝ := fun u => if h : u ∈ D then φ ⟨u, h⟩ else 0
  have hfD (u : D) : f u = φ u := by simp only [f, dite_eq_left u.2]
  have hf : LipschitzOnWith 1 f (D : Set E) := LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
    have h := hφ (⟨u, hu⟩ - ⟨v, hv⟩)
    rw [map_sub, ← hfD, ← hfD] at h
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact h
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hgD (u : D) : g u = φ u := by rw [← hfg u.2, hfD]
  have hadd (u v : E) : g (u + v) = g u + g v := by
    have h : (fun p : E × E => g (p.1 + p.2)) = fun p => g p.1 + g p.2 := by
      refine Continuous.ext_on (hD.prod hD) (hg.continuous.comp (by fun_prop))
        ((hg.continuous.comp continuous_fst).add (hg.continuous.comp continuous_snd)) ?_
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      have h1 := φ.map_add ⟨p, hp⟩ ⟨q, hq⟩
      rw [← hgD, ← hgD, ← hgD] at h1
      exact h1
    exact congrFun h (u, v)
  let ψ : StrongDual ℝ E := (AddMonoidHom.mk' g hadd).toRealLinearMap hg.continuous
  have hψ (u : E) : ψ u = g u := rfl
  refine ⟨ψ, ψ.opNorm_le_bound zero_le_one fun u => ?_, fun u => (hψ u).trans (hgD u)⟩
  have h := hg.dist_le_mul u 0
  have h0 : g 0 = 0 := by rw [← hψ, map_zero]
  rw [h0, dist_zero_right, dist_zero_right, NNReal.coe_one] at h
  rwa [hψ]

/-- The norm of a functional is determined by its values on a dense set. -/
private theorem dual_norm_le_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Dense D) (φ : StrongDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ‖φ‖ ≤ r ↔ ∀ u : D, ‖φ u‖ ≤ r * ‖(u : E)‖ := by
  refine ⟨fun h u => (φ.le_opNorm _).trans (by gcongr), fun h => φ.opNorm_le_bound hr fun u => ?_⟩
  have hcl : IsClosed {u : E | ‖φ u‖ ≤ r * ‖u‖} := isClosed_le (by fun_prop) (by fun_prop)
  have hsub : closure D ⊆ {u : E | ‖φ u‖ ≤ r * ‖u‖} := closure_minimal (fun u hu => h ⟨u, hu⟩) hcl
  exact hsub (hD u)

/-- A map into a separable dual whose values at a countable dense set of vectors are almost
everywhere measurable is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_of_dense_evaluations {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → StrongDual ℝ E)
    {D : Set E} [Countable D] (hD : Dense D) (hH : ∀ u : D, AEMeasurable (fun x => H x u) μ) :
    AEStronglyMeasurable H μ := by
  borelize (StrongDual ℝ E)
  have hball (φ : StrongDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
      NullMeasurableSet (H ⁻¹' Metric.closedBall φ r) μ := by
    have heq : H ⁻¹' Metric.closedBall φ r =
        ⋂ u : D, {x | ‖H x u - φ u‖ ≤ r * ‖(u : E)‖} := by
      ext x
      rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, dual_norm_le_iff hD _ hr, mem_iInter]
      rfl
    rw [heq]
    exact NullMeasurableSet.iInter fun u =>
      nullMeasurableSet_le ((hH u).sub aemeasurable_const).norm aemeasurable_const
  let d := TopologicalSpace.denseSeq (StrongDual ℝ E)
  have hopen (U : Set (StrongDual ℝ E)) (hU : IsOpen U) : NullMeasurableSet (H ⁻¹' U) μ := by
    let I : Set (ℕ × ℕ) := {p | Metric.closedBall (d p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
    have heq : H ⁻¹' U = ⋃ p ∈ I, H ⁻¹' Metric.closedBall (d p.1) (1 / ((p.2 : ℝ) + 1)) := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop]
      refine ⟨fun hx => ?_, fun ⟨p, hp, hx⟩ => hp hx⟩
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU _ hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (StrongDual ℝ E)).exists_dist_lt
        (H x) hmpos
      refine ⟨(k, m), fun y hy => hεU ?_, Metric.mem_closedBall.mpr hk.le⟩
      have h1 := Metric.mem_closedBall.mp hy
      have h2 := dist_triangle y (d k) (H x)
      rw [dist_comm (d k)] at h2
      exact Metric.mem_ball.mpr (by linarith)
    rw [heq]
    exact NullMeasurableSet.biUnion (to_countable I) fun p _ => hball _ (by positivity)
  refine aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨fun s hs => ?_, univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
      Filter.Eventually.of_forall fun _ => mem_univ _⟩
  exact @measurable_of_isOpen (StrongDual ℝ E) (NullMeasurableSpace Ω μ) _ _ _ _ H hopen s hs

/-- A bounded and almost everywhere linear family of scalar functions consists of the evaluations
of one strongly measurable function with values in the dual. -/
private theorem assemble_bounded_dual_density
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    (g : E → Ω → ℝ)
    (hgmeas : ∀ u, Measurable (g u))
    (hgbound : ∀ u, ∀ᵐ x ∂μ, |g u x| ≤ ‖u‖)
    (hgadd : ∀ u v, g (u + v) =ᵐ[μ] fun x => g u x + g v x) :
    ∃ H : Ω → StrongDual ℝ E,
      AEStronglyMeasurable H μ ∧
      (∀ᵐ x ∂μ, ‖H x‖ ≤ 1) ∧
      ∀ u, (fun x => (H x) u) =ᵐ[μ] g u := by
  have := separableSpace_of_dual E
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense_subgroup E
  obtain ⟨F, hFb, -, hFg⟩ := countable_additive_scalar_models μ g hgbound hgadd D
  choose H hHb hHF using fun x => exists_dual_extension D hD (F x) (hFb x)
  have hHg (u : D) : (fun x => (H x) (u : E)) =ᵐ[μ] g (u : E) := by
    filter_upwards [hFg u] with x hx
    rw [hHF x u, hx]
  have hDc' : Countable (D : Set E) := hDc
  refine ⟨H, aestronglyMeasurable_of_dense_evaluations μ H hD fun u =>
    ⟨g (u : E), hgmeas _, hHg u⟩, Filter.Eventually.of_forall hHb, fun u => ?_⟩
  obtain ⟨v, hvD, hv⟩ := mem_closure_iff_seq_limit.mp (hD u)
  exact scalar_family_ae_eval_of_tendsto μ g hgbound hgadd H u v hv fun n => hHg ⟨v n, hvD n⟩

/-- The remaining construction: simultaneous scalar Radon–Nikodým densities
assemble into an a.e. strongly measurable, norm-bounded dual-valued function. -/
private theorem exists_ae_bounded_dual_density_of_scalar_measures
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : VectorMeasure Ω (StrongDual ℝ E))
    (s : E → SignedMeasure Ω)
    (hs : ∀ (u : E) (A : Set Ω), s u A = (ν A) u)
    (hdom : ∀ (u : E) (A : Set Ω), MeasurableSet A →
      |s u A| ≤ ‖u‖ * μ.real A) :
    ∃ H : Ω → StrongDual ℝ E,
      AEStronglyMeasurable H μ ∧
      (∀ᵐ x ∂μ, ‖H x‖ ≤ 1) ∧
      ∀ (u : E) (A : Set Ω), MeasurableSet A →
        s u A = ∫ x in A, (H x) u ∂μ := by
  let g : E → Ω → ℝ := fun u => (s u).rnDeriv μ
  have hgmeas (u : E) : Measurable (g u) :=
    (s u).measurable_rnDeriv μ
  have hgint (u : E) : Integrable (g u) μ :=
    (s u).integrable_rnDeriv μ
  have hgset (u : E) (A : Set Ω) (hA : MeasurableSet A) :
      s u A = ∫ x in A, g u x ∂μ := by
    have hrn : μ.withDensityᵥ (g u) = s u :=
      dominated_signed_measure_rnDeriv_eq μ (s u) ‖u‖ (hdom u)
    calc
      s u A = μ.withDensityᵥ (g u) A :=
        congrArg (fun t : SignedMeasure Ω => t A) hrn.symm
      _ = ∫ x in A, g u x ∂μ :=
        withDensityᵥ_apply (hgint u) hA
  have hgscalar (u : E) (A : Set Ω) (hA : MeasurableSet A) :
      (ν A) u = ∫ x in A, g u x ∂μ :=
    (hs u A).symm.trans (hgset u A hA)
  have hgbound (u : E) : ∀ᵐ x ∂μ, |g u x| ≤ ‖u‖ := by
    apply ae_abs_le_of_setIntegral_bound μ (g u) (hgint u) ‖u‖
    intro A hA
    rw [← hgset u A hA]
    exact hdom u A hA
  have hgadd (u v : E) :
      g (u + v) =ᵐ[μ] fun x => g u x + g v x :=
    scalar_densities_ae_add μ ν g hgint hgscalar u v
  obtain ⟨H, hHm, hHb, hHg⟩ :=
    assemble_bounded_dual_density E μ g hgmeas hgbound hgadd
  refine ⟨H, hHm, hHb, ?_⟩
  intro u A hA
  calc
    s u A = ∫ x in A, g u x ∂μ := hgset u A hA
    _ = ∫ x in A, (H x) u ∂μ := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (hHg u).symm

/-- A separable dual space has the Radon–Nikodým property. -/
theorem hasRNP_of_separable_dual.{w, u} (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] : HasRNP.{w} (StrongDual ℝ E) := by
  classical
  intro Ω _ μ _ ν hν
  choose s hs hsdom using
    (fun u : E => exists_dominated_scalar_measure μ ν hν u)
  obtain ⟨H, hHm, hHb, hHs⟩ :=
    exists_ae_bounded_dual_density_of_scalar_measures E μ ν s hs hsdom
  have hHi : Integrable H μ :=
    integrable_dual_of_ae_norm_le_one μ H hHm hHb
  refine ⟨H, hHi, dual_integral_eq_of_evaluations μ ν H hHi ?_⟩
  intro u A hA
  exact (hs u A).symm.trans (hHs u A hA)

end BruckLeftReversible
