-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The Radon–Nikodým property gives derivatives of Lipschitz curves

Proposition B.1(1) of the paper. The increments of the curve define a vector measure of bounded
variation, which Lebesgue measure dominates, and Lebesgue's differentiation theorem applies to its
density.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set

private noncomputable def unitIntervalClamp (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private lemma unitIntervalClamp_mem (t : ℝ) :
    unitIntervalClamp t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma unitIntervalClamp_eq_of_mem {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    unitIntervalClamp t = t := by
  simp only [unitIntervalClamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma unitIntervalClamp_eq_zero {t : ℝ} (ht : t ≤ 0) :
    unitIntervalClamp t = 0 := by
  exact max_eq_left ((min_le_right (1 : ℝ) t).trans ht)

private lemma unitIntervalClamp_eq_one {t : ℝ} (ht : 1 ≤ t) :
    unitIntervalClamp t = 1 := by
  simp [unitIntervalClamp, min_eq_left ht]

private lemma unitIntervalClamp_dist_le (s t : ℝ) :
    dist (unitIntervalClamp s) (unitIntervalClamp t) ≤ dist s t := by
  have hp : s - t ≤ |s - t| := le_abs_self _
  have hn : -(s - t) ≤ |s - t| := neg_le_abs _
  simp only [Real.dist_eq, unitIntervalClamp]
  rw [abs_le]
  constructor <;>
    simp only [max_def, min_def] <;>
    split_ifs <;>
    linarith

private lemma unitIntervalClamp_monotone :
    Monotone unitIntervalClamp := by
  intro s t hst
  exact max_le_max le_rfl (min_le_min le_rfl hst)

private lemma unitIntervalClamp_boundedVariation :
    BoundedVariationOn unitIntervalClamp (univ : Set ℝ) := by
  have hm : MonotoneOn unitIntervalClamp (univ : Set ℝ) := by
    intro s hs t ht hst
    exact unitIntervalClamp_monotone hst
  apply hm.boundedVariationOn (C := (1 : ℝ))
  intro t ht
  rw [abs_of_nonneg (unitIntervalClamp_mem t).1]
  exact (unitIntervalClamp_mem t).2

private lemma unitIntervalClamp_eVariationOn_Icc (a b : ℝ) :
    eVariationOn unitIntervalClamp (Icc a b) =
      ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) := by
  simpa only [univ_inter] using
    (unitIntervalClamp_monotone.monotoneOn (univ : Set ℝ)).eVariationOn_eq
      (mem_univ a) (mem_univ b)

private lemma unitIntervalClamp_sub_of_le {a b : ℝ} (hab : a ≤ b) :
    unitIntervalClamp b - unitIntervalClamp a =
      max 0 (min b 1 - max a 0) := by
  simp only [unitIntervalClamp, min_def, max_def]
  split_ifs <;> linarith

private lemma unitIntervalClamp_ofReal_sub_of_le {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) =
      ENNReal.ofReal (min b 1 - max a 0) := by
  rw [unitIntervalClamp_sub_of_le hab]
  rcases le_total 0 (min b 1 - max a 0) with hd | hd
  · rw [max_eq_right hd]
  · rw [max_eq_left hd, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hd]

private lemma unitIntervalExtension_lipschitz
    {X : Type*} [NormedAddCommGroup X]
    {γ : ℝ → X} {L : NNReal}
    (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    LipschitzWith L (fun t => γ (unitIntervalClamp t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  calc
    dist (γ (unitIntervalClamp s)) (γ (unitIntervalClamp t)) ≤
        (L : ℝ) * dist (unitIntervalClamp s) (unitIntervalClamp t) := by
      exact hγ.dist_le_mul
        (unitIntervalClamp s) (unitIntervalClamp_mem s)
        (unitIntervalClamp t) (unitIntervalClamp_mem t)
    _ ≤ (L : ℝ) * dist s t :=
      mul_le_mul_of_nonneg_left (unitIntervalClamp_dist_le s t) L.property

private lemma comp_unitIntervalClamp_eq_of_constant_tails
    {X : Type*} (g : ℝ → X)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0)
    (hright : ∀ t : ℝ, 1 ≤ t → g t = g 1) :
    g ∘ unitIntervalClamp = g := by
  funext t
  change g (unitIntervalClamp t) = g t
  by_cases ht0 : t ≤ 0
  · rw [unitIntervalClamp_eq_zero ht0, hleft t ht0]
  by_cases ht1 : 1 ≤ t
  · rw [unitIntervalClamp_eq_one ht1, hright t ht1]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [unitIntervalClamp_eq_of_mem ht]

private lemma boundedVariation_of_lipschitz_constant_tails
    {X : Type*} [NormedAddCommGroup X]
    (g : ℝ → X) (L : NNReal)
    (hg : LipschitzWith L g)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0)
    (hright : ∀ t : ℝ, 1 ≤ t → g t = g 1) :
    BoundedVariationOn g (univ : Set ℝ) := by
  have hgu : LipschitzOnWith L g (univ : Set ℝ) :=
    hg.lipschitzOnWith
  have hcomp :
      BoundedVariationOn (g ∘ unitIntervalClamp) (univ : Set ℝ) := by
    exact hgu.comp_boundedVariationOn
      (show MapsTo unitIntervalClamp (univ : Set ℝ) (univ : Set ℝ) from
        fun t ht => mem_univ _)
      unitIntervalClamp_boundedVariation
  rw [comp_unitIntervalClamp_eq_of_constant_tails g hleft hright] at hcomp
  exact hcomp

private lemma rightLim_eq_of_lipschitz
    {X : Type*} [NormedAddCommGroup X]
    {g : ℝ → X} {L : NNReal} (hg : LipschitzWith L g) :
    Function.rightLim g = g := by
  funext t
  exact
    (hg.continuous.continuousAt : ContinuousAt g t).continuousWithinAt.rightLim_eq

private lemma vectorMeasure_Ioc_of_lipschitz
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    {g : ℝ → X} {L : NNReal}
    (hg : LipschitzWith L g)
    (hBV : BoundedVariationOn g (univ : Set ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    hBV.vectorMeasure (Ioc a b) = g b - g a := by
  rw [hBV.vectorMeasure_Ioc hab, rightLim_eq_of_lipschitz hg]

private lemma eVariationOn_Icc_le_of_lipschitz_constant_tails
    {X : Type*} [NormedAddCommGroup X]
    (g : ℝ → X) (L : NNReal)
    (hg : LipschitzWith L g)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0)
    (hright : ∀ t : ℝ, 1 ≤ t → g t = g 1)
    (a b : ℝ) :
    eVariationOn g (Icc a b) ≤
      (L : ENNReal) *
        ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) := by
  calc
    eVariationOn g (Icc a b) =
        eVariationOn (g ∘ unitIntervalClamp) (Icc a b) := by
      rw [comp_unitIntervalClamp_eq_of_constant_tails g hleft hright]
    _ ≤ (L : ENNReal) * eVariationOn unitIntervalClamp (Icc a b) :=
      hg.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
    _ = (L : ENNReal) *
        ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) := by
      rw [unitIntervalClamp_eVariationOn_Icc]

private lemma variation_vectorMeasure_Ioc_le_clamp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    (g : ℝ → X) (L : NNReal)
    (hg : LipschitzWith L g)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0)
    (hright : ∀ t : ℝ, 1 ≤ t → g t = g 1)
    (hBV : BoundedVariationOn g (univ : Set ℝ))
    (a b : ℝ) :
    hBV.vectorMeasure.variation (Ioc a b) ≤
      (L : ENNReal) *
        ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) := by
  rw [hBV.variation_vectorMeasure_Ioc, rightLim_eq_of_lipschitz hg]
  calc
    eVariationOn g (Ioc a b) ≤ eVariationOn g (Icc a b) :=
      eVariationOn.mono g Ioc_subset_Icc_self
    _ ≤ (L : ENNReal) *
        ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) :=
      eVariationOn_Icc_le_of_lipschitz_constant_tails
        g L hg hleft hright a b

private lemma unitIntervalVolume_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  simp

private lemma unitIntervalVolume_Ioc (a b : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Ioc a b) =
      ENNReal.ofReal (min b 1 - max a 0) := by
  rw [Measure.restrict_apply measurableSet_Ioc]
  apply le_antisymm
  · calc
      volume (Ioc a b ∩ Icc (0 : ℝ) 1) ≤
          volume (Icc (max a 0) (min b 1)) := by
        apply measure_mono
        rintro x ⟨⟨hax, hxb⟩, hx0, hx1⟩
        exact ⟨max_le hax.le hx0, le_min hxb hx1⟩
      _ = ENNReal.ofReal (min b 1 - max a 0) := by
        simp
  · calc
      ENNReal.ofReal (min b 1 - max a 0) =
          volume (Ioc (max a 0) (min b 1)) := by
        simp
      _ ≤ volume (Ioc a b ∩ Icc (0 : ℝ) 1) := by
        apply measure_mono
        rintro x ⟨hxlow, hxhigh⟩
        exact
          ⟨⟨(le_max_left _ _).trans_lt hxlow,
              hxhigh.trans (min_le_left _ _)⟩,
            ⟨((le_max_right _ _).trans_lt hxlow).le,
              hxhigh.trans (min_le_right _ _)⟩⟩

/-- The distribution function of a finite measure on the line is right continuous. -/
private lemma continuousWithinAt_measureReal_Iic (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    ContinuousWithinAt (fun y => ρ.real (Iic y)) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hInter : (⋂ r > x, Iic r) = Iic x := by
    ext y
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun hy => le_of_forall_gt_imp_ge_of_dense hy, fun hy r hr => hy.trans hr.le⟩
  have hlim := tendsto_measure_biInter_gt (μ := ρ) (s := fun r : ℝ => Iic r) (a := x)
    (fun r _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.mpr hij)
    ⟨x + 1, by simp, measure_ne_top _ _⟩
  rw [hInter] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

/-- Comparison of two finite measures on half-open intervals gives comparison of the measures: the
difference of the distribution functions is a Stieltjes function. -/
private lemma measure_le_of_Ioc_le (ρ τ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure τ]
    (hintervals : ∀ a b : ℝ, a ≤ b → ρ (Ioc a b) ≤ τ (Ioc a b)) : ρ ≤ τ := by
  have hdiff (σ : Measure ℝ) [IsFiniteMeasure σ] {a b : ℝ} (hab : a ≤ b) :
      σ.real (Iic b) - σ.real (Iic a) = σ.real (Ioc a b) := by
    have hset : Ioc a b = Iic b \ Iic a := by
      ext x
      simp only [mem_Ioc, mem_sdiff, mem_Iic, not_le, and_comm]
    rw [hset, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
  have hreal {a b : ℝ} (hab : a ≤ b) : ρ.real (Ioc a b) ≤ τ.real (Ioc a b) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hintervals a b hab)
  let F : StieltjesFunction ℝ :=
    { toFun := fun x => τ.real (Iic x) - ρ.real (Iic x)
      mono' := by
        intro a b hab
        have h1 := hdiff ρ hab
        have h2 := hdiff τ hab
        have h3 := hreal hab
        change τ.real (Iic a) - ρ.real (Iic a) ≤ τ.real (Iic b) - ρ.real (Iic b)
        linarith
      right_continuous' := fun x =>
        (continuousWithinAt_measureReal_Iic τ x).sub (continuousWithinAt_measureReal_Iic ρ x) }
  have hsum : F.measure + ρ = τ := by
    symm
    refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
    symm
    have h1 := hdiff ρ hab.le
    have h2 := hdiff τ hab.le
    have h3 := hreal hab.le
    rw [Measure.add_apply, F.measure_Ioc]
    have h4 : F b - F a = τ.real (Ioc a b) - ρ.real (Ioc a b) := by
      change (τ.real (Iic b) - ρ.real (Iic b)) - (τ.real (Iic a) - ρ.real (Iic a)) = _
      linarith
    rw [h4, ← ofReal_measureReal (μ := ρ) (s := Ioc a b),
      ← ofReal_measureReal (μ := τ) (s := Ioc a b),
      ← ENNReal.ofReal_add (by linarith) measureReal_nonneg]
    congr 1
    ring
  rw [← hsum]
  exact Measure.le_add_left le_rfl

/-- Promote comparison on half-open intervals to comparison of measures. -/
private lemma measure_le_nnreal_smul_of_Ioc_le
    (ρ μ : Measure ℝ) [IsFiniteMeasure μ] (L : NNReal)
    (hintervals : ∀ a b : ℝ, a ≤ b →
      ρ (Ioc a b) ≤ ((L : ENNReal) • μ) (Ioc a b)) :
    ρ ≤ (L : ENNReal) • μ := by
  have hτ : IsFiniteMeasure ((L : ENNReal) • μ) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hρ : IsFiniteMeasure ρ := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top ((L : ENNReal) • μ) univ)⟩
    have hU : (⋃ n : ℕ, Ioc (-(n : ℝ)) n) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hmono : Monotone fun n : ℕ => Ioc (-(n : ℝ)) n := by
      intro m n hmn
      have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact Ioc_subset_Ioc (by linarith) h
    have hlim := tendsto_measure_iUnion_atTop (μ := ρ) hmono
    rw [hU] at hlim
    refine le_of_tendsto' hlim fun n => ?_
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (hintervals _ _ (by linarith)).trans (measure_mono (subset_univ _))
  exact measure_le_of_Ioc_le ρ _ hintervals

/-- Convert domination of variation into the real-valued norm estimate for RNP. -/
private lemma norm_vectorMeasure_le_of_variation_le
    {X : Type*} [NormedAddCommGroup X]
    (ν : VectorMeasure ℝ X) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (L : NNReal)
    (hdom : ν.variation ≤ (L : ENNReal) • μ)
    (E : Set ℝ) : ‖ν E‖ ≤ (L : ℝ) * μ.real E := by
  have hbound : ‖ν E‖ₑ ≤ (L : ENNReal) * μ E := by
    calc
      ‖ν E‖ₑ ≤ ν.variation E := ν.enorm_measure_le_variation E
      _ ≤ ((L : ENNReal) • μ) E := by
        exact hdom E
      _ = (L : ENNReal) * μ E := by
        simp only [Measure.smul_apply, smul_eq_mul]
  have hfinite : (L : ENNReal) * μ E ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ E)
  simpa [ENNReal.toReal_mul, Measure.real] using
    (ENNReal.toReal_mono hfinite hbound)

/-- Apply the RNP after normalization by `(L + 1)⁻¹`. -/
private theorem exists_density_of_hasRNP_of_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasRNP.{0} X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : VectorMeasure ℝ X) (L : NNReal)
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ (L : ℝ) * μ.real E) :
    ∃ H : ℝ → X, Integrable H μ ∧
      ∀ E, MeasurableSet E →
        ν E = ((L : ℝ) + 1) • ∫ x in E, H x ∂μ := by
  let c : ℝ := (L : ℝ) + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hLc : (L : ℝ) ≤ c := by
    dsimp [c]
    linarith
  let ν' : VectorMeasure ℝ X := c⁻¹ • ν
  have hν' : ∀ E, MeasurableSet E → ‖ν' E‖ ≤ μ.real E := by
    intro E hE
    have hμ : 0 ≤ μ.real E := ENNReal.toReal_nonneg
    change ‖c⁻¹ • ν E‖ ≤ μ.real E
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    calc
      c⁻¹ * ‖ν E‖ ≤ c⁻¹ * ((L : ℝ) * μ.real E) :=
        mul_le_mul_of_nonneg_left (hν E hE) (le_of_lt (inv_pos.mpr hc))
      _ ≤ c⁻¹ * (c * μ.real E) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLc hμ)
          (le_of_lt (inv_pos.mpr hc))
      _ = μ.real E := by
        simp [hc0]
  obtain ⟨H, hH, hHE⟩ := h ℝ μ ν' hν'
  refine ⟨H, hH, ?_⟩
  intro E hE
  have heq := hHE E hE
  change c⁻¹ • ν E = ∫ x in E, H x ∂μ at heq
  change ν E = c • ∫ x in E, H x ∂μ
  rw [← heq, smul_smul]
  simp [hc0]

/-- Differentiate a curve represented by integrals of a density on `[0,1]`. -/
private theorem ae_differentiableWithinAt_of_interval_density
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    (g H : ℝ → X) (c : ℝ)
    (hH : Integrable H (volume.restrict (Icc (0 : ℝ) 1)))
    (hincrements : ∀ t ∈ Icc (0 : ℝ) 1,
      g t - g 0 =
        c • ∫ x in Ioc (0 : ℝ) t, H x
          ∂(volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      DifferentiableWithinAt ℝ g (Icc 0 1) t := by
  have hHcc : IntegrableOn H (Icc (0 : ℝ) 1) volume := hH
  have hHinterval : IntervalIntegrable H volume (0 : ℝ) 1 := by
    apply intervalIntegrable_iff.mpr
    simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      hHcc.mono_set
        (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1)
  have hrep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g t = c • (∫ x in (0 : ℝ)..t, H x) + g 0 := by
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨hx.1.le, hx.2.trans ht.2⟩
    have hrestrict :
        (∫ x in Ioc (0 : ℝ) t, H x
          ∂(volume.restrict (Icc (0 : ℝ) 1))) =
        ∫ x in Ioc (0 : ℝ) t, H x := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub]
    have heq := hincrements t ht
    rw [hrestrict] at heq
    rw [intervalIntegral.integral_of_le ht.1]
    exact sub_eq_iff_eq_add.mp heq
  have hzero : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
    simp
  filter_upwards
    [ae_restrict_of_ae hHinterval.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with t hdt ht
  have ht' : t ∈ uIcc (0 : ℝ) 1 := by
    simpa using ht
  have hdiff :
      DifferentiableAt ℝ
        (fun u : ℝ => c • (∫ x in (0 : ℝ)..u, H x) + g 0) t :=
    ((hdt ht' 0 hzero).differentiableAt.const_smul c).add_const (g 0)
  apply hdiff.differentiableWithinAt.congr
  · intro u hu
    exact hrep u hu
  · exact hrep t ht

/--
The remaining analytic step for a globally Lipschitz curve constant outside `[0,1]`.

The bounded-variation vector measure has increments `g b - g a`. Its variation
on `(a,b]` is bounded by `L` times the restricted volume of that interval.
The remaining steps are measure domination, normalized RNP, and differentiation
of the resulting interval-integral representation.
-/
private theorem ae_differentiableWithinAt_of_hasRNP_constant_tails
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : HasRNP.{0} X) (g : ℝ → X) (L : NNReal)
    (hg : LipschitzWith L g)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0)
    (hright : ∀ t : ℝ, 1 ≤ t → g t = g 1) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      DifferentiableWithinAt ℝ g (Icc 0 1) t := by
  have hBV : BoundedVariationOn g (univ : Set ℝ) :=
    boundedVariation_of_lipschitz_constant_tails g L hg hleft hright
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := unitIntervalVolume_isProbabilityMeasure
  let ν : VectorMeasure ℝ X := hBV.vectorMeasure
  have hincrements :
      ∀ a b : ℝ, a ≤ b → ν (Ioc a b) = g b - g a := by
    intro a b hab
    exact vectorMeasure_Ioc_of_lipschitz hg hBV hab
  have hvariation :
      ∀ a b : ℝ, ν.variation (Ioc a b) ≤
        (L : ENNReal) *
          ENNReal.ofReal (unitIntervalClamp b - unitIntervalClamp a) := by
    intro a b
    exact variation_vectorMeasure_Ioc_le_clamp
      g L hg hleft hright hBV a b
  have hvariation_length :
      ∀ a b : ℝ, a ≤ b →
        ν.variation (Ioc a b) ≤
          (L : ENNReal) * ENNReal.ofReal (min b 1 - max a 0) := by
    intro a b hab
    simpa only [unitIntervalClamp_ofReal_sub_of_le hab] using hvariation a b
  have hvariation_intervals :
      ∀ a b : ℝ, a ≤ b →
        ν.variation (Ioc a b) ≤ ((L : ENNReal) • μ) (Ioc a b) := by
    intro a b hab
    simpa only [Measure.smul_apply, smul_eq_mul, μ, unitIntervalVolume_Ioc]
      using hvariation_length a b hab
  have hdom : ν.variation ≤ (L : ENNReal) • μ :=
    measure_le_nnreal_smul_of_Ioc_le ν.variation μ L hvariation_intervals
  have hnorm :
      ∀ E, MeasurableSet E → ‖ν E‖ ≤ (L : ℝ) * μ.real E := by
    intro E _
    exact norm_vectorMeasure_le_of_variation_le ν μ L hdom E
  obtain ⟨H, hH, hHE⟩ :=
    exists_density_of_hasRNP_of_norm_le h μ ν L hnorm
  refine ae_differentiableWithinAt_of_interval_density
    g H ((L : ℝ) + 1) hH ?_
  intro t ht
  rw [← hincrements 0 t ht.1]
  exact hHE (Ioc (0 : ℝ) t) measurableSet_Ioc

/-- In a Banach space with the Radon–Nikodým property every Lipschitz curve on `[0,1]` is
norm-differentiable almost everywhere. -/
theorem ae_differentiable_of_hasRNP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : HasRNP.{0} X) (γ : ℝ → X) (L : NNReal)
    (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  let g : ℝ → X := fun t => γ (unitIntervalClamp t)
  have hg : LipschitzWith L g :=
    unitIntervalExtension_lipschitz hγ
  have hleft : ∀ t : ℝ, t ≤ 0 → g t = g 0 := by
    intro t ht
    change γ (unitIntervalClamp t) = γ (unitIntervalClamp 0)
    rw [unitIntervalClamp_eq_zero ht,
      unitIntervalClamp_eq_zero (show (0 : ℝ) ≤ 0 from le_rfl)]
  have hright : ∀ t : ℝ, 1 ≤ t → g t = g 1 := by
    intro t ht
    change γ (unitIntervalClamp t) = γ (unitIntervalClamp 1)
    rw [unitIntervalClamp_eq_one ht,
      unitIntervalClamp_eq_one (show (1 : ℝ) ≤ 1 from le_rfl)]
  have hd :=
    ae_differentiableWithinAt_of_hasRNP_constant_tails h g L hg hleft hright
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht hmem
  apply ht.congr
  · intro u hu
    simp only [g, unitIntervalClamp_eq_of_mem hu]
  · simp only [g, unitIntervalClamp_eq_of_mem hmem]

end BruckLeftReversible
