-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import BruckLeftReversible.Proofs.Reflexive
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic

/-!
# Alspach's map

Theorem 1.5(3) and Appendix C.4 of the paper. The set is weakly compact because it is the image of a
bounded closed convex subset of `L²[0,1]`. A fixed point `f` takes only the values `0` and `2` and
satisfies `f t = f (2t mod 1)`. So `d x = ∫₀ˣ f - x` satisfies `|d x| = |d y| / 2` for some `y`, hence
`d = 0`, and `f = 1` almost everywhere, which is impossible.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set

local notation "μ" => volume.restrict (Icc (0 : ℝ) 1)

private instance alspachMeasure_probability : IsProbabilityMeasure μ where
  measure_univ := by simp

private lemma alspach_integrable (f : L1) :
    Integrable (fun t : ℝ => f t) μ := by
  exact MeasureTheory.L1.integrable_coeFn f

private lemma alspach_coeFn_smul (a : ℝ) (f : L1) :
    (fun t : ℝ => (a • f) t) =ᵐ[μ] fun t => a * f t := by
  exact Lp.coeFn_smul a f

private lemma alspachSet_nonempty : alspachSet.Nonempty := by
  let h : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  let f : L1 := by
    exact h.toL1 (fun _ : ℝ => (1 : ℝ))
  have hf :
      (fun t : ℝ => f t) =ᵐ[μ] fun _ : ℝ => (1 : ℝ) := by
    dsimp only [f]
    exact h.coeFn_toL1
  refine ⟨f, ?_⟩
  change
    (∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 2) ∧
      (∫ t, f t ∂μ) = 1
  constructor
  · filter_upwards [hf] with t ht
    rw [ht]
    constructor <;> norm_num
  · calc
      (∫ t, f t ∂μ) = ∫ _ : ℝ, (1 : ℝ) ∂μ :=
        integral_congr_ae hf
      _ = 1 := by simp

private lemma alspachSet_convex : Convex ℝ alspachSet := by
  intro f hf g hg a b ha hb hab
  rcases hf with ⟨hf_bounds, hf_integral⟩
  rcases hg with ⟨hg_bounds, hg_integral⟩
  have hrep :
      (fun t : ℝ => (a • f + b • g) t) =ᵐ[μ]
        fun t => a * f t + b * g t := by
    filter_upwards
      [Lp.coeFn_add (a • f) (b • g),
        alspach_coeFn_smul a f, alspach_coeFn_smul b g]
      with t hadd hfa hgb
    calc
      (a • f + b • g) t = (a • f) t + (b • g) t := hadd
      _ = a * f t + b * g t := by rw [hfa, hgb]
  change
    (∀ᵐ t ∂μ, 0 ≤ (a • f + b • g) t ∧
      (a • f + b • g) t ≤ 2) ∧
      (∫ t, (a • f + b • g) t ∂μ) = 1
  constructor
  · filter_upwards [hf_bounds, hg_bounds, hrep] with t hft hgt ht
    rw [ht]
    constructor
    · exact add_nonneg (mul_nonneg ha hft.1) (mul_nonneg hb hgt.1)
    · calc
        a * f t + b * g t ≤ a * 2 + b * 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left hft.2 ha)
            (mul_le_mul_of_nonneg_left hgt.2 hb)
        _ = 2 := by nlinarith
  · calc
      (∫ t, (a • f + b • g) t ∂μ) =
          ∫ t, a * f t + b * g t ∂μ :=
        integral_congr_ae hrep
      _ = a * (∫ t, f t ∂μ) + b * (∫ t, g t ∂μ) := by
        rw [integral_add
          ((alspach_integrable f).const_mul a)
          ((alspach_integrable g).const_mul b)]
        rw [integral_const_mul, integral_const_mul]
      _ = 1 := by
        rw [hf_integral, hg_integral]
        nlinarith

private lemma alspachSet_integrable_sq {f : L1} (hf : f ∈ alspachSet) :
    Integrable (fun t : ℝ => (f t) ^ 2) μ := by
  have hsq : StronglyMeasurable (fun t : ℝ => (f t) ^ 2) := by
    have heq :
        (fun t : ℝ => (f t) ^ 2) =
          (fun t : ℝ => f t) * (fun t : ℝ => f t) := by
      funext t
      simp only [Pi.mul_apply, pow_two]
    rw [heq]
    exact (Lp.stronglyMeasurable f).mul (Lp.stronglyMeasurable f)
  refine (integrable_const (4 : ℝ)).mono' hsq.aestronglyMeasurable ?_
  filter_upwards [hf.1] with t ht
  change ‖(f t) ^ 2‖ ≤ (4 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t))]
  have hp : 0 ≤ (2 - f t) * (2 + f t) :=
    mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  nlinarith

/-- Hilbert spaces are reflexive. -/
private lemma isReflexive_of_inner (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsReflexive ℝ H := by
  intro F
  let G : StrongDual ℝ H := LinearMap.mkContinuous
    { toFun := fun y => F (InnerProductSpace.toDual ℝ H y)
      map_add' := fun y z => by rw [map_add, map_add]
      map_smul' := fun r y => by simp } ‖F‖ fun y => by
        refine (F.le_opNorm _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map]
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G, ?_⟩
  ext f
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

private lemma memLp_one_of_two (h : Lp ℝ 2 μ) : MemLp h 1 μ :=
  (Lp.memLp h).mono_exponent (by norm_num)

/-- The inclusion of `L²[0,1]` into `L¹[0,1]`. -/
private noncomputable def twoToOne : Lp ℝ 2 μ →L[ℝ] L1 := LinearMap.mkContinuous
  { toFun := fun h => (memLp_one_of_two h).toLp h
    map_add' := fun h k => by
      refine Lp.ext ?_
      filter_upwards [(memLp_one_of_two (h + k)).coeFn_toLp, (memLp_one_of_two h).coeFn_toLp,
        (memLp_one_of_two k).coeFn_toLp, Lp.coeFn_add h k,
        Lp.coeFn_add ((memLp_one_of_two h).toLp h) ((memLp_one_of_two k).toLp k)]
        with t h1 h2 h3 h4 h5
      rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
    map_smul' := fun r h => by
      refine Lp.ext ?_
      filter_upwards [(memLp_one_of_two (r • h)).coeFn_toLp, (memLp_one_of_two h).coeFn_toLp,
        Lp.coeFn_smul r h, Lp.coeFn_smul r ((memLp_one_of_two h).toLp h)] with t h1 h2 h3 h4
      rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2] } 1 fun h => by
    change ‖(memLp_one_of_two h).toLp h‖ ≤ 1 * ‖h‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma twoToOne_ae (h : Lp ℝ 2 μ) : twoToOne h =ᵐ[μ] h :=
  (memLp_one_of_two h).coeFn_toLp

private lemma alspachSet_isClosed : IsClosed alspachSet := by
  refine IsSeqClosed.isClosed fun u f hu hf => ⟨?_, ?_⟩
  · obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.mpr fun n => (hu (ns n)).1] with t h1 h2
    exact ⟨ge_of_tendsto' h1 fun n => (h2 n).1, le_of_tendsto' h1 fun n => (h2 n).2⟩
  · have h1 := (continuous_integral.tendsto f).comp hf
    have h2 : ((fun g : L1 => ∫ t, g t ∂μ) ∘ u) = fun _ => 1 := funext fun n => (hu n).2
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)

private lemma alspachSet_weaklyCompact : IsWeaklyCompact ℝ alspachSet := by
  let D : Set (Lp ℝ 2 μ) := twoToOne ⁻¹' alspachSet
  have himage : twoToOne '' D = alspachSet := by
    refine image_preimage_eq_of_subset fun f hf => ?_
    have hm : MemLp f 2 μ := MemLp.of_bound (Lp.aestronglyMeasurable f) 2 <| by
      filter_upwards [hf.1] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    exact ⟨hm.toLp f, Lp.ext ((twoToOne_ae _).trans hm.coeFn_toLp)⟩
  have hb : Bornology.IsBounded D := by
    refine isBounded_iff_forall_norm_le.mpr ⟨_, fun h hh => Lp.norm_le_of_ae_bound (C := 2)
      (by norm_num) ?_⟩
    filter_upwards [hh.1, twoToOne_ae h] with t h1 h2
    rw [h2] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact h1.2
  have hD : IsWeaklyCompact ℝ D := isWeaklyCompact_of_isReflexive (isReflexive_of_inner _) D hb
    (alspachSet_isClosed.preimage twoToOne.continuous)
    (alspachSet_convex.linear_preimage twoToOne.toLinearMap)
  have h := IsCompact.image hD (WeakSpace.map twoToOne).continuous
  rw [image_image] at h
  change IsCompact (toWeakSpace ℝ L1 '' alspachSet)
  rw [← himage, image_image]
  exact h

/-- The set `C` of Theorem 1.5(3) is nonempty, weakly compact and convex. -/
theorem alspachSet_basic :
    alspachSet.Nonempty ∧ IsWeaklyCompact ℝ alspachSet ∧ Convex ℝ alspachSet := by
  exact ⟨alspachSet_nonempty, alspachSet_weaklyCompact, alspachSet_convex⟩

private lemma alspach_scalar_low (u : ℝ) (hu : u ≤ 1) :
    min 2 (2 * u) = 2 * u ∧ max 0 (2 * u - 2) = 0 := by
  constructor
  · exact min_eq_right (by linarith)
  · exact max_eq_left (by linarith)

private lemma alspach_scalar_high (u : ℝ) (hu : 1 ≤ u) :
    min 2 (2 * u) = 2 ∧ max 0 (2 * u - 2) = 2 * u - 2 := by
  constructor
  · exact min_eq_left (by linarith)
  · exact max_eq_right (by linarith)

private lemma alspach_scalar_sum (u : ℝ) :
    min 2 (2 * u) + max 0 (2 * u - 2) = 2 * u := by
  rcases le_total u 1 with hu | hu
  · rcases alspach_scalar_low u hu with ⟨hmin, hmax⟩
    rw [hmin, hmax]
    ring
  · rcases alspach_scalar_high u hu with ⟨hmin, hmax⟩
    rw [hmin, hmax]
    ring

private lemma alspach_scalar_dist_of_le {u v : ℝ} (huv : u ≤ v) :
    |min 2 (2 * u) - min 2 (2 * v)| +
        |max 0 (2 * u - 2) - max 0 (2 * v - 2)| =
      2 * |u - v| := by
  have hmin : min 2 (2 * u) ≤ min 2 (2 * v) :=
    min_le_min le_rfl (by linarith)
  have hmax : max 0 (2 * u - 2) ≤ max 0 (2 * v - 2) :=
    max_le_max le_rfl (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hmin),
    abs_of_nonpos (sub_nonpos.mpr hmax),
    abs_of_nonpos (sub_nonpos.mpr huv)]
  linarith [alspach_scalar_sum u, alspach_scalar_sum v]

private lemma alspach_scalar_dist (u v : ℝ) :
    |min 2 (2 * u) - min 2 (2 * v)| +
        |max 0 (2 * u - 2) - max 0 (2 * v - 2)| =
      2 * |u - v| := by
  rcases le_total u v with huv | hvu
  · exact alspach_scalar_dist_of_le huv
  · simpa only [abs_sub_comm] using alspach_scalar_dist_of_le hvu

private lemma alspach_scalar_abs_sum (u : ℝ) :
    |min 2 (2 * u)| + |max 0 (2 * u - 2)| = 2 * |u| := by
  simpa using alspach_scalar_dist u 0

private lemma alspach_scalar_abs_bounds (u : ℝ) :
    |min 2 (2 * u)| ≤ 2 * |u| ∧
      |max 0 (2 * u - 2)| ≤ 2 * |u| := by
  have hsum := alspach_scalar_abs_sum u
  constructor
  · linarith [abs_nonneg (max 0 (2 * u - 2))]
  · linarith [abs_nonneg (min 2 (2 * u))]

private lemma alspach_left_integrable (f : L1) :
    Integrable (fun t : ℝ => min 2 (2 * f t)) μ := by
  have hmeas : Measurable (fun t : ℝ => min 2 (2 * f t)) :=
    measurable_const.min
      (measurable_const.mul (Lp.stronglyMeasurable f).measurable)
  refine ((alspach_integrable f).norm.const_mul 2).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [] with t
  simpa only [Real.norm_eq_abs] using (alspach_scalar_abs_bounds (f t)).1

private lemma alspach_right_integrable (f : L1) :
    Integrable (fun t : ℝ => max 0 (2 * f t - 2)) μ := by
  have hmeas : Measurable (fun t : ℝ => max 0 (2 * f t - 2)) :=
    measurable_const.max
      ((measurable_const.mul (Lp.stronglyMeasurable f).measurable).sub
        measurable_const)
  refine ((alspach_integrable f).norm.const_mul 2).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [] with t
  simpa only [Real.norm_eq_abs] using (alspach_scalar_abs_bounds (f t)).2

private lemma alspach_integral_scalar_sum (f : L1) :
    (∫ t, min 2 (2 * f t) ∂μ) +
        (∫ t, max 0 (2 * f t - 2) ∂μ) =
      2 * ∫ t, f t ∂μ := by
  calc
    (∫ t, min 2 (2 * f t) ∂μ) +
        (∫ t, max 0 (2 * f t - 2) ∂μ) =
        ∫ t, min 2 (2 * f t) + max 0 (2 * f t - 2) ∂μ :=
      (integral_add (alspach_left_integrable f)
        (alspach_right_integrable f)).symm
    _ = ∫ t, 2 * f t ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => alspach_scalar_sum (f t)
    _ = 2 * ∫ t, f t ∂μ := by rw [integral_const_mul]

private lemma alspach_integral_scalar_dist (f g : L1) :
    (∫ t, |min 2 (2 * f t) - min 2 (2 * g t)| ∂μ) +
        (∫ t, |max 0 (2 * f t - 2) - max 0 (2 * g t - 2)| ∂μ) =
      2 * ∫ t, |f t - g t| ∂μ := by
  have hleft :
      Integrable (fun t : ℝ => |min 2 (2 * f t) - min 2 (2 * g t)|) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      ((alspach_left_integrable f).sub (alspach_left_integrable g)).norm
  have hright :
      Integrable
        (fun t : ℝ => |max 0 (2 * f t - 2) - max 0 (2 * g t - 2)|) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      ((alspach_right_integrable f).sub (alspach_right_integrable g)).norm
  calc
    (∫ t, |min 2 (2 * f t) - min 2 (2 * g t)| ∂μ) +
        (∫ t, |max 0 (2 * f t - 2) - max 0 (2 * g t - 2)| ∂μ) =
        ∫ t, |min 2 (2 * f t) - min 2 (2 * g t)| +
          |max 0 (2 * f t - 2) - max 0 (2 * g t - 2)| ∂μ :=
      (integral_add hleft hright).symm
    _ = ∫ t, 2 * |f t - g t| ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => alspach_scalar_dist (f t) (g t)
    _ = 2 * ∫ t, |f t - g t| ∂μ := by rw [integral_const_mul]

private lemma alspach_scalar_square_defect (u : ℝ) :
    (1 / 2 : ℝ) *
          ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) -
        u ^ 2 =
      if u ≤ 1 then u ^ 2 else (2 - u) ^ 2 := by
  split_ifs with hu
  · rcases alspach_scalar_low u hu with ⟨hmin, hmax⟩
    rw [hmin, hmax]
    ring
  · rcases alspach_scalar_high u (by linarith) with ⟨hmin, hmax⟩
    rw [hmin, hmax]
    ring

private lemma alspach_scalar_square_defect_nonneg (u : ℝ) :
    0 ≤
      (1 / 2 : ℝ) *
          ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) -
        u ^ 2 := by
  rw [alspach_scalar_square_defect]
  split_ifs <;> exact sq_nonneg _

private lemma alspach_scalar_square_defect_eq_zero_iff (u : ℝ) :
    ((1 / 2 : ℝ) *
          ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) -
        u ^ 2 = 0) ↔
      u = 0 ∨ u = 2 := by
  rw [alspach_scalar_square_defect]
  split_ifs with hu
  · rw [sq_eq_zero_iff]
    constructor
    · exact Or.inl
    · rintro (hzero | htwo)
      · exact hzero
      · linarith
  · rw [sq_eq_zero_iff]
    constructor
    · intro hzero
      right
      linarith
    · rintro (hzero | htwo) <;> linarith

private lemma alspach_scalar_endpoints {u : ℝ} (hu : u = 0 ∨ u = 2) :
    min 2 (2 * u) = u ∧ max 0 (2 * u - 2) = u := by
  rcases hu with hu | hu
  · subst u
    norm_num
  · subst u
    norm_num

private lemma alspach_integral_left_half (F : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ), F (2 * t)) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F t := by
  have h :=
    intervalIntegral.mul_integral_comp_mul_left
      (f := F) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (2 : ℝ))
  norm_num only [mul_zero, mul_one] at h
  linarith

private lemma alspach_integral_right_half (F : ℝ → ℝ) :
    (∫ t in (1 / 2 : ℝ)..1, F (2 * t - 1)) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F t := by
  have h :=
    intervalIntegral.mul_integral_comp_mul_sub
      (f := F) (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
      (c := (2 : ℝ)) (d := (1 : ℝ))
  norm_num only [mul_zero, mul_one] at h
  linarith

private lemma ae_ne_half : ∀ᵐ t : ℝ, t ≠ 1 / 2 := by
  simp [ae_iff]

/-- What holds almost everywhere on `[0,1]` holds at `2t` and at `2t - 1` for almost every `t` of
the left and of the right half. -/
private lemma ae_halves {p : ℝ → Prop} (h : ∀ᵐ t ∂μ, p t) :
    ∀ᵐ t ∂μ, (t < 1 / 2 → p (2 * t)) ∧ (¬ t < 1 / 2 → p (2 * t - 1)) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have key (c : ℝ) : ∀ᵐ t : ℝ, 2 * t + c ∈ Icc (0 : ℝ) 1 → p (2 * t + c) := by
    have h0 := ae_iff.mp h
    refine ae_iff.mpr ?_
    have h1 := Real.volume_preimage_mul_left (a := 2) two_ne_zero
      ((fun s => s + c) ⁻¹' {t | ¬ (t ∈ Icc (0 : ℝ) 1 → p t)})
    rw [measure_preimage_add_right, h0, mul_zero] at h1
    exact h1
  filter_upwards [key 0, key (-1)] with t h1 h2 ht
  rw [add_zero] at h1
  rw [← sub_eq_add_neg] at h2
  exact ⟨fun hlt => h1 ⟨by linarith [ht.1], by linarith⟩,
    fun hge => h2 ⟨by linarith [not_lt.mp hge], by linarith [ht.2]⟩⟩

private lemma integral_unit (F : ℝ → ℝ) : ∫ t, F t ∂μ = ∫ t in (0 : ℝ)..1, F t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The integral of a function that is `A (2t)` on the left and `B (2t - 1)` on the right half. -/
private lemma integral_halves (A B : ℝ → ℝ) (hA : Integrable A μ) (hB : Integrable B μ) :
    Integrable (fun t => if t < 1 / 2 then A (2 * t) else B (2 * t - 1)) μ ∧
      ∫ t, (if t < 1 / 2 then A (2 * t) else B (2 * t - 1)) ∂μ =
        1 / 2 * (∫ t, A t ∂μ + ∫ t, B t ∂μ) := by
  have hA' : IntervalIntegrable A volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hA
  have hB' : IntervalIntegrable B volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hB
  have h1 : IntervalIntegrable (fun t => A (2 * t)) volume 0 (1 / 2) := by
    have h := hA'.comp_mul_left (c := 2)
    rwa [zero_div] at h
  have h2 : IntervalIntegrable (fun t => B (2 * t - 1)) volume (1 / 2) 1 := by
    have h := (hB'.comp_sub_right 1).comp_mul_left (c := 2)
    norm_num at h
    exact h
  have e1 : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) (1 / 2) →
      A (2 * t) = if t < 1 / 2 then A (2 * t) else B (2 * t - 1) := by
    filter_upwards [ae_ne_half] with t hne ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [ite_eq_left (lt_of_le_of_ne ht.2 hne)]
  have e2 : ∀ t ∈ uIoc (1 / 2 : ℝ) 1,
      B (2 * t - 1) = if t < 1 / 2 then A (2 * t) else B (2 * t - 1) := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [ite_eq_right (not_lt.mpr ht.1.le)]
  have h1' := h1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr e1)
  have h2' := h2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (Filter.Eventually.of_forall e2))
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (h1'.trans h2'), ?_⟩
  rw [integral_unit, integral_unit, integral_unit,
    ← intervalIntegral.integral_add_adjacent_intervals h1' h2',
    ← intervalIntegral.integral_congr_ae e1,
    ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e2),
    alspach_integral_left_half, alspach_integral_right_half]
  ring

private lemma alspachFormula_integrable (f : L1) : Integrable (alspachFormula f) μ :=
  (integral_halves _ _ (alspach_left_integrable f) (alspach_right_integrable f)).1

private lemma alspachFormula_integral (f : L1) : ∫ t, alspachFormula f t ∂μ = ∫ t, f t ∂μ := by
  have h := (integral_halves _ _ (alspach_left_integrable f) (alspach_right_integrable f)).2
  rw [alspach_integral_scalar_sum] at h
  exact h.trans (by ring)

private lemma alspachFormula_dist (f g : L1) :
    ∫ t, |alspachFormula f t - alspachFormula g t| ∂μ = ∫ t, |f t - g t| ∂μ := by
  have h := (integral_halves _ _
    ((alspach_left_integrable f).sub (alspach_left_integrable g)).abs
    ((alspach_right_integrable f).sub (alspach_right_integrable g)).abs).2
  simp only [Pi.sub_apply] at h
  rw [alspach_integral_scalar_dist] at h
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    (h.trans (by ring))
  simp only [alspachFormula]
  split_ifs <;> rfl

/-- A fixed point takes only the values `0` and `2`. -/
private lemma values_of_fixed {f : L1} (hf : f ∈ alspachSet) (hfix : f =ᵐ[μ] alspachFormula f) :
    ∀ᵐ t ∂μ, f t = 0 ∨ f t = 2 := by
  have hA : Integrable (fun t => (min 2 (2 * f t)) ^ 2) μ := by
    refine Integrable.of_bound ((alspach_left_integrable f).aestronglyMeasurable.pow 2) 4 ?_
    filter_upwards [hf.1] with t ht
    have h1 : 0 ≤ min 2 (2 * f t) := le_min (by norm_num) (by linarith [ht.1])
    have h2 : min 2 (2 * f t) ≤ 2 := min_le_left _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hB : Integrable (fun t => (max 0 (2 * f t - 2)) ^ 2) μ := by
    refine Integrable.of_bound ((alspach_right_integrable f).aestronglyMeasurable.pow 2) 4 ?_
    filter_upwards [hf.1] with t ht
    have h1 : 0 ≤ max 0 (2 * f t - 2) := le_max_left _ _
    have h2 : max 0 (2 * f t - 2) ≤ 2 := max_le (by norm_num) (by linarith [ht.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hsq : ∫ t, (f t) ^ 2 ∂μ =
      1 / 2 * (∫ t, (min 2 (2 * f t)) ^ 2 ∂μ + ∫ t, (max 0 (2 * f t - 2)) ^ 2 ∂μ) := by
    rw [← (integral_halves _ _ hA hB).2]
    refine integral_congr_ae ?_
    filter_upwards [hfix] with t ht
    rw [ht]
    simp only [alspachFormula]
    split_ifs <;> rfl
  have hAB : Integrable (fun t => (min 2 (2 * f t)) ^ 2 + (max 0 (2 * f t - 2)) ^ 2) μ := hA.add hB
  have hint : Integrable (fun t => (1 / 2 : ℝ) *
      ((min 2 (2 * f t)) ^ 2 + (max 0 (2 * f t - 2)) ^ 2) - (f t) ^ 2) μ :=
    (hAB.const_mul _).sub (alspachSet_integrable_sq hf)
  have hzero : ∫ t, ((1 / 2 : ℝ) *
      ((min 2 (2 * f t)) ^ 2 + (max 0 (2 * f t - 2)) ^ 2) - (f t) ^ 2) ∂μ = 0 := by
    rw [integral_sub (hAB.const_mul _) (alspachSet_integrable_sq hf), hsq,
      integral_const_mul, integral_add hA hB, sub_self]
  have h := (integral_eq_zero_iff_of_nonneg
    (fun t => alspach_scalar_square_defect_nonneg (f t)) hint).mp hzero
  filter_upwards [h] with t ht
  exact (alspach_scalar_square_defect_eq_zero_iff (f t)).mp ht

/-- A function with `f t = f (2t)` on the left and `f t = f (2t - 1)` on the right half and with
integral `1` is `1` almost everywhere: the maximum of `|∫₀ˣ f - x|` is at most half of itself. -/
private lemma eq_one_of_selfSimilar (f : ℝ → ℝ) (hint : Integrable f μ) (hone : ∫ t, f t ∂μ = 1)
    (hself : ∀ᵐ t ∂μ, (t < 1 / 2 → f t = f (2 * t)) ∧ (¬ t < 1 / 2 → f t = f (2 * t - 1))) :
    ∀ᵐ t ∂μ, f t = 1 := by
  have hI : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint
  rw [ae_restrict_iff' measurableSet_Icc] at hself
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF1 : F 1 = 1 := (integral_unit f).symm.trans hone
  have hleft (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : F x = 1 / 2 * F (2 * x) := by
    have h1 : F x = ∫ t in (0 : ℝ)..x, f (2 * t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hself, ae_ne_half] with t h hne ht
      rw [uIoc_of_le hx.1] at ht
      have hle : t ≤ 1 / 2 := ht.2.trans hx.2
      exact (h ⟨ht.1.le, by linarith⟩).1 (lt_of_le_of_ne hle hne)
    have h2 := intervalIntegral.mul_integral_comp_mul_left (f := f) (a := 0) (b := x) (c := 2)
    rw [mul_zero] at h2
    change F x = 1 / 2 * ∫ t in (0 : ℝ)..2 * x, f t
    rw [h1, ← h2]
    ring
  have hright (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) : F x = 1 / 2 + 1 / 2 * F (2 * x - 1) := by
    have h0 : F (1 / 2) = 1 / 2 := by
      rw [hleft _ ⟨by norm_num, le_rfl⟩]
      norm_num [hF1]
    have h1 : ∫ t in (1 / 2 : ℝ)..x, f t = ∫ t in (1 / 2 : ℝ)..x, f (2 * t - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hself] with t h ht
      rw [uIoc_of_le hx.1] at ht
      exact (h ⟨by linarith [ht.1], ht.2.trans hx.2⟩).2 (not_lt.mpr ht.1.le)
    have h2 := intervalIntegral.mul_integral_comp_mul_sub (f := f) (a := 1 / 2) (b := x)
      (c := 2) (d := 1)
    have h3 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h3] at h2
    have hsub {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
        IntervalIntegrable f volume a b := by
      refine hI.mono_set ?_
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc ha hb
    have h4 := intervalIntegral.integral_add_adjacent_intervals (f := f)
      (hsub (a := 0) (b := 1 / 2) (by norm_num) (by norm_num))
      (hsub (a := 1 / 2) (b := x) (by norm_num) ⟨by linarith [hx.1], hx.2⟩)
    change (∫ t in (0 : ℝ)..x, f t) = 1 / 2 + 1 / 2 * ∫ t in (0 : ℝ)..2 * x - 1, f t
    change (∫ t in (0 : ℝ)..1 / 2, f t) = 1 / 2 at h0
    rw [← h4, h0, h1, ← h2]
    ring
  have hcont : ContinuousOn (fun x => |F x - x|) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := f)
      (a := 0) (b := 1) (by rw [uIcc_of_le zero_le_one]; exact hint)
    rw [uIcc_of_le zero_le_one] at h
    exact (h.sub continuousOn_id).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
  have hx0 : |F x - x| ≤ 0 := by
    rcases le_total x (1 / 2) with h | h
    · have h1 : |F (2 * x) - 2 * x| ≤ |F x - x| :=
        hmax (show 2 * x ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith⟩)
      have h2 : F x - x = 1 / 2 * (F (2 * x) - 2 * x) := by rw [hleft x ⟨hx.1, h⟩]; ring
      have h3 : |F x - x| = 1 / 2 * |F (2 * x) - 2 * x| := by
        rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    · have h1 : |F (2 * x - 1) - (2 * x - 1)| ≤ |F x - x| :=
        hmax (show 2 * x - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [hx.2]⟩)
      have h2 : F x - x = 1 / 2 * (F (2 * x - 1) - (2 * x - 1)) := by
        rw [hright x ⟨h, hx.2⟩]; ring
      have h3 : |F x - x| = 1 / 2 * |F (2 * x - 1) - (2 * x - 1)| := by
        rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  have hF (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : F y = y := by
    have h : |F y - y| ≤ |F x - x| := hmax hy
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans hx0))
  rw [ae_restrict_iff' measurableSet_Icc]
  have hn0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have hn1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [hI.ae_hasDerivAt_integral, hn0, hn1] with t hd h0 h1 ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
  have hd1 : HasDerivAt F (f t) t :=
    hd (by rwa [uIcc_of_le zero_le_one]) 0 (by rw [uIcc_of_le zero_le_one]; norm_num)
  have heq : (fun y : ℝ => y) =ᶠ[nhds t] F := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with y hy
    exact (hF y ⟨hy.1.le, hy.2.le⟩).symm
  exact (hd1.congr_of_eventuallyEq heq).unique (hasDerivAt_id' t)

/-- Alspach's map is an isometry of `C` into itself without a fixed point. -/
theorem alspach_map :
    ∃ T : L1 → L1,
      (∀ f, T f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] alspachFormula f) ∧
      MapsTo T alspachSet alspachSet ∧
      (∀ f ∈ alspachSet, ∀ g ∈ alspachSet, dist (T f) (T g) = dist f g) ∧
      ∀ f ∈ alspachSet, T f ≠ f := by
  let T : L1 → L1 := fun f => (alspachFormula_integrable f).toL1 _
  have hT (f : L1) : T f =ᵐ[μ] alspachFormula f := (alspachFormula_integrable f).coeFn_toL1
  refine ⟨T, hT, fun f hf => ⟨?_, ?_⟩, fun f _ g _ => ?_, fun f hf hfix => ?_⟩
  · filter_upwards [hT f, ae_halves hf.1] with t h1 h2
    rw [h1]
    simp only [alspachFormula]
    split_ifs with h
    · exact ⟨le_min (by norm_num) (by linarith [(h2.1 h).1]), min_le_left _ _⟩
    · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(h2.2 h).2])⟩
  · exact (integral_congr_ae (hT f)).trans ((alspachFormula_integral f).trans hf.2)
  · rw [L1.dist_eq_integral_dist, L1.dist_eq_integral_dist]
    refine Eq.trans (integral_congr_ae ?_) (alspachFormula_dist f g)
    filter_upwards [hT f, hT g] with t h1 h2
    rw [h1, h2, Real.dist_eq]
  · have hform : f =ᵐ[μ] alspachFormula f := by
      have h := hT f
      rwa [hfix] at h
    have hends := values_of_fixed hf hform
    have hone := eq_one_of_selfSimilar f (alspach_integrable f) hf.2 <| by
      filter_upwards [hform, ae_halves hends] with t h1 h2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h1, alspachFormula, ite_eq_left h]
        exact (alspach_scalar_endpoints (h2.1 h)).1
      · rw [h1, alspachFormula, ite_eq_right h]
        exact (alspach_scalar_endpoints (h2.2 h)).2
    obtain ⟨t, h1, h2⟩ := (hone.and hends).exists
    rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> norm_num at h2

end BruckLeftReversible
