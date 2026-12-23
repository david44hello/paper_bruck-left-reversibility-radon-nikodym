-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import BruckLeftReversible.Proofs.Scalars
import BruckLeftReversible.Proofs.SeparableDual
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Tactic

/-!
# The spaces `ℓ¹(Γ)`

They have the Radon–Nikodým property for every index set `Γ`: every coordinate has a scalar density, and
the sum of these densities converges in `L¹`. The space `ℓ¹(ℕ)` is the dual of `c₀`.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

private theorem ellOne_hasSum_norm
    {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*}
    (x : lp (fun _ : Γ => 𝕜) 1) :
    HasSum (fun γ : Γ => ‖x γ‖) ‖x‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by norm_num) x)

private theorem ellOne_finset_norm_le
    {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*}
    (x : lp (fun _ : Γ => 𝕜) 1) (F : Finset Γ) :
    ∑ γ ∈ F, ‖x γ‖ ≤ ‖x‖ := by
  classical
  have h :=
    lp.norm_compl_sum_single (p := (1 : ℝ≥0∞)) (by norm_num) x F
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  have hn :
      0 ≤ ‖x - ∑ γ ∈ F, lp.single 1 γ (x γ)‖ :=
    norm_nonneg _
  linarith

private theorem ellOne_sum_abs_le_of_signed_sum_le
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (C : ℝ)
    (h : ∀ ε : ι → Bool,
      ∑ i, (if ε i then (1 : ℝ) else -1) * a i ≤ C) :
    ∑ i, |a i| ≤ C := by
  classical
  let ε : ι → Bool := fun i => decide (0 ≤ a i)
  have hε (i : ι) :
      (if ε i then (1 : ℝ) else -1) * a i = |a i| := by
    by_cases hi : 0 ≤ a i
    · simp [ε, hi, abs_of_nonneg hi]
    · simp [ε, hi, abs_of_neg (lt_of_not_ge hi)]
  simpa only [hε] using h ε

private theorem ellOne_ae_sum_abs_le_of_signed_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι]
    (g : ι → Ω → ℝ) (C : ℝ)
    (h : ∀ ε : ι → Bool,
      ∀ᵐ x ∂μ, ∑ i, (if ε i then (1 : ℝ) else -1) * g i x ≤ C) :
    ∀ᵐ x ∂μ, ∑ i, |g i x| ≤ C := by
  classical
  have hall :
      ∀ᵐ x ∂μ, ∀ ε : ι → Bool,
        ∑ i, (if ε i then (1 : ℝ) else -1) * g i x ≤ C :=
    (ae_all_iff).2 h
  filter_upwards [hall] with x hx
  exact ellOne_sum_abs_le_of_signed_sum_le (fun i => g i x) C hx

private theorem ellOne_summable_integral_norm
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*}
    (g : Γ → Ω → 𝕜)
    (hg : ∀ γ, Integrable (g γ) μ)
    (hbound : ∀ F : Finset Γ,
      ∀ᵐ x ∂μ, ∑ γ ∈ F, ‖g γ x‖ ≤ 2) :
    Summable (fun γ => ∫ x, ‖g γ x‖ ∂μ) := by
  classical
  have hfinite (F : Finset Γ) :
      ∑ γ ∈ F, ∫ x, ‖g γ x‖ ∂μ ≤ 2 := by
    calc
      ∑ γ ∈ F, ∫ x, ‖g γ x‖ ∂μ =
          ∫ x, ∑ γ ∈ F, ‖g γ x‖ ∂μ :=
        (integral_finsetSum F (fun γ _ => (hg γ).norm)).symm
      _ ≤ ∫ _x : Ω, (2 : ℝ) ∂μ :=
        integral_mono_ae
          (integrable_finsetSum F (fun γ _ => (hg γ).norm))
          (integrable_const _) (hbound F)
      _ = 2 := by simp
  exact summable_of_sum_le
    (fun γ => integral_nonneg (fun x => norm_nonneg (g γ x)))
    hfinite

/-- The scalar field has the Radon–Nikodým property: it is the dual of a finite-dimensional real
space. -/
private theorem hasRNP_scalar.{w, v} (𝕜 : Type v) [RCLike 𝕜] : HasRNP.{w} 𝕜 := by
  have hfin : FiniteDimensional ℝ (StrongDual ℝ 𝕜) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := 𝕜) (F' := ℝ)).finiteDimensional
  have hproper : ProperSpace (StrongDual ℝ 𝕜) := FiniteDimensional.proper ℝ _
  have hrank : Module.finrank ℝ (StrongDual ℝ 𝕜) = Module.finrank ℝ 𝕜 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := 𝕜) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  exact (hasRNP_of_separable_dual 𝕜).of_equiv (ContinuousLinearEquiv.ofFinrankEq hrank)

/-- The coordinate `x ↦ x γ`, as a real continuous linear map. -/
private noncomputable def coordinate (𝕜 : Type*) [RCLike 𝕜] {Γ : Type*} (γ : Γ) :
    lp (fun _ : Γ => 𝕜) 1 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => x γ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero x γ

/-- The embedding of the scalars as the coordinate `γ`, as a real continuous linear map. -/
private noncomputable def embed (𝕜 : Type*) [RCLike 𝕜] {Γ : Type*} [DecidableEq Γ] (γ : Γ) :
    𝕜 →L[ℝ] lp (fun _ : Γ => 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun := fun z => lp.single 1 γ z
      map_add' := fun y z => by rw [lp.single_add]
      map_smul' := fun r z => by
        ext δ
        by_cases h : δ = γ
        · subst h; simp
        · simp [h] } 1 fun z => by
      rw [one_mul]
      exact (lp.norm_single (E := fun _ : Γ => 𝕜) one_pos γ z).le

private theorem embed_apply {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*} [DecidableEq Γ] (γ : Γ) (z : 𝕜) :
    embed 𝕜 γ z = lp.single 1 γ z := rfl

/-- For a real part `f` (the real or the imaginary part), the coordinate densities satisfy
`∑ |f (g γ)| ≤ 1` almost everywhere on every finite set of coordinates. -/
private theorem ae_sum_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*}
    (ν : VectorMeasure Ω (lp (fun _ : Γ => 𝕜) 1))
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E) (g : Γ → Ω → 𝕜)
    (hg : ∀ γ, Integrable (g γ) μ)
    (hgν : ∀ γ E, MeasurableSet E → (ν E) γ = ∫ x in E, g γ x ∂μ)
    (f : 𝕜 →L[ℝ] ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) (F : Finset Γ) :
    ∀ᵐ x ∂μ, ∑ i : F, |f (g i x)| ≤ 1 := by
  refine ellOne_ae_sum_abs_le_of_signed_sum_le (fun (i : F) x => f (g i x)) 1 fun ε => ?_
  have hi (i : F) : Integrable (fun x => (if ε i then (1 : ℝ) else -1) * f (g i x)) μ :=
    (f.integrable_comp (hg i)).const_mul _
  refine ae_le_of_forall_setIntegral_le (f := fun x => ∑ i : F, (if ε i then (1 : ℝ) else -1) *
    f (g i x)) (g := fun _ => (1 : ℝ)) (integrable_finsetSum _ fun i _ => hi i)
    (integrable_const _) fun E hE _ => ?_
  rw [integral_finsetSum _ fun i _ => (hi i).integrableOn, setIntegral_const, smul_eq_mul, mul_one]
  refine le_trans (Finset.sum_le_sum (g := fun i : F => ‖(ν E) i‖) fun i _ => ?_) ?_
  · rw [integral_const_mul, f.integral_comp_comm (hg i).integrableOn, ← hgν i E hE]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h1 : |if ε i then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact hf _
  · rw [Finset.sum_coe_sort F fun γ => ‖(ν E) γ‖]
    exact (ellOne_finset_norm_le (ν E) F).trans (hν E hE)

/-- `ℓ¹(Γ)` has the Radon–Nikodým property, for real or complex scalars and every index set. -/
theorem hasRNP_ellOne.{w, u, v} (𝕜 : Type v) [RCLike 𝕜] (Γ : Type u) :
    HasRNP.{w} (lp (fun _ : Γ => 𝕜) 1) := by
  classical
  intro Ω _ μ _ ν hν
  have hcoord (γ : Γ) : ∃ g : Ω → 𝕜, Integrable g μ ∧
      ∀ E, MeasurableSet E → (ν E) γ = ∫ x in E, g x ∂μ := by
    have hmap (E : Set Ω) : (ν.mapRange (coordinate 𝕜 γ).toLinearMap.toAddMonoidHom
        (coordinate 𝕜 γ).continuous) E = (ν E) γ := by
      exact VectorMeasure.mapRange_apply (v := ν)
        (f := (coordinate 𝕜 γ).toLinearMap.toAddMonoidHom) (coordinate 𝕜 γ).continuous
    obtain ⟨g, hg, h⟩ := hasRNP_scalar 𝕜 Ω μ
      (ν.mapRange (coordinate 𝕜 γ).toLinearMap.toAddMonoidHom (coordinate 𝕜 γ).continuous)
      fun E hE => by
        rw [hmap]
        exact (lp.norm_apply_le_norm one_ne_zero (ν E) γ).trans (hν E hE)
    exact ⟨g, hg, fun E hE => (hmap E).symm.trans (h E hE)⟩
  choose g hg hgν using hcoord
  have hbound (F : Finset Γ) : ∀ᵐ x ∂μ, ∑ γ ∈ F, ‖g γ x‖ ≤ 2 := by
    filter_upwards [ae_sum_abs_le ν hν g hg hgν RCLike.reCLM (fun z => RCLike.abs_re_le_norm z) F,
      ae_sum_abs_le ν hν g hg hgν RCLike.imCLM (fun z => RCLike.abs_im_le_norm z) F] with x h1 h2
    rw [← Finset.sum_coe_sort F fun γ => ‖g γ x‖]
    refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i : F => ‖g i x‖) fun i _ =>
      norm_le_abs_re_add_abs_im (g i x)).trans ?_
    rw [Finset.sum_add_distrib]
    have h3 := add_le_add h1 h2
    rw [one_add_one_eq_two] at h3
    exact h3
  have hsum := ellOne_summable_integral_norm g hg hbound
  have hG (γ : Γ) : Integrable (fun x => embed 𝕜 γ (g γ x)) μ := (embed 𝕜 γ).integrable_comp (hg γ)
  let L : Γ → Lp (lp (fun _ : Γ => 𝕜) 1) 1 μ := fun γ => (hG γ).toL1 _
  have hL : Summable L := by
    refine Summable.of_norm (hsum.congr fun γ => ?_)
    rw [L1.norm_of_fun_eq_integral_norm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (lp.norm_single (E := fun _ : Γ => 𝕜) one_pos γ (g γ x)).symm
  refine ⟨(∑' γ, L γ : Lp (lp (fun _ : Γ => 𝕜) 1) 1 μ), L1.integrable_coeFn _, fun E hE => ?_⟩
  let I : Lp (lp (fun _ : Γ => 𝕜) 1) 1 μ →+ lp (fun _ : Γ => 𝕜) 1 :=
    AddMonoidHom.mk' (fun h => ∫ x in E, h x ∂μ) fun h k => by
      rw [← integral_add (L1.integrable_coeFn h).integrableOn (L1.integrable_coeFn k).integrableOn]
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add h k))
  have h1 : HasSum (fun γ => I (L γ)) (I (∑' γ, L γ)) := hL.hasSum.map I (continuous_setIntegral E)
  have h2 (γ : Γ) : I (L γ) = lp.single 1 γ ((ν E) γ) := by
    change ∫ x in E, L γ x ∂μ = _
    rw [integral_congr_ae (ae_restrict_of_ae (hG γ).coeFn_toL1),
      (embed 𝕜 γ).integral_comp_comm (hg γ).integrableOn, ← hgν γ E hE, embed_apply]
  simp only [h2] at h1
  exact (lp.hasSum_single ENNReal.one_ne_top (ν E)).unique h1

/-- `ℓ¹(ℕ)` is separable. -/
theorem separableSpace_ellOne : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 1) := by
  let S : Submodule ℝ (lp (fun _ : ℕ => ℝ) 1) :=
    Submodule.span ℝ (range fun n => lp.single 1 n (1 : ℝ))
  have hS : IsSeparable (closure (S : Set (lp (fun _ : ℕ => ℝ) 1))) :=
    ((countable_range _).isSeparable.span (R := ℝ)).closure
  refine isSeparable_univ_iff.mp (hS.mono fun x _ => ?_)
  refine isClosed_closure.mem_of_tendsto (lp.hasSum_single ENNReal.one_ne_top x)
    (Filter.Eventually.of_forall fun F => subset_closure (S.sum_mem fun n _ => ?_))
  have h : lp.single 1 n (x n) = (x n) • lp.single (E := fun _ : ℕ => ℝ) 1 n (1 : ℝ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact S.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)

section Dual

local notation "c₀" => ZeroAtInftyContinuousMap ℕ ℝ

private theorem czero_norm_le (y : c₀) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |y n| ≤ C) : ‖y‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private theorem czero_apply_le (y : c₀) (n : ℕ) : |y n| ≤ ‖y‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact y.toBCF.norm_coe_le_norm n

/-- The sequence with the values of `a` on the finite set `s`, and zero elsewhere. -/
private noncomputable def cutOff (s : Finset ℕ) (a : ℕ → ℝ) : c₀ where
  toFun n := if n ∈ s then a n else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with n hn
    rw [ite_eq_right (by simpa using hn)]

private theorem cutOff_apply (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    cutOff s a n = if n ∈ s then a n else 0 := rfl

private theorem cutOff_eq_sum (s : Finset ℕ) (a : ℕ → ℝ) :
    cutOff s a = ∑ n ∈ s, a n • cutOff {n} fun _ => 1 := by
  let ev (m : ℕ) : c₀ →+ ℝ := AddMonoidHom.mk' (fun y => y m) fun _ _ => rfl
  ext m
  change cutOff s a m = ev m (∑ n ∈ s, a n • cutOff {n} fun _ => 1)
  rw [map_sum]
  have h (n : ℕ) : ev m (a n • cutOff {n} fun _ => 1) = if m = n then a n else 0 := by
    change a n * (if m ∈ ({n} : Finset ℕ) then (1 : ℝ) else 0) = _
    simp
  simp only [h, Finset.sum_ite_eq, cutOff_apply]

private theorem cutOff_norm_le (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    ‖cutOff s a‖ ≤ 1 :=
  czero_norm_le _ zero_le_one fun n => by
    rw [cutOff_apply]
    split_ifs
    · exact ha n
    · simp

private theorem cutOff_tendsto (y : c₀) :
    Filter.Tendsto (fun N => cutOff (Finset.range N) y) Filter.atTop (nhds y) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have h := y.zero_at_infty'
  rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (ε / 2) (half_pos hε)
  refine ⟨N, fun M hM => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm]
  refine czero_norm_le _ (half_pos hε).le fun n => ?_
  change |cutOff (Finset.range M) y n - y n| ≤ ε / 2
  rw [cutOff_apply]
  split_ifs with hn
  · simpa using (half_pos hε).le
  · have h1 := hN n (hM.trans (not_lt.mp fun h => hn (Finset.mem_range.mpr h)))
    rw [Real.dist_eq, sub_zero] at h1
    rw [zero_sub, abs_neg]
    exact h1.le

private theorem pairing_summable (x : lp (fun _ : ℕ => ℝ) 1) (y : c₀) :
    HasSum (fun n => ‖x n‖ * ‖y‖) (‖x‖ * ‖y‖) ∧ (∀ n, ‖x n * y n‖ ≤ ‖x n‖ * ‖y‖) ∧
      Summable fun n => x n * y n := by
  have h1 := (ellOne_hasSum_norm x).mul_right ‖y‖
  have h2 (n : ℕ) : ‖x n * y n‖ ≤ ‖x n‖ * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (czero_apply_le y n) (norm_nonneg _)
  exact ⟨h1, h2, Summable.of_norm_bounded h1.summable h2⟩

/-- The functional `y ↦ ∑ x n * y n` on `c₀`. -/
private noncomputable def pairing (x : lp (fun _ : ℕ => ℝ) 1) : StrongDual ℝ c₀ :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' n, x n * y n
      map_add' := fun y z => by
        rw [← (pairing_summable x y).2.2.tsum_add (pairing_summable x z).2.2]
        exact tsum_congr fun n => mul_add _ _ _
      map_smul' := fun r y => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun n => mul_left_comm _ _ _ } ‖x‖ fun y =>
    tsum_of_norm_bounded (pairing_summable x y).1 (pairing_summable x y).2.1

private theorem pairing_apply (x : lp (fun _ : ℕ => ℝ) 1) (y : c₀) :
    pairing x y = ∑' n, x n * y n := rfl

private theorem pairing_cutOff (x : lp (fun _ : ℕ => ℝ) 1) (s : Finset ℕ) (a : ℕ → ℝ) :
    pairing x (cutOff s a) = ∑ n ∈ s, x n * a n := by
  rw [pairing_apply, tsum_eq_sum (s := s) fun n hn => by rw [cutOff_apply, ite_eq_right hn, mul_zero]]
  exact Finset.sum_congr rfl fun n hn => by rw [cutOff_apply, ite_eq_left hn]

private theorem sign_bound (r : ℝ) : |(SignType.sign r : ℝ)| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | h | h <;> simp [h]

private theorem pairing_norm (x : lp (fun _ : ℕ => ℝ) 1) : ‖pairing x‖ = ‖x‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
  refine le_of_tendsto' (ellOne_hasSum_norm x) fun s => ?_
  have h1 := (pairing x).le_opNorm (cutOff s fun n => (SignType.sign (x n) : ℝ))
  rw [pairing_cutOff] at h1
  have h2 : ∑ n ∈ s, x n * (SignType.sign (x n) : ℝ) = ∑ n ∈ s, ‖x n‖ :=
    Finset.sum_congr rfl fun n _ => self_mul_sign _
  rw [h2] at h1
  refine (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_))
  exact cutOff_norm_le _ _ fun n => sign_bound _

private theorem pairing_surjective (φ : StrongDual ℝ c₀) : ∃ x, pairing x = φ := by
  let a : ℕ → ℝ := fun n => φ (cutOff {n} fun _ => 1)
  have hcut (s : Finset ℕ) (y : ℕ → ℝ) : φ (cutOff s y) = ∑ n ∈ s, a n * y n := by
    rw [cutOff_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have ha : Memℓp a 1 := by
    refine memℓp_gen' (C := ‖φ‖) fun s => ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have h1 := φ.le_opNorm (cutOff s fun n => (SignType.sign (a n) : ℝ))
    rw [hcut] at h1
    have h2 : ∑ n ∈ s, a n * (SignType.sign (a n) : ℝ) = ∑ n ∈ s, ‖a n‖ :=
      Finset.sum_congr rfl fun n _ => self_mul_sign _
    rw [h2] at h1
    refine (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_))
    exact cutOff_norm_le _ _ fun n => sign_bound _
  refine ⟨⟨a, ha⟩, ?_⟩
  ext y
  have h1 := ((pairing ⟨a, ha⟩).continuous.tendsto y).comp (cutOff_tendsto y)
  have h2 := (φ.continuous.tendsto y).comp (cutOff_tendsto y)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  change φ (cutOff _ y) = pairing ⟨a, ha⟩ (cutOff _ y)
  rw [hcut, pairing_cutOff]

/-- `ℓ¹(ℕ)` is isometric to the dual of `c₀`. -/
theorem ellOne_equiv_dual :
    Nonempty (lp (fun _ : ℕ => ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) := by
  let Ψ : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] StrongDual ℝ c₀ :=
    { toFun := pairing
      map_add' := fun x x' => by
        ext y
        change ∑' n, (x n + x' n) * y n = ∑' n, x n * y n + ∑' n, x' n * y n
        rw [← (pairing_summable x y).2.2.tsum_add (pairing_summable x' y).2.2]
        exact tsum_congr fun n => add_mul _ _ _
      map_smul' := fun r x => by
        ext y
        change ∑' n, r * x n * y n = r * ∑' n, x n * y n
        rw [← tsum_mul_left]
        exact tsum_congr fun n => mul_assoc _ _ _
      norm_map' := pairing_norm }
  exact ⟨LinearIsometryEquiv.ofSurjective Ψ pairing_surjective⟩

end Dual

end BruckLeftReversible
