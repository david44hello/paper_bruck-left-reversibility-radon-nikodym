-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Tactic

/-!
# Semigroups with a right invariant mean

The examples named in Theorem 1.4(2) of the paper. In a group the inverse turns a left invariant mean
into a right invariant one. In a commutative semigroup the averages over the powers of finitely many
translations are almost invariant, and an ultrafilter limit of them is a mean.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set
open Filter
open scoped Topology

private theorem mean_comp_memℓp {S T : Type*} (φ : S → T)
    (f : lp (fun _ : T => ℝ) ⊤) :
    Memℓp (fun x : S => f (φ x)) ⊤ := by
  apply memℓp_infty
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (φ x)

private def meanPullback {S T : Type*} (φ : S → T) :
    lp (fun _ : T => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : S => ℝ) ⊤ where
  toFun f := ⟨fun x => f (φ x), mean_comp_memℓp φ f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext x
    rfl

private theorem mean_pullback_isMean {S T : Type*} (φ : S → T)
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsMean m) :
    IsMean (m.comp (meanPullback φ)) := by
  constructor
  · intro f hf
    exact hm.1 (meanPullback φ f) (fun x => hf (φ x))
  · intro f hf
    exact hm.2 (meanPullback φ f) (fun x => hf (φ x))

/-- A group with a left invariant mean has a right invariant mean. -/
theorem group_right_mean {G : Type*} [Group G] (h : ∃ m, IsLeftInvariantMean G m) :
    ∃ m, IsRightInvariantMean G m := by
  rcases h with ⟨m, hm, hinv⟩
  let J : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : G => ℝ) ⊤ :=
    meanPullback (fun x : G => x⁻¹)
  refine ⟨m.comp J, ?_, ?_⟩
  · exact mean_pullback_isMean (fun x : G => x⁻¹) m hm
  · intro s f g hg
    change m (J g) = m (J f)
    apply hinv (s⁻¹) (J f) (J g)
    intro x
    change g (x⁻¹) = f ((s⁻¹ * x)⁻¹)
    simpa only [mul_inv_rev, inv_inv] using hg (x⁻¹)

private def meanEval {S : Type*} (x : S) :
    lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mean_abs_apply_le_norm {S : Type*}
    (f : lp (fun _ : S => ℝ) ⊤) (x : S) :
    |f x| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero f x

/-- The unnormalised sum along the first `n` iterates of a map. -/
private noncomputable def meanOrbitSum {S : Type*} (φ : S → S) :
    ℕ → (lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : S => ℝ) ⊤)
  | 0 => 0
  | n + 1 => meanOrbitSum φ n + meanPullback (φ^[n])

private theorem meanOrbitSum_apply {S : Type*} (φ : S → S) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) (x : S) :
    meanOrbitSum φ n f x =
      ∑ j ∈ Finset.range n, f ((φ^[j]) x) := by
  induction n with
  | zero =>
      change (0 : ℝ) = _
      simp
  | succ n ih =>
      change meanOrbitSum φ n f x + f ((φ^[n]) x) = _
      rw [ih, Finset.sum_range_succ]

/-- Average over `n + 1` iterates, so the denominator is always positive. -/
private noncomputable def meanAverage {S : Type*} (φ : S → S) (n : ℕ) :
    lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : S => ℝ) ⊤ :=
  ((n : ℝ) + 1)⁻¹ • meanOrbitSum φ (n + 1)

private theorem meanAverage_apply {S : Type*} (φ : S → S) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) (x : S) :
    meanAverage φ n f x =
      ((n : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x) := by
  change ((n : ℝ) + 1)⁻¹ * meanOrbitSum φ (n + 1) f x = _
  rw [meanOrbitSum_apply]

private theorem meanAverage_nonneg {S : Type*} (φ : S → S) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ meanAverage φ n f x := by
  rw [meanAverage_apply]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg (fun j _ => hf ((φ^[j]) x)))

private theorem meanAverage_const {S : Type*} (φ : S → S) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) (c : ℝ)
    (hf : ∀ x, f x = c) (x : S) :
    meanAverage φ n f x = c := by
  rw [meanAverage_apply]
  have hs :
      (∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x)) =
        ((n : ℝ) + 1) * c := by
    simp [hf, nsmul_eq_mul]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem meanAverage_abs_le {S : Type*} (φ : S → S) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (x : S) :
    |meanAverage φ n f x| ≤ C := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs :
      |∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x)| ≤
        ((n : ℝ) + 1) * C := by
    calc
      |∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x)| ≤
          ∑ j ∈ Finset.range (n + 1), |f ((φ^[j]) x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), C :=
        Finset.sum_le_sum (fun j _ => hf ((φ^[j]) x))
      _ = ((n : ℝ) + 1) * C := by
        simp [nsmul_eq_mul]
  rw [meanAverage_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    ((n : ℝ) + 1)⁻¹ *
        |∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x)| ≤
        ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * C) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)
    _ = C := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn), one_mul]

/-- The cancellation underlying the Cesàro translation estimate. -/
private theorem mean_orbit_sum_sub {S : Type*} (φ : S → S)
    (f : S → ℝ) (n : ℕ) (x : S) :
    (∑ j ∈ Finset.range n, f (φ ((φ^[j]) x))) -
        (∑ j ∈ Finset.range n, f ((φ^[j]) x)) =
      f ((φ^[n]) x) - f x := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Function.iterate_succ_apply']
      linarith

private theorem meanAverage_translation_sub {S : Type*} (φ : S → S)
    (n : ℕ) (f : lp (fun _ : S => ℝ) ⊤) (x : S) :
    meanAverage φ n (meanPullback φ f) x - meanAverage φ n f x =
      ((n : ℝ) + 1)⁻¹ * (f ((φ^[n + 1]) x) - f x) := by
  rw [meanAverage_apply, meanAverage_apply, ← mul_sub]
  apply congrArg (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y)
  change
    (∑ j ∈ Finset.range (n + 1), f (φ ((φ^[j]) x))) -
        (∑ j ∈ Finset.range (n + 1), f ((φ^[j]) x)) =
      f ((φ^[n + 1]) x) - f x
  exact mean_orbit_sum_sub φ f (n + 1) x

private theorem meanAverage_translation_bound {S : Type*} (φ : S → S)
    (n : ℕ) (f : lp (fun _ : S => ℝ) ⊤) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (x : S) :
    |meanAverage φ n (meanPullback φ f) x - meanAverage φ n f x| ≤
      2 * C / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : |f ((φ^[n + 1]) x) - f x| ≤ 2 * C := by
    calc
      |f ((φ^[n + 1]) x) - f x| ≤
          |f ((φ^[n + 1]) x)| + |f x| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (f ((φ^[n + 1]) x)) (f x)
      _ ≤ C + C := add_le_add (hf _) (hf _)
      _ = 2 * C := by ring
  rw [meanAverage_translation_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    ((n : ℝ) + 1)⁻¹ * |f ((φ^[n + 1]) x) - f x| ≤
        ((n : ℝ) + 1)⁻¹ * (2 * C) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)
    _ = 2 * C / ((n : ℝ) + 1) := by
      rw [div_eq_mul_inv]
      ring

private theorem mean_iterate_comm {S : Type*} (φ ψ : S → S)
    (h : ∀ x, φ (ψ x) = ψ (φ x)) (n : ℕ) (x : S) :
    (φ^[n]) (ψ x) = ψ ((φ^[n]) x) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        h x, ih]

private theorem meanAverage_pullback_commute {S : Type*} (φ ψ : S → S)
    (h : ∀ x, φ (ψ x) = ψ (φ x)) (n : ℕ)
    (f : lp (fun _ : S => ℝ) ⊤) :
    meanAverage φ n (meanPullback ψ f) =
      meanPullback ψ (meanAverage φ n f) := by
  apply Subtype.ext
  funext x
  change meanAverage φ n (meanPullback ψ f) x =
    meanAverage φ n f (ψ x)
  rw [meanAverage_apply, meanAverage_apply]
  apply congrArg (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y)
  apply Finset.sum_congr rfl
  intro j _
  change f (ψ ((φ^[j]) x)) = f ((φ^[j]) (ψ x))
  rw [mean_iterate_comm φ ψ h j x]

/-- Compose the orbit averages for the entries of a finite list. -/
private noncomputable def meanListAverage {S : Type*} [Mul S] :
    List S → ℕ →
      (lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : S => ℝ) ⊤)
  | [], _ => LinearMap.id
  | s :: F, n =>
      (meanAverage (fun x : S => x * s) n).comp (meanListAverage F n)

private theorem meanListAverage_nonneg {S : Type*} [Mul S]
    (F : List S) (n : ℕ) (f : lp (fun _ : S => ℝ) ⊤)
    (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ meanListAverage F n f x := by
  induction F with
  | nil =>
      exact hf
  | cons s F ih =>
      intro x
      change 0 ≤
        meanAverage (fun y : S => y * s) n (meanListAverage F n f) x
      exact meanAverage_nonneg (fun y : S => y * s) n
        (meanListAverage F n f) ih x

private theorem meanListAverage_const {S : Type*} [Mul S]
    (F : List S) (n : ℕ) (f : lp (fun _ : S => ℝ) ⊤)
    (c : ℝ) (hf : ∀ x, f x = c) :
    ∀ x, meanListAverage F n f x = c := by
  induction F with
  | nil =>
      exact hf
  | cons s F ih =>
      intro x
      change
        meanAverage (fun y : S => y * s) n (meanListAverage F n f) x = c
      exact meanAverage_const (fun y : S => y * s) n
        (meanListAverage F n f) c ih x

private theorem meanListAverage_abs_le {S : Type*} [Mul S]
    (F : List S) (n : ℕ) (f : lp (fun _ : S => ℝ) ⊤) :
    ∀ x, |meanListAverage F n f x| ≤ ‖f‖ := by
  induction F with
  | nil =>
      exact mean_abs_apply_le_norm f
  | cons s F ih =>
      intro x
      change
        |meanAverage (fun y : S => y * s) n (meanListAverage F n f) x| ≤
          ‖f‖
      exact meanAverage_abs_le (fun y : S => y * s) n
        (meanListAverage F n f) ‖f‖ ih x

private theorem meanListAverage_pullback_commute {S : Type*}
    [CommSemigroup S] (F : List S) (n : ℕ) (s : S)
    (f : lp (fun _ : S => ℝ) ⊤) :
    meanListAverage F n (meanPullback (fun x : S => x * s) f) =
      meanPullback (fun x : S => x * s) (meanListAverage F n f) := by
  induction F with
  | nil =>
      rfl
  | cons t F ih =>
      change
        meanAverage (fun x : S => x * t) n
            (meanListAverage F n (meanPullback (fun x : S => x * s) f)) =
          meanPullback (fun x : S => x * s)
            (meanAverage (fun x : S => x * t) n (meanListAverage F n f))
      rw [ih]
      apply meanAverage_pullback_commute
      intro x
      ac_rfl

private theorem meanListAverage_translation_bound {S : Type*}
    [CommSemigroup S] (F : List S) (n : ℕ) (s : S)
    (f : lp (fun _ : S => ℝ) ⊤) :
    s ∈ F → ∀ x,
      |meanListAverage F n (meanPullback (fun y : S => y * s) f) x -
          meanListAverage F n f x| ≤
        2 * ‖f‖ / ((n : ℝ) + 1) := by
  induction F with
  | nil =>
      intro hs
      simp at hs
  | cons t F ih =>
      intro hs
      rcases List.mem_cons.mp hs with hst | hs
      · subst t
        intro x
        change
          |meanAverage (fun y : S => y * s) n
                (meanListAverage F n (meanPullback (fun y : S => y * s) f)) x -
              meanAverage (fun y : S => y * s) n
                (meanListAverage F n f) x| ≤
            2 * ‖f‖ / ((n : ℝ) + 1)
        rw [meanListAverage_pullback_commute F n s f]
        exact meanAverage_translation_bound (fun y : S => y * s) n
          (meanListAverage F n f) ‖f‖ (meanListAverage_abs_le F n f) x
      · intro x
        have htail : ∀ y : S,
            |(meanListAverage F n (meanPullback (fun z : S => z * s) f) -
                meanListAverage F n f) y| ≤
              2 * ‖f‖ / ((n : ℝ) + 1) := by
          intro y
          exact ih hs y
        have havg :=
          meanAverage_abs_le (fun y : S => y * t) n
            (meanListAverage F n (meanPullback (fun y : S => y * s) f) -
              meanListAverage F n f)
            (2 * ‖f‖ / ((n : ℝ) + 1)) htail x
        change
          |meanAverage (fun y : S => y * t) n
                (meanListAverage F n (meanPullback (fun y : S => y * s) f)) x -
              meanAverage (fun y : S => y * t) n
                (meanListAverage F n f) x| ≤
            2 * ‖f‖ / ((n : ℝ) + 1)
        change
          |((meanEval x).comp (meanAverage (fun y : S => y * t) n))
              (meanListAverage F n (meanPullback (fun y : S => y * s) f) -
                meanListAverage F n f)| ≤
            2 * ‖f‖ / ((n : ℝ) + 1) at havg
        rw [map_sub] at havg
        exact havg

/-- A bounded real-valued function has a limit along any ultrafilter. -/
private theorem mean_bounded_ultrafilter_limit {ι : Type*}
    (U : Ultrafilter ι) (a : ι → ℝ) (C : ℝ)
    (ha : ∀ i, |a i| ≤ C) :
    ∃ c : ℝ, Tendsto a (U : Filter ι) (𝓝 c) := by
  let V : Ultrafilter ℝ := Ultrafilter.map a U
  have hV : (V : Filter ℝ) ≤ Filter.principal (Icc (-C) C) := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ i in (U : Filter ι), a i ∈ Icc (-C) C
    exact Filter.Eventually.of_forall (fun i => abs_le.mp (ha i))
  have hex : ∃ c ∈ Icc (-C) C, (V : Filter ℝ) ≤ 𝓝 c := by
    exact isCompact_Icc.ultrafilter_le_nhds V hV
  rcases hex with ⟨c, _, hc⟩
  refine ⟨c, ?_⟩
  change Filter.map a (U : Filter ι) ≤ 𝓝 c
  exact hc

/-- The translation-error bounds tend to zero as the averaging length grows. -/
private theorem mean_error_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => 2 * C / ((n : ℝ) + 1))
      atTop (𝓝 (0 : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp hn).const_mul (2 * C)

/-- Compactness turns uniformly bounded finite approximate means into an invariant mean. -/
private theorem mean_of_finite_approximations {S : Type*} [Mul S]
    (h : ∀ (F : Finset S) (n : ℕ),
      ∃ m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ,
        IsMean m ∧
        (∀ f : lp (fun _ : S => ℝ) ⊤, |m f| ≤ ‖f‖) ∧
        ∀ s ∈ F, ∀ f g : lp (fun _ : S => ℝ) ⊤,
          (∀ x, g x = f (x * s)) →
            |m g - m f| ≤ 2 * ‖f‖ / ((n : ℝ) + 1)) :
    ∃ m, IsRightInvariantMean S m := by
  classical
  choose μ hμ using h
  let U : Ultrafilter (Finset S × ℕ) :=
    Ultrafilter.of (atTop : Filter (Finset S × ℕ))
  have hU : (U : Filter (Finset S × ℕ)) ≤ atTop :=
    Ultrafilter.of_le _
  have hsnd : Tendsto (fun i : Finset S × ℕ => i.2)
      (U : Filter (Finset S × ℕ)) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    exact hU ((Filter.eventually_ge_atTop ((∅ : Finset S), n)).mono
      (fun _ hi => hi.2))
  have hex (f : lp (fun _ : S => ℝ) ⊤) :
      ∃ c : ℝ,
        Tendsto (fun i : Finset S × ℕ => μ i.1 i.2 f)
          (U : Filter (Finset S × ℕ)) (𝓝 c) :=
    mean_bounded_ultrafilter_limit U
      (fun i : Finset S × ℕ => μ i.1 i.2 f) ‖f‖
      (fun i => (hμ i.1 i.2).2.1 f)
  choose L hL using hex
  let m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (f + g))
        simpa only [map_add] using (hL f).add (hL g)
      map_smul' := by
        intro c f
        change L (c • f) = c * L f
        apply tendsto_nhds_unique (hL (c • f))
        simpa only [map_smul, smul_eq_mul] using (hL f).const_mul c }
  refine ⟨m, ?_, ?_⟩
  · constructor
    · intro f hf
      change 0 ≤ L f
      exact ge_of_tendsto (hL f)
        (Filter.Eventually.of_forall
          (fun i : Finset S × ℕ => (hμ i.1 i.2).1.1 f hf))
    · intro f hf
      change L f = 1
      have hc :
          (fun i : Finset S × ℕ => μ i.1 i.2 f) =
            (fun _ => (1 : ℝ)) :=
        funext (fun i : Finset S × ℕ => (hμ i.1 i.2).1.2 f hf)
      apply tendsto_nhds_unique (hL f)
      rw [hc]
      exact tendsto_const_nhds
  · intro s f g hg
    change L g = L f
    have hs :
        ∀ᶠ i : Finset S × ℕ in (U : Filter (Finset S × ℕ)), s ∈ i.1 :=
      hU ((Filter.eventually_ge_atTop (({s} : Finset S), 0)).mono
        (fun _ hi => hi.1 (Finset.mem_singleton_self s)))
    have hest :
        ∀ᶠ i : Finset S × ℕ in (U : Filter (Finset S × ℕ)),
          |μ i.1 i.2 g - μ i.1 i.2 f| ≤
            2 * ‖f‖ / ((i.2 : ℝ) + 1) :=
      hs.mono (fun i hi => (hμ i.1 i.2).2.2 s hi f g hg)
    have hzero :
        Tendsto (fun i : Finset S × ℕ =>
            2 * ‖f‖ / ((i.2 : ℝ) + 1))
          (U : Filter (Finset S × ℕ)) (𝓝 (0 : ℝ)) :=
      (mean_error_tendsto ‖f‖).comp hsnd
    have habs : |L g - L f| ≤ 0 :=
      le_of_tendsto_of_tendsto ((hL g).sub (hL f)).abs hzero hest
    exact sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

/-- Every commutative semigroup has a right invariant mean. -/
theorem comm_right_mean {S : Type*} [CommSemigroup S] [Nonempty S] :
    ∃ m, IsRightInvariantMean S m := by
  classical
  apply mean_of_finite_approximations
  intro F n
  let s₀ : S := Classical.choice (inferInstance : Nonempty S)
  let m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ :=
    (meanEval s₀).comp (meanListAverage F.toList n)
  refine ⟨m, ?_, ?_, ?_⟩
  · constructor
    · intro f hf
      exact meanListAverage_nonneg F.toList n f hf s₀
    · intro f hf
      exact meanListAverage_const F.toList n f 1 hf s₀
  · intro f
    exact meanListAverage_abs_le F.toList n f s₀
  · intro s hs f g hg
    have hg' : g = meanPullback (fun x : S => x * s) f := by
      apply Subtype.ext
      funext x
      exact hg x
    rw [hg']
    exact meanListAverage_translation_bound F.toList n s f
      (by simpa using hs) s₀

end BruckLeftReversible
