-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-!
# Dentable spaces have the Radon–Nikodým property

One half of the Davis–Phelps theorem. A slice of small diameter of the set of averages `ν E / μ E` gives
a set of positive measure on which all averages are close to one point. Countably many such sets cover
the space up to a null set, and the resulting step functions converge to the density.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

section Auxiliary

variable {Ω : Type*} {Z : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (μ : Measure Ω) (ν : VectorMeasure Ω Z)

private def rieffelAverage (E : Set Ω) : Z :=
  (μ.real E)⁻¹ • ν E

private def rieffelGood (ε : ℝ) (B : Set Ω) (x : Z) : Prop :=
  MeasurableSet B ∧
    ∀ E : Set Ω, MeasurableSet E → E ⊆ B →
      ‖ν E - μ.real E • x‖ ≤ ε * μ.real E

private theorem rieffel_cancel_pos_mul
    {r a b : ℝ} (hr : 0 < r) (hab : r * a ≤ r * b) :
    a ≤ b := by
  by_contra h
  exact (not_lt_of_ge hab)
    (mul_lt_mul_of_pos_left (lt_of_not_ge h) hr)

omit [NormedSpace ℝ Z] in
private theorem rieffel_apply_eq_zero_of_real_eq_zero
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    {E : Set Ω} (hE : MeasurableSet E) (hzero : μ.real E = 0) :
    ν E = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa only [hzero] using hν E hE
  · exact norm_nonneg _

private theorem rieffel_good_mono
    {ε : ℝ} {A B : Set Ω} {x : Z}
    (hB : rieffelGood μ ν ε B x)
    (hA : MeasurableSet A) (hAB : A ⊆ B) :
    rieffelGood μ ν ε A x := by
  refine ⟨hA, ?_⟩
  intro E hE hEA
  exact hB.2 E hE (hEA.trans hAB)

private theorem rieffel_empty_good (ε : ℝ) (x : Z) :
    rieffelGood μ ν ε ∅ x := by
  refine ⟨MeasurableSet.empty, ?_⟩
  intro E hE hEsub
  have hEempty : E = ∅ := subset_antisymm hEsub (empty_subset _)
  subst E
  simp

private theorem rieffel_mass_smul_average
    {E : Set Ω} (hEpos : 0 < μ.real E) :
    μ.real E • rieffelAverage μ ν E = ν E := by
  dsimp only [rieffelAverage]
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hEpos), one_smul]

private theorem rieffel_average_norm_le_one
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    {E : Set Ω} (hE : MeasurableSet E) (hEpos : 0 < μ.real E) :
    ‖rieffelAverage μ ν E‖ ≤ 1 := by
  rw [rieffelAverage, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hEpos)]
  calc
    (μ.real E)⁻¹ * ‖ν E‖ ≤ (μ.real E)⁻¹ * μ.real E :=
      mul_le_mul_of_nonneg_left (hν E hE)
        (le_of_lt (inv_pos.mpr hEpos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hEpos)

private theorem rieffel_functional_average
    (f : StrongDual ℝ Z)
    {E : Set Ω} (hEpos : 0 < μ.real E) :
    f (ν E) = μ.real E * f (rieffelAverage μ ν E) := by
  calc
    f (ν E) = f (μ.real E • rieffelAverage μ ν E) := by
      rw [rieffel_mass_smul_average μ ν hEpos]
    _ = μ.real E * f (rieffelAverage μ ν E) := by
      simp only [map_smul, smul_eq_mul]

private theorem rieffel_error_le_of_average
    {ε : ℝ} {E : Set Ω} {x : Z}
    (hEpos : 0 < μ.real E)
    (hclose : ‖rieffelAverage μ ν E - x‖ ≤ ε) :
    ‖ν E - μ.real E • x‖ ≤ ε * μ.real E := by
  calc
    ‖ν E - μ.real E • x‖ =
        ‖μ.real E • (rieffelAverage μ ν E - x)‖ := by
      rw [smul_sub, rieffel_mass_smul_average μ ν hEpos]
    _ = μ.real E * ‖rieffelAverage μ ν E - x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hEpos]
    _ ≤ μ.real E * ε :=
      mul_le_mul_of_nonneg_left hclose (le_of_lt hEpos)
    _ = ε * μ.real E := mul_comm _ _

private theorem rieffel_good_average_distance
    {ε : ℝ} {B E : Set Ω} {x : Z}
    (hB : rieffelGood μ ν ε B x)
    (hE : MeasurableSet E) (hEB : E ⊆ B)
    (hEpos : 0 < μ.real E) :
    ‖rieffelAverage μ ν E - x‖ ≤ ε := by
  have herror := hB.2 E hE hEB
  have heq :
      ν E - μ.real E • x =
        μ.real E • (rieffelAverage μ ν E - x) := by
    rw [smul_sub, rieffel_mass_smul_average μ ν hEpos]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hEpos] at herror
  apply rieffel_cancel_pos_mul hEpos
  calc
    μ.real E * ‖rieffelAverage μ ν E - x‖ ≤ ε * μ.real E := herror
    _ = μ.real E * ε := mul_comm _ _

private theorem rieffel_centres_close_on_intersection
    {ε δ : ℝ} {B C : Set Ω} {x y : Z}
    (hB : rieffelGood μ ν ε B x)
    (hC : rieffelGood μ ν δ C y)
    (hBCpos : 0 < μ.real (B ∩ C)) :
    ‖x - y‖ ≤ ε + δ := by
  have hBC : MeasurableSet (B ∩ C) := hB.1.inter hC.1
  have hx :
      ‖rieffelAverage μ ν (B ∩ C) - x‖ ≤ ε :=
    rieffel_good_average_distance μ ν hB hBC inter_subset_left hBCpos
  have hy :
      ‖rieffelAverage μ ν (B ∩ C) - y‖ ≤ δ :=
    rieffel_good_average_distance μ ν hC hBC inter_subset_right hBCpos
  have hx' :
      ‖x - rieffelAverage μ ν (B ∩ C)‖ ≤ ε := by
    rw [norm_sub_rev]
    exact hx
  calc
    ‖x - y‖ =
        ‖(x - rieffelAverage μ ν (B ∩ C)) +
          (rieffelAverage μ ν (B ∩ C) - y)‖ := by
      congr 1
      abel
    _ ≤ ‖x - rieffelAverage μ ν (B ∩ C)‖ +
        ‖rieffelAverage μ ν (B ∩ C) - y‖ :=
      norm_add_le _ _
    _ ≤ ε + δ := add_le_add hx' hy

/-- The scalar Hahn-decomposition step, applied to
`E ↦ f (ν E) - c * μ.real E`. -/
private theorem rieffel_positive_subset
    [IsProbabilityMeasure μ]
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    (f : StrongDual ℝ Z) (c : ℝ)
    (A : Set Ω) (hA : MeasurableSet A)
    (hpositive : c * μ.real A < f (ν A)) :
    ∃ B : Set Ω, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ.real B ∧
      ∀ E : Set Ω, MeasurableSet E → E ⊆ B →
        c * μ.real E ≤ f (ν E) := by
  let ρ : SignedMeasure Ω :=
    { measureOf' := fun E => f (ν E)
      empty' := by
        simp
      not_measurable' := by
        intro E hE
        simpa only [map_zero] using congrArg f (ν.not_measurable hE)
      m_iUnion' := by
        intro G hG hdisj
        have hsum :
            HasSum (fun n => ν (G n)) (ν (⋃ n, G n)) :=
          ν.m_iUnion hG hdisj
        exact f.hasSum hsum }
  let σ : SignedMeasure Ω := c • μ.toSignedMeasure - ρ
  have hσ (E : Set Ω) (hE : MeasurableSet E) :
      σ E = c * μ.real E - f (ν E) := by
    change c * μ.toSignedMeasure E - f (ν E) = _
    rw [Measure.toSignedMeasure_apply_measurable hE]
  have hσA : σ A < 0 := by
    rw [hσ A hA]
    linarith only [hpositive]
  obtain ⟨B, hB, hBA, hBnonpos, hBneg⟩ :=
    SignedMeasure.exists_subset_restrict_nonpos (s := σ) hσA
  have hBpos : 0 < μ.real B := by
    by_contra hpos
    have hreal0 : μ.real B = 0 := by
      apply le_antisymm
      · exact le_of_not_gt hpos
      · exact le_trans (norm_nonneg _) (hν B hB)
    have hνzero : ν B = 0 :=
      rieffel_apply_eq_zero_of_real_eq_zero μ ν hν hB hreal0
    have hσzero : σ B = 0 := by
      rw [hσ B hB, hreal0, hνzero, map_zero]
      ring
    exact (ne_of_lt hBneg) hσzero
  refine ⟨B, hB, hBA, hBpos, ?_⟩
  intro E hE hEB
  have hσE : σ E ≤ 0 := by
    have hh := hBnonpos E hE
    simpa [VectorMeasure.restrict_apply, hB, hE, hEB,
      inter_eq_left.mpr hEB, inter_eq_right.mpr hEB] using hh
  rw [hσ E hE] at hσE
  linarith only [hσE]

private theorem rieffel_local_good_set
    [IsProbabilityMeasure μ]
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    (h : IsDentable Z)
    (ε : ℝ) (hε : 0 < ε)
    (A : Set Ω) (hA : MeasurableSet A) (hApos : 0 < μ.real A) :
    ∃ (B : Set Ω) (x : Z),
      B ⊆ A ∧ 0 < μ.real B ∧ ‖x‖ ≤ 1 ∧ rieffelGood μ ν ε B x := by
  let S : Set Z :=
    {x | ∃ E : Set Ω, MeasurableSet E ∧ E ⊆ A ∧
      0 < μ.real E ∧ rieffelAverage μ ν E = x}
  have hSne : S.Nonempty := by
    refine ⟨rieffelAverage μ ν A, ?_⟩
    exact ⟨A, hA, subset_rfl, hApos, rfl⟩
  have hSball : S ⊆ Metric.closedBall (0 : Z) 1 := by
    rintro x ⟨E, hE, hEA, hEpos, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      rieffel_average_norm_le_one μ ν hν hE hEpos
  have hball : Bornology.IsBounded (Metric.closedBall (0 : Z) 1) := by
    apply Metric.isBounded_closedBall
  have hSbounded : Bornology.IsBounded S := hball.subset hSball
  obtain ⟨f, a, hslice, hdiam⟩ := h S hSne hSbounded ε hε
  rcases hslice with ⟨y, hyS, hay⟩
  rcases hyS with ⟨E₀, hE₀, hE₀A, hE₀pos, rfl⟩
  obtain ⟨c, hac, hcy⟩ := exists_between hay
  have hpositive : c * μ.real E₀ < f (ν E₀) := by
    calc
      c * μ.real E₀ <
          f (rieffelAverage μ ν E₀) * μ.real E₀ :=
        mul_lt_mul_of_pos_right hcy hE₀pos
      _ = f (ν E₀) := by
        rw [rieffel_functional_average μ ν f hE₀pos]
        exact mul_comm _ _
  obtain ⟨B, hB, hBE₀, hBpos, hBpositive⟩ :=
    rieffel_positive_subset μ ν hν f c E₀ hE₀ hpositive
  have hBA : B ⊆ A := hBE₀.trans hE₀A
  have havg_mem :
      ∀ E : Set Ω, MeasurableSet E → E ⊆ B → 0 < μ.real E →
        rieffelAverage μ ν E ∈ {x : Z | x ∈ S ∧ a < f x} := by
    intro E hE hEB hEpos
    refine ⟨?_, ?_⟩
    · exact ⟨E, hE, hEB.trans hBA, hEpos, rfl⟩
    · have hm :
          μ.real E * c ≤ μ.real E * f (rieffelAverage μ ν E) := by
        calc
          μ.real E * c = c * μ.real E := mul_comm _ _
          _ ≤ f (ν E) := hBpositive E hE hEB
          _ = μ.real E * f (rieffelAverage μ ν E) :=
            rieffel_functional_average μ ν f hEpos
      exact lt_of_lt_of_le hac (rieffel_cancel_pos_mul hEpos hm)
  have hslice_bounded :
      Bornology.IsBounded {x : Z | x ∈ S ∧ a < f x} :=
    hSbounded.subset (fun x hx => hx.1)
  refine ⟨B, rieffelAverage μ ν B, hBA, hBpos,
    rieffel_average_norm_le_one μ ν hν hB hBpos, ?_⟩
  refine ⟨hB, ?_⟩
  intro E hE hEB
  by_cases hEpos : 0 < μ.real E
  · apply rieffel_error_le_of_average μ ν hEpos
    have hd :=
      Metric.dist_le_diam_of_mem hslice_bounded
        (havg_mem E hE hEB hEpos)
        (havg_mem B hB subset_rfl hBpos)
    have hd' :
        ‖rieffelAverage μ ν E - rieffelAverage μ ν B‖ ≤
          Metric.diam {x : Z | x ∈ S ∧ a < f x} := by
      simpa only [dist_eq_norm] using hd
    exact le_trans hd' (le_of_lt hdiam)
  · have hreal0 : μ.real E = 0 := by
      apply le_antisymm
      · exact le_of_not_gt hEpos
      · exact le_trans (norm_nonneg _) (hν E hE)
    have hνzero : ν E = 0 :=
      rieffel_apply_eq_zero_of_real_eq_zero μ ν hν hE hreal0
    simp [hνzero, hreal0]

/-- For two countable good covers, all centre comparisons hold simultaneously
almost everywhere on their intersections. -/
private theorem rieffel_ae_centres_close
    [IsProbabilityMeasure μ]
    {ε δ : ℝ}
    (B C : ℕ → Set Ω) (x y : ℕ → Z)
    (hB : ∀ n, rieffelGood μ ν ε (B n) (x n))
    (hC : ∀ m, rieffelGood μ ν δ (C m) (y m)) :
    ∀ᵐ ω ∂μ, ∀ n m : ℕ,
      ω ∈ B n → ω ∈ C m → ‖x n - y m‖ ≤ ε + δ := by
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro m
  by_cases hpos : 0 < μ.real (B n ∩ C m)
  · exact Filter.Eventually.of_forall (fun ω hωB hωC =>
      rieffel_centres_close_on_intersection μ ν (hB n) (hC m) hpos)
  · have hreal0 : (μ (B n ∩ C m)).toReal = 0 := by
      exact le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
    have hnull : μ (B n ∩ C m) = 0 := by
      calc
        μ (B n ∩ C m) =
            ENNReal.ofReal ((μ (B n ∩ C m)).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ (B n ∩ C m))).symm
        _ = 0 := by rw [hreal0, ENNReal.ofReal_zero]
    have havoid : ∀ᵐ ω ∂μ, ω ∉ B n ∩ C m := by
      apply ae_iff.2
      simpa using hnull
    filter_upwards [havoid] with ω hω
    intro hωB hωC
    exact False.elim (hω ⟨hωB, hωC⟩)

/-- Piecewise-centre functions associated to full-measure good covers
inherit the almost-everywhere comparison bound. Disjointness is unnecessary
for this comparison. -/
private theorem rieffel_ae_piecewise_close
    [IsProbabilityMeasure μ]
    {ε δ : ℝ}
    (B C : ℕ → Set Ω) (x y : ℕ → Z)
    (hB : ∀ n, rieffelGood μ ν ε (B n) (x n))
    (hC : ∀ m, rieffelGood μ ν δ (C m) (y m))
    (hBcover : μ (⋃ n, B n)ᶜ = 0)
    (hCcover : μ (⋃ m, C m)ᶜ = 0)
    (H K : Ω → Z)
    (hH : ∀ n ω, ω ∈ B n → H ω = x n)
    (hK : ∀ m ω, ω ∈ C m → K ω = y m) :
    ∀ᵐ ω ∂μ, ‖H ω - K ω‖ ≤ ε + δ := by
  have hmemB : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n := by
    apply ae_iff.2
    exact hBcover
  have hmemC : ∀ᵐ ω ∂μ, ω ∈ ⋃ m, C m := by
    apply ae_iff.2
    exact hCcover
  have hclose := rieffel_ae_centres_close μ ν B C x y hB hC
  filter_upwards [hmemB, hmemC, hclose] with ω hωB hωC hωclose
  rcases mem_iUnion.mp hωB with ⟨n, hn⟩
  rcases mem_iUnion.mp hωC with ⟨m, hm⟩
  rw [hH n ω hn, hK m ω hm]
  exact hωclose n m hn hm

/-- Exhaustion by a countable good cover, before making the sets disjoint.
The supremum of the measures of countable good unions is attained by
flattening a sequence of almost-maximizing covers. -/
private theorem rieffel_good_cover
    [IsProbabilityMeasure μ]
    (hlocal :
      ∀ ε : ℝ, 0 < ε → ∀ A : Set Ω,
        MeasurableSet A → 0 < μ.real A →
          ∃ (B : Set Ω) (x : Z),
            B ⊆ A ∧ 0 < μ.real B ∧ ‖x‖ ≤ 1 ∧
              rieffelGood μ ν ε B x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (B : ℕ → Set Ω) (x : ℕ → Z),
      (∀ n, ‖x n‖ ≤ 1 ∧ rieffelGood μ ν ε (B n) (x n)) ∧
        μ (⋃ n, B n)ᶜ = 0 := by
  classical
  let mass (B : ℕ → Set Ω) : ℝ := μ.real (⋃ n, B n)
  let S : Set ℝ :=
    {r | ∃ (B : ℕ → Set Ω) (x : ℕ → Z),
      (∀ n, ‖x n‖ ≤ 1 ∧ rieffelGood μ ν ε (B n) (x n)) ∧
        mass B = r}
  have hmass_mono {B C : ℕ → Set Ω}
      (hBC : (⋃ n, B n) ⊆ ⋃ n, C n) :
      mass B ≤ mass C := by
    change (μ (⋃ n, B n)).toReal ≤ (μ (⋃ n, C n)).toReal
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hBC)
  have hSne : S.Nonempty := by
    refine ⟨0, (fun _ => ∅), (fun _ => (0 : Z)), ?_, ?_⟩
    · intro n
      exact ⟨by simp, rieffel_empty_good μ ν ε 0⟩
    · simp [mass]
  have hSbounded : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨B, x, hBx, rfl⟩
    change (μ (⋃ n, B n)).toReal ≤ (1 : ℝ)
    calc
      (μ (⋃ n, B n)).toReal ≤ (μ univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ univ)
          (measure_mono (subset_univ _))
      _ = 1 := by simp
  obtain ⟨u, _, hlim, hu⟩ :=
    exists_seq_tendsto_sSup hSne hSbounded
  have hwitness :
      ∀ n : ℕ, ∃ (B : ℕ → Set Ω) (x : ℕ → Z),
        (∀ m, ‖x m‖ ≤ 1 ∧ rieffelGood μ ν ε (B m) (x m)) ∧
          mass B = u n := by
    intro n
    exact hu n
  choose G x hG hmass using hwitness
  let B : ℕ → Set Ω :=
    fun k => G (Nat.unpair k).1 (Nat.unpair k).2
  let y : ℕ → Z :=
    fun k => x (Nat.unpair k).1 (Nat.unpair k).2
  have hB :
      ∀ k, ‖y k‖ ≤ 1 ∧ rieffelGood μ ν ε (B k) (y k) := by
    intro k
    exact hG (Nat.unpair k).1 (Nat.unpair k).2
  have hsub (n : ℕ) :
      (⋃ m, G n m) ⊆ ⋃ k, B k := by
    intro ω hω
    rcases mem_iUnion.mp hω with ⟨m, hm⟩
    apply mem_iUnion.mpr
    refine ⟨Nat.pair n m, ?_⟩
    simpa only [B, Nat.unpair_pair] using hm
  have hmax_lower : sSup S ≤ mass B := by
    apply le_of_tendsto hlim
    exact Filter.Eventually.of_forall (fun n => by
      rw [← hmass n]
      exact hmass_mono (hsub n))
  have hmax_upper : mass B ≤ sSup S :=
    le_csSup hSbounded ⟨B, y, hB, rfl⟩
  have hmax : mass B = sSup S :=
    le_antisymm hmax_upper hmax_lower
  have hBU : MeasurableSet (⋃ n, B n) :=
    MeasurableSet.iUnion (fun n => (hB n).2.1)
  have hcover : μ (⋃ n, B n)ᶜ = 0 := by
    by_cases hpos : 0 < μ.real (⋃ n, B n)ᶜ
    · obtain ⟨C, z, hCU, hCpos, hz, hC⟩ :=
        hlocal ε hε _ hBU.compl hpos
      let D : ℕ → Set Ω
        | 0 => C
        | n + 1 => B n
      let w : ℕ → Z
        | 0 => z
        | n + 1 => y n
      have hD :
          ∀ n, ‖w n‖ ≤ 1 ∧ rieffelGood μ ν ε (D n) (w n) := by
        intro n
        cases n with
        | zero => exact ⟨hz, hC⟩
        | succ n => exact hB n
      have hunion : (⋃ n, D n) = C ∪ ⋃ n, B n := by
        ext ω
        constructor
        · intro hω
          rcases mem_iUnion.mp hω with ⟨n, hn⟩
          cases n with
          | zero => exact Or.inl hn
          | succ n => exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
        · intro hω
          rcases hω with hωC | hωB
          · exact mem_iUnion.mpr ⟨0, hωC⟩
          · rcases mem_iUnion.mp hωB with ⟨n, hn⟩
            exact mem_iUnion.mpr ⟨n + 1, hn⟩
      have hdisj : Disjoint C (⋃ n, B n) := by
        apply Set.disjoint_left.2
        intro ω hωC hωB
        exact hCU hωC hωB
      have hadd : mass D = μ.real C + mass B := by
        change (μ (⋃ n, D n)).toReal =
          (μ C).toReal + (μ (⋃ n, B n)).toReal
        rw [hunion, measure_union hdisj hBU]
        exact ENNReal.toReal_add
          (measure_ne_top μ C) (measure_ne_top μ (⋃ n, B n))
      have hDle : mass D ≤ sSup S :=
        le_csSup hSbounded ⟨D, w, hD, rfl⟩
      have hbound : μ.real C + mass B ≤ mass B := by
        calc
          μ.real C + mass B = mass D := hadd.symm
          _ ≤ sSup S := hDle
          _ = mass B := hmax.symm
      linarith only [hCpos, hbound]
    · have hreal0 : (μ (⋃ n, B n)ᶜ).toReal = 0 :=
        le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
      calc
        μ (⋃ n, B n)ᶜ =
            ENNReal.ofReal ((μ (⋃ n, B n)ᶜ).toReal) :=
          (ENNReal.ofReal_toReal
            (measure_ne_top μ (⋃ n, B n)ᶜ)).symm
        _ = 0 := by rw [hreal0, ENNReal.ofReal_zero]
  exact ⟨B, y, hB, hcover⟩

/-- Disjointify the good cover by assigning each point to its least index.
Goodness is preserved because each resulting set is a measurable subset
of its original good set. -/
private theorem rieffel_disjoint_good_cover
    [IsProbabilityMeasure μ]
    (hlocal :
      ∀ ε : ℝ, 0 < ε → ∀ A : Set Ω,
        MeasurableSet A → 0 < μ.real A →
          ∃ (B : Set Ω) (x : Z),
            B ⊆ A ∧ 0 < μ.real B ∧ ‖x‖ ≤ 1 ∧
              rieffelGood μ ν ε B x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (B : ℕ → Set Ω) (x : ℕ → Z),
      (∀ n, ‖x n‖ ≤ 1 ∧ rieffelGood μ ν ε (B n) (x n)) ∧
        Pairwise (fun n m => Disjoint (B n) (B m)) ∧
          μ (⋃ n, B n)ᶜ = 0 := by
  classical
  obtain ⟨B, x, hB, hcover⟩ :=
    rieffel_good_cover μ ν hlocal ε hε
  let C : ℕ → Set Ω := fun n => B n \ ⋃ k < n, B k
  have hCsub (n : ℕ) : C n ⊆ B n := by
    intro ω hω
    exact hω.1
  have hCmeas (n : ℕ) : MeasurableSet (C n) := by
    exact (hB n).2.1.diff
      (MeasurableSet.iUnion (fun k =>
        MeasurableSet.iUnion (fun (_ : k < n) => (hB k).2.1)))
  have hlt_disj (n m : ℕ) (hnm : n < m) :
      Disjoint (C n) (C m) := by
    apply Set.disjoint_left.2
    intro ω hωn hωm
    have hωnB : ω ∈ B n := hωn.1
    have hωmnot : ω ∉ ⋃ k < m, B k := hωm.2
    exact hωmnot
      (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnm, hωnB⟩⟩)
  have hpair : Pairwise (fun n m => Disjoint (C n) (C m)) := by
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hlt_disj n m hlt
    · exact (hlt_disj m n hgt).symm
  have hunion : (⋃ n, C n) = ⋃ n, B n := by
    apply subset_antisymm
    · intro ω hω
      rcases mem_iUnion.mp hω with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, hCsub n hn⟩
    · intro ω hω
      have hex : ∃ n : ℕ, ω ∈ B n := mem_iUnion.mp hω
      let n : ℕ := Nat.find hex
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      change ω ∈ B n ∧ ω ∉ ⋃ k < n, B k
      refine ⟨Nat.find_spec hex, ?_⟩
      intro hprev
      rcases mem_iUnion.mp hprev with ⟨k, hk⟩
      rcases mem_iUnion.mp hk with ⟨hkn, hωk⟩
      have hnmin : n ≤ k := Nat.find_min' hex hωk
      exact (not_lt_of_ge hnmin) hkn
  refine ⟨C, x, ?_, hpair, ?_⟩
  · intro n
    exact ⟨(hB n).1,
      rieffel_good_mono μ ν (hB n).2 (hCmeas n) (hCsub n)⟩
  · rw [hunion]
    exact hcover

/-- The step function of a disjoint good cover: it is bounded by one, equal to the centre on each
piece, and its integrals are `ε`-close to the vector measure. -/
private theorem rieffel_step_function
    [CompleteSpace Z] [IsProbabilityMeasure μ]
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E) {ε : ℝ} (hε : 0 < ε)
    (B : ℕ → Set Ω) (x : ℕ → Z)
    (hB : ∀ n, ‖x n‖ ≤ 1 ∧ rieffelGood μ ν ε (B n) (x n))
    (hd : Pairwise (fun n m => Disjoint (B n) (B m))) (hcover : μ (⋃ n, B n)ᶜ = 0) :
    ∃ G : Ω → Z, AEStronglyMeasurable G μ ∧ (∀ ω, ‖G ω‖ ≤ 1) ∧
      (∀ n ω, ω ∈ B n → G ω = x n) ∧
      ∀ E, MeasurableSet E → ‖ν E - ∫ ω in E, G ω ∂μ‖ ≤ ε := by
  classical
  have hBm (n : ℕ) : MeasurableSet (B n) := (hB n).2.1
  let f : ℕ → Ω → Z := fun n => (B n).indicator fun _ => x n
  let G : Ω → Z := fun ω => ∑' n, f n ω
  have hother (n : ℕ) (ω : Ω) (hω : ω ∈ B n) (m : ℕ) (hm : m ≠ n) : f m ω = 0 :=
    indicator_of_notMem (fun h => disjoint_left.mp (hd hm) h hω) _
  have hGx (n : ℕ) (ω : Ω) (hω : ω ∈ B n) : G ω = x n := by
    change ∑' m, f m ω = x n
    rw [tsum_eq_single n (hother n ω hω)]
    exact indicator_of_mem hω _
  have hzero (ω : Ω) (hω : ∀ n, ω ∉ B n) (n : ℕ) : f n ω = 0 := indicator_of_notMem (hω n) _
  have hsum (ω : Ω) : HasSum (fun n => f n ω) (G ω) := by
    by_cases h : ∃ n, ω ∈ B n
    · obtain ⟨n, hn⟩ := h
      exact (hasSum_single n (hother n ω hn)).summable.hasSum
    · push Not at h
      have : (fun n => f n ω) = fun _ => 0 := funext (hzero ω h)
      change HasSum _ (∑' n, f n ω)
      rw [this]
      exact summable_zero.hasSum
  have hGb (ω : Ω) : ‖G ω‖ ≤ 1 := by
    by_cases h : ∃ n, ω ∈ B n
    · obtain ⟨n, hn⟩ := h
      rw [hGx n ω hn]
      exact (hB n).1
    · push Not at h
      have : G ω = 0 := by
        change ∑' n, f n ω = 0
        simp only [hzero ω h, tsum_zero]
      rw [this, norm_zero]
      exact zero_le_one
  have hGm : AEStronglyMeasurable G μ := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun (N : ℕ) ω => ∑ n ∈ Finset.range N, f n ω) (fun N => ?_)
      (Filter.Eventually.of_forall fun ω => (hsum ω).tendsto_sum_nat)
    exact (Finset.stronglyMeasurable_fun_sum _ fun n _ =>
      stronglyMeasurable_const.indicator (hBm n)).aestronglyMeasurable
  have hGi : Integrable G μ :=
    Integrable.of_bound hGm 1 (Filter.Eventually.of_forall hGb)
  refine ⟨G, hGm, hGb, hGx, fun E hE => ?_⟩
  have hEm (n : ℕ) : MeasurableSet (E ∩ B n) := hE.inter (hBm n)
  have hEd : Pairwise (Function.onFun Disjoint fun n => E ∩ B n) := fun n m hnm =>
    (hd hnm).mono inter_subset_right inter_subset_right
  have hU : MeasurableSet (⋃ n, E ∩ B n) := MeasurableSet.iUnion hEm
  have hUE : (⋃ n, E ∩ B n) ⊆ E := iUnion_subset fun n => inter_subset_left
  have hnull : μ (E \ ⋃ n, E ∩ B n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hcover
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun n hn => hω.2 (mem_iUnion.mpr ⟨n, hω.1, hn⟩)
  have hνE : ν E = ν (⋃ n, E ∩ B n) := by
    have h1 : ν (E \ ⋃ n, E ∩ B n) = 0 := by
      have h := hν _ (hE.diff hU)
      rw [measureReal_def, hnull, ENNReal.toReal_zero] at h
      exact norm_le_zero_iff.mp h
    have h2 := ν.of_add_of_sdiff hU hE hUE
    rw [h1, add_zero] at h2
    exact h2.symm
  have hGE : ∫ ω in E, G ω ∂μ = ∫ ω in ⋃ n, E ∩ B n, G ω ∂μ := by
    refine setIntegral_congr_set (Filter.EventuallyEq.symm ?_)
    exact (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hUE, measure_empty], hnull⟩)
  have h1 : HasSum (fun n => ν (E ∩ B n)) (ν (⋃ n, E ∩ B n)) :=
    ν.hasSum_of_disjoint_iUnion hEm hEd
  have h2 : HasSum (fun n => ∫ ω in E ∩ B n, G ω ∂μ) (∫ ω in ⋃ n, E ∩ B n, G ω ∂μ) :=
    hasSum_integral_iUnion hEm hEd hGi.integrableOn
  have h3 (n : ℕ) : ∫ ω in E ∩ B n, G ω ∂μ = μ.real (E ∩ B n) • x n := by
    rw [setIntegral_congr_fun (hEm n) (g := fun _ => x n) fun ω hω => hGx n ω hω.2,
      setIntegral_const]
  have h4 : HasSum (fun n => ε * μ.real (E ∩ B n)) (ε * μ.real (⋃ n, E ∩ B n)) := by
    refine HasSum.mul_left ε ?_
    have h := hasSum_integral_iUnion (μ := μ) (f := fun _ => (1 : ℝ)) hEm hEd
      (integrable_const (1 : ℝ)).integrableOn
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have h5 := h1.sub h2
  rw [hνE, hGE, ← h5.tsum_eq]
  refine (tsum_of_norm_bounded h4 fun n => ?_).trans ?_
  · rw [h3 n]
    exact (hB n).2.2 _ (hEm n) inter_subset_right
  · have h6 : μ.real (⋃ n, E ∩ B n) ≤ 1 := measureReal_le_one
    nlinarith

/-- The step functions of finer and finer good covers converge almost everywhere, and the limit is
the density. -/
private theorem rieffel_density_of_good_covers
    [CompleteSpace Z] [IsProbabilityMeasure μ]
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    (hcovers :
      ∀ ε : ℝ, 0 < ε →
        ∃ (B : ℕ → Set Ω) (x : ℕ → Z),
          (∀ n, ‖x n‖ ≤ 1 ∧ rieffelGood μ ν ε (B n) (x n)) ∧
            Pairwise (fun n m => Disjoint (B n) (B m)) ∧
              μ (⋃ n, B n)ᶜ = 0) :
    ∃ H : Ω → Z, Integrable H μ ∧
      ∀ E, MeasurableSet E → ν E = ∫ x in E, H x ∂μ := by
  have hpos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hpow : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose B x hB hd hc using fun n : ℕ => hcovers _ (hpos n)
  choose G hGm hGb hGx hGi using fun n : ℕ =>
    rieffel_step_function μ ν hν (hpos n) (B n) (x n) (hB n) (hd n) (hc n)
  have hclose (n m : ℕ) : ∀ᵐ ω ∂μ, ‖G n ω - G m ω‖ ≤ (1 / 2) ^ n + (1 / 2) ^ m :=
    rieffel_ae_piecewise_close μ ν (B n) (B m) (x n) (x m) (fun k => (hB n k).2)
      (fun k => (hB m k).2) (hc n) (hc m) (G n) (G m) (hGx n) (hGx m)
  have hlim : ∀ᵐ ω ∂μ, ∃ l, Filter.Tendsto (fun n => G n ω) Filter.atTop (nhds l) := by
    filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hclose n)] with ω hω
    refine cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_tendsto_0 (fun N : ℕ => (1 / 2 : ℝ) ^ N + (1 / 2) ^ N)
        (fun n m N hn hm => ?_) (by simpa using hpow.add hpow))
    rw [dist_eq_norm]
    refine (hω n m).trans (add_le_add ?_ ?_) <;>
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ‹_›
  obtain ⟨H, hHm, hH⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hGm hlim
  have hHb : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ 1 := by
    filter_upwards [hH] with ω hω
    exact le_of_tendsto' hω.norm fun n => hGb n ω
  refine ⟨H, Integrable.of_bound hHm.aestronglyMeasurable 1 hHb, fun E hE => ?_⟩
  have h1 : Filter.Tendsto (fun n => ∫ ω in E, G n ω ∂μ) Filter.atTop
      (nhds (∫ ω in E, H ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hGm n).restrict)
      (integrable_const _) (fun n => Filter.Eventually.of_forall (hGb n)) (ae_restrict_of_ae hH)
  have h2 : Filter.Tendsto (fun n => ∫ ω in E, G n ω ∂μ) Filter.atTop (nhds (ν E)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hpow
    rw [norm_sub_rev]
    exact hGi n E hE
  exact tendsto_nhds_unique h2 h1

/-- The exhaustion, simple-function approximation, and convergence part of the argument.
The local hypothesis includes the stronger bound supplied by normalized averages. -/
private theorem rieffel_density_of_local_good_sets
    [CompleteSpace Z] [IsProbabilityMeasure μ]
    (hν : ∀ E, MeasurableSet E → ‖ν E‖ ≤ μ.real E)
    (hlocal :
      ∀ ε : ℝ, 0 < ε → ∀ A : Set Ω,
        MeasurableSet A → 0 < μ.real A →
          ∃ (B : Set Ω) (x : Z),
            B ⊆ A ∧ 0 < μ.real B ∧ ‖x‖ ≤ 1 ∧
              rieffelGood μ ν ε B x) :
    ∃ H : Ω → Z, Integrable H μ ∧
      ∀ E, MeasurableSet E → ν E = ∫ x in E, H x ∂μ := by
  apply rieffel_density_of_good_covers μ ν hν
  intro ε hε
  exact rieffel_disjoint_good_cover μ ν hlocal ε hε

end Auxiliary

/-- If every nonempty bounded subset of the Banach space `Z` has slices of arbitrarily small
diameter, then `Z` has the Radon–Nikodým property. -/
theorem hasRNP_of_isDentable.{w, u} (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (h : IsDentable Z) : HasRNP.{w} Z := by
  intro Ω _ μ _ ν hν
  apply rieffel_density_of_local_good_sets μ ν hν
  intro ε hε A hA hApos
  exact rieffel_local_good_set μ ν hν h ε hε A hA hApos

end BruckLeftReversible
