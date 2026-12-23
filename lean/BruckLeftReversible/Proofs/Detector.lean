-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import BruckLeftReversible.Proofs.Radius
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact sets and norming functionals

Find one tail valid on a finite net. A nonnegative deficit at each net point
is bounded by the total deficit, which the barycenter controls.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Set

namespace Detector

/-- Finitely many eventual conditions on principal right ideals hold on one common tail. -/
theorem common_tail {ι S : Type*} [Monoid S] (hS : IsLeftReversible S)
    (F : Finset ι) (P : ι → S → Prop)
    (h : ∀ i ∈ F, ∃ a, ∀ t, P i (a * t)) :
    ∃ a, ∀ i ∈ F, ∀ t, P i (a * t) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨u, v, he⟩ := hS a b
    refine ⟨a * u, fun j hj t => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc]
      exact ha _
    · rw [he, mul_assoc]
      exact hb _ hj _

private lemma net {X : Type*} [NormedAddCommGroup X]
    {E : Set X} (hen : E.Nonempty) (hek : IsCompact E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset X, (∀ x ∈ F, x ∈ E) ∧ F.Nonempty ∧ ∀ y ∈ E, ∃ z ∈ F, ‖z - y‖ ≤ δ / 2 := by
  classical
  obtain ⟨A, hsub, hfin, hcov⟩ := finite_cover_balls_of_compact hek (half_pos hδ)
  have h : ∀ y ∈ E, ∃ z ∈ hfin.toFinset, ‖z - y‖ ≤ δ / 2 := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy)
    refine ⟨z, hfin.mem_toFinset.mpr hz, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hyz).le
  obtain ⟨y, hy⟩ := hen
  obtain ⟨z, hz, -⟩ := h y hy
  exact ⟨_, fun _ hx => hsub (hfin.mem_toFinset.mp hx), ⟨z, hz⟩, h⟩

private lemma unit_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X →L[ℝ] ℝ} (hf : ‖f‖ = 1) (x : X) : f x ≤ ‖x‖ := by
  have h := f.le_opNorm x
  rw [hf, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end Detector
open Detector

/-- Lemma 3.2(1). A uniform bound on a tail for a compact set of test points. -/
theorem lemma_3_2_1_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (E : Set X) (he : E ⊆ K) (hen : E.Nonempty) (hek : IsCompact E)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : S, ∀ t : S, ∀ z ∈ K, ∀ y ∈ E, ‖T (a * t) z - y‖ ≤ 1 + δ := by
  obtain ⟨F, hF, _, hnet⟩ := net hen hek hδ
  have hpt := prop_3_1_proof hS K hne hcv hw T hT hmin hr (fun _ => K)
    (fun _ => hne) (fun _ => Subset.rfl) (fun _ _ => Subset.rfl)
  have h : ∀ y ∈ F, ∃ a : S, ∀ t, ∀ z ∈ K, ‖T (a * t) z - y‖ ≤ 1 + δ / 2 := by
    intro y hy
    obtain ⟨_, ⟨a, ha⟩, _, hlt⟩ :=
      (hpt y (he (hF y hy))).exists_between (lt_add_of_pos_right 1 (half_pos hδ))
    exact ⟨a, fun t z hz => (ha t z hz).trans hlt.le⟩
  obtain ⟨a, ha⟩ := common_tail hS F (fun y u => ∀ z ∈ K, ‖T u z - y‖ ≤ 1 + δ / 2) h
  refine ⟨a, fun t z hz y hy => ?_⟩
  obtain ⟨w, hw', hwy⟩ := hnet y hy
  linarith [ha w hw' t z hz, norm_sub_le_norm_sub_add_norm_sub (T (a * t) z) w y]

/-- Lemma 3.2(2). The barycenter estimate controls every point in the net. -/
theorem lemma_3_2_2_proof {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Set X) (δ : ℝ) (hδ : 0 < δ) (N : Finset X) (hn : N.Nonempty)
    (hnet : ∀ y ∈ E, ∃ z ∈ N, ‖z - y‖ ≤ δ / 2)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε < min 1 (δ / (4 * (N.card : ℝ))))
    (x : X) (hfar : 1 - ε ≤ ‖x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z‖)
    (hnear : ∀ z ∈ N, ‖x - z‖ ≤ 1 + ε)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ = 1)
    (hnorm : f (x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z) = ‖x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z‖) :
    ∀ y ∈ E, 1 - δ ≤ f (x - y) := by
  have hc : 0 < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hsum : ∑ z ∈ N, (1 + ε - f (x - z)) =
      (N.card : ℝ) * (1 + ε - f (x - (N.card : ℝ)⁻¹ • ∑ z ∈ N, z)) := by
    simp only [map_sub, map_smul, smul_eq_mul, map_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hs : (∑ z ∈ N, (1 + ε - f (x - z))) ≤ 2 * (N.card : ℝ) * ε := by
    rw [hsum, hnorm]
    nlinarith [mul_le_mul_of_nonneg_left hfar hc.le]
  have hd := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * N.card)).mp
    (lt_min_iff.mp hsmall).2
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hnet y hy
  have hpoint : 1 + ε - f (x - z) ≤ 2 * (N.card : ℝ) * ε :=
    (Finset.single_le_sum (f := fun w => 1 + ε - f (x - w))
      (fun w hw => sub_nonneg.mpr ((unit_bound hf _).trans (hnear w hw))) hz).trans hs
  have hyz : f (y - z) ≤ δ / 2 := (unit_bound hf _).trans (by rwa [norm_sub_rev])
  rw [map_sub] at hyz hpoint ⊢
  linarith

/-- Lemma 3.2(3). A transported output and a single unit functional for all test points. -/
theorem lemma_3_2_3_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (E : Set X) (he : E ⊆ K) (hen : E.Nonempty) (hek : IsCompact E)
    (δ : ℝ) (hδ : 0 < δ) (p b : S) :
    ∃ t ∈ Set.range (b * ·), ∃ z ∈ D (p * t), ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧
      ∀ y ∈ E, 1 - δ ≤ f (T (p * t) z - y) ∧ 1 - δ ≤ ‖T (p * t) z - y‖ := by
  obtain ⟨N, hnE, hn, hnet⟩ := net hen hek hδ
  have hc : 0 < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let y := (N.card : ℝ)⁻¹ • ∑ z ∈ N, z
  have hy : y ∈ K := by
    have h := hcv.centerMass_mem (t := N) (w := fun _ => (1 : ℝ)) (z := fun z => z)
      (fun _ _ => zero_le_one) (by simpa using hc) (fun z hz => he (hnE z hz))
    simpa [y, Finset.centerMass] using h
  obtain ⟨ε, hε, hsmall⟩ := exists_between
    (by positivity : 0 < min (1 : ℝ) (δ / (4 * (N.card : ℝ))))
  obtain ⟨a, ha⟩ := lemma_3_2_1_proof hS K hne hcv hw T hT hmin hr E he hen hek ε hε
  obtain ⟨u, v, huv⟩ := hS (p * b) a
  have hlo := (prop_3_1_proof hS K hne hcv hw T hT hmin hr D hd hs hdec y hy).1
  have hfar : ∃ q : S, ∃ z ∈ D (p * b * u * q), 1 - ε ≤ ‖T (p * b * u * q) z - y‖ := by
    by_contra! h
    have : 1 ≤ 1 - ε := hlo ⟨p * b * u, fun q z hz => (h q z hz).le⟩
    linarith
  obtain ⟨q, z, hz, hdist⟩ := hfar
  have hnear : ∀ w ∈ N, ‖T (p * b * u * q) z - w‖ ≤ 1 + ε := by
    intro w hw'
    rw [huv, mul_assoc]
    exact ha _ z (hs _ hz) w (hnE w hw')
  have hpos : 0 < 1 - ε := sub_pos.mpr (lt_min_iff.mp hsmall).1
  obtain ⟨f, hf, hnorm⟩ := exists_dual_vector ℝ _ (hpos.trans_le hdist).ne'
  have hdet := lemma_3_2_2_proof E δ hδ N hn hnet ε hε hsmall _
    hdist hnear f hf hnorm
  refine ⟨b * (u * q), ⟨u * q, rfl⟩, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact ⟨z, hz, f, hf, fun w hw' =>
    ⟨hdet w hw', (hdet w hw').trans (unit_bound hf _)⟩⟩

end BruckLeftReversible
