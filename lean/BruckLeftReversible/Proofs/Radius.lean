-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Constancy of the variable-input asymptotic radius

Express each infimum of suprema by the greatest lower bound of the uniform
upper bounds. Every nonempty sublevel set of the tail radius is the whole
minimal set. A common weak cluster point gives the reverse inequality.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Set

namespace Radius

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {T : S → X → X} {D : S → Set X} {r : ℝ}

private def outputs (T : S → X → X) (D : S → Set X) (a : S) : Set X :=
  {x | ∃ t : S, ∃ z ∈ D (a * t), T (a * t) z = x}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma outputs_mono (T : S → X → X) (D : S → Set X) (a b : S) :
    outputs T D (a * b) ⊆ outputs T D a := by
  rintro _ ⟨t, z, hz, rfl⟩
  exact ⟨b * t, z, by rwa [← mul_assoc], by rw [mul_assoc]⟩

omit [NormedSpace ℝ X] in
private lemma outputs_sub (hT : IsNonexpRep K T) (hs : ∀ u, D u ⊆ K) (a : S) :
    outputs T D a ⊆ K := by
  rintro _ ⟨t, z, hz, rfl⟩
  exact (hT.1 _).1 (hs _ hz)

private def level (K : Set X) (T : S → X → X) (D : S → Set X) (r : ℝ) : Set X :=
  {y ∈ K | ∀ ε : ℝ, 0 < ε → ∃ a, outputs T D a ⊆ Metric.closedBall y (r + ε)}

omit [NormedSpace ℝ X] in
private lemma level_closed (hk : IsClosed K) :
    IsClosed (level K T D r) := by
  apply isClosed_of_closure_subset
  intro y hy
  refine ⟨closure_minimal (fun _ hx => hx.1) hk hy, fun ε hε => ?_⟩
  obtain ⟨w, hw, hyw⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := hw.2 _ (half_pos hε)
  refine ⟨a, fun x hx => Metric.mem_closedBall.mpr ?_⟩
  have h := Metric.mem_closedBall.mp (ha hx)
  linarith [dist_triangle x w y, dist_comm w y]

private lemma level_convex (hS : IsLeftReversible S) (hcv : Convex ℝ K) :
    Convex ℝ (level K T D r) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨hcv hx hy ha hb hab, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := hx' ε hε
  obtain ⟨v, hv⟩ := hy' ε hε
  obtain ⟨m, n, he⟩ := hS u v
  refine ⟨u * m, fun z hz => ?_⟩
  have hzx := hu (outputs_mono T D u m hz)
  rw [he] at hz
  have hzy := hv (outputs_mono T D v n hz)
  have h1 : x ∈ Metric.closedBall z (r + ε) := by
    rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
  have h2 : y ∈ Metric.closedBall z (r + ε) := by
    rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
  rw [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
  exact convex_closedBall z (r + ε) h1 h2 ha hb hab

omit [NormedSpace ℝ X] in
private lemma level_inv (hT : IsNonexpRep K T) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u) : IsInvariant (level K T D r) T := by
  rintro p y ⟨hy, hy'⟩
  refine ⟨(hT.1 p).1 hy, fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := hy' ε hε
  refine ⟨p * a, ?_⟩
  rintro _ ⟨t, z, hz, rfl⟩
  rw [mul_assoc] at hz ⊢
  have hz' := hdec _ _ hz
  have hzk := hs _ hz'
  rw [hT.2 p (a * t) z hzk, Metric.mem_closedBall]
  exact ((hT.1 p).2 _ ((hT.1 _).1 hzk) _ hy).trans
    (Metric.mem_closedBall.mp (ha ⟨t, z, hz', rfl⟩))

private lemma common_cluster (hS : IsLeftReversible S)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (hT : IsNonexpRep K T)
    (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K) :
    ∃ b ∈ K, ∀ a, toWeakSpace ℝ X b ∈ closure (toWeakSpace ℝ X '' outputs T D a) := by
  let F := fun a => closure (toWeakSpace ℝ X '' outputs T D a)
  have hsub : ∀ a, F a ⊆ toWeakSpace ℝ X '' K :=
    fun a => closure_minimal (image_mono (outputs_sub hT hs a)) hw.isClosed
  have hdir : Directed (· ⊇ ·) F := by
    intro a b
    obtain ⟨u, v, he⟩ := hS a b
    refine ⟨a * u, closure_mono (image_mono (outputs_mono _ _ _ _)), ?_⟩
    rw [he]
    exact closure_mono (image_mono (outputs_mono _ _ _ _))
  have hne : ∀ a, (F a).Nonempty := by
    intro a
    obtain ⟨z, hz⟩ := hd (a * 1)
    exact ⟨_, subset_closure ⟨_, ⟨1, z, hz, rfl⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    hdir hne (fun a => hw.of_isClosed_subset isClosed_closure (hsub a)) (fun _ => isClosed_closure)
  obtain ⟨x, hx, rfl⟩ := hsub 1 (mem_iInter.mp hb 1)
  exact ⟨x, hx, mem_iInter.mp hb⟩

private lemma weak_ball (y : X) (r : ℝ) :
    IsClosed (toWeakSpace ℝ X '' Metric.closedBall y r) := by
  have h := (convex_closedBall y r).toWeakSpace_closure ℝ
  rw [Metric.isClosed_closedBall.closure_eq] at h
  exact h.symm ▸ isClosed_closure

end Radius
open Radius

/-- Proposition 3.1, with the two radii given as greatest lower bounds. -/
theorem prop_3_1_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u) :
    ∀ y ∈ K, IsGLB {r : ℝ | ∃ a : S, ∀ t : S, ∀ z ∈ D (a * t), ‖T (a * t) z - y‖ ≤ r} 1 := by
  -- Nonemptiness is already witnessed by each supplied family member.
  clear hne
  have hk : IsClosed K := by
    have h := hw.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous
    rw [← preimage_image_eq K (toWeakSpace ℝ X).injective]
    exact h
  have full : ∀ r : ℝ, (level K T D r).Nonempty → level K T D r = K :=
    fun r h => hmin _ (fun _ hz => hz.1) h (level_closed hk)
      (level_convex hS hcv) (level_inv hT hs hdec)
  intro y hy
  constructor
  · rintro r ⟨a, ha⟩
    have hlev : level K T D r = K := by
      refine full r ⟨y, hy, fun ε hε => ⟨a, ?_⟩⟩
      rintro _ ⟨t, z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (ha t z hz).trans (le_add_of_nonneg_right hε.le)
    obtain ⟨b, hb, hlim⟩ := common_cluster hS hw hT hd hs
    refine hr.1 ⟨b, hb, fun z hz => ?_⟩
    have hz' : z ∈ level K T D r := hlev.symm ▸ hz
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u, hu⟩ := hz'.2 ε hε
    have h := closure_minimal (image_mono hu) (weak_ball z (r + ε)) (hlim u)
    rw [(toWeakSpace ℝ X).injective.mem_set_image, Metric.mem_closedBall, dist_comm,
      dist_eq_norm] at h
    exact h
  · intro r hr'
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, ⟨w, hw', hc⟩, _, hlt⟩ := hr.exists_between (lt_add_of_pos_right 1 (half_pos hε))
    have hlev : level K T D c = K := by
      refine full c ⟨w, hw', fun δ hδ => ⟨1, fun z hz => ?_⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hc z (outputs_sub hT hs _ hz)).trans (le_add_of_nonneg_right hδ.le)
    have hy' : y ∈ level K T D c := hlev.symm ▸ hy
    obtain ⟨a, ha⟩ := hy'.2 _ (half_pos hε)
    refine hr' ⟨a, fun t z hz => ?_⟩
    have h := Metric.mem_closedBall.mp (ha ⟨t, z, hz, rfl⟩)
    rw [dist_eq_norm] at h
    linarith

end BruckLeftReversible
