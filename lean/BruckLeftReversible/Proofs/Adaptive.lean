-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import BruckLeftReversible.Proofs.Detector
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive finite selection

For a single target, separate it weakly from the convex hull of each unsuccessful
finite prefix thickened by a fixed norm ball. All later choices stay inside the
weakly closed neighborhoods so obtained. A weak cluster point belongs to the
norm closure of the increasing union of the hulls, giving a contradiction.
Concatenation handles convex combinations, then norm closure handles the target.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Set

namespace Adaptive

open Filter
open scoped Pointwise Topology

variable {A X : Type*}

private def valid (R : List A → A → Prop) (H L : List A) : Prop :=
  ∀ P a Q, L = P ++ a :: Q → R (H ++ P) a

private lemma valid_single {R : List A → A → Prop} {H : List A} {a : A}
    (h : R H a) : valid R H [a] := by
  rintro (_ | ⟨b, P⟩) c Q he
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa [← he.1] using h
  · simp at he

private lemma valid_append {R : List A → A → Prop} {H L M : List A}
    (hl : valid R H L) (hm : valid R (H ++ L) M) : valid R H (L ++ M) := by
  intro P a Q he
  rcases List.append_eq_append_iff.mp he with ⟨J, rfl, hj⟩ | ⟨J, rfl, hj⟩
  · simpa only [List.append_assoc] using hm J a Q hj
  · cases J with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hm hj
      simpa using hm [] a Q hj.symm
    | cons b J =>
      simp only [List.cons_append, List.cons.injEq] at hj
      obtain ⟨rfl, -⟩ := hj
      exact hl P a J rfl

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {R : List A → A → Prop} {out : A → X} {K : Set X}

private def points (out : A → X) (L : List A) : Set X := out '' {a | a ∈ L}

private def hull (out : A → X) (L : List A) : Set X := convexHull ℝ (points out L)

private def reach (R : List A → A → Prop) (out : A → X) (H : List A) : Set X :=
  {x | ∃ L, valid R H L ∧ x ∈ hull out L}

private lemma hull_left (out : A → X) (L M : List A) : hull out L ⊆ hull out (L ++ M) :=
  convexHull_mono (image_mono fun _ h => List.mem_append.mpr (Or.inl h))

private lemma hull_right (out : A → X) (L M : List A) : hull out M ⊆ hull out (L ++ M) :=
  convexHull_mono (image_mono fun _ h => List.mem_append.mpr (Or.inr h))

private lemma reach_convex (R : List A → A → Prop) (out : A → X) :
    Convex ℝ (⋂ H, closure (reach R out H)) := by
  intro x hx y hy a b ha hb hab
  apply mem_iInter.mpr
  intro H
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u, ⟨L, hl, hu⟩, hxu⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hx H) ε hε
  obtain ⟨v, ⟨M, hm, hv⟩, hyv⟩ :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hy (H ++ L)) ε hε
  refine ⟨a • u + b • v, ⟨L ++ M, valid_append hl hm,
    convex_convexHull ℝ _ (hull_left _ _ M hu) (hull_right _ L _ hv) ha hb hab⟩, ?_⟩
  rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
  rw [dist_eq_norm] at hxu hyv
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hyv
  · have hle := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxu h)
      (mul_le_mul_of_nonneg_left hyv.le hb)
    rwa [← add_mul, hab, one_mul] at hle

private lemma weak_closed {M : Set X} (hc : Convex ℝ M) (h : IsClosed M) :
    IsClosed (toWeakSpace ℝ X '' M) := by
  have e := hc.toWeakSpace_closure ℝ
  rw [h.closure_eq] at e
  exact e.symm ▸ isClosed_closure

private lemma reach_single (hw : IsCompact (toWeakSpace ℝ X '' K))
    (hin : ∀ L a, R L a → out a ∈ K) {d : X}
    (hd : ∀ L, toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X '' (out '' {a | R L a})))
    (H : List A) : d ∈ closure (reach R out H) := by
  classical
  by_contra hno
  rw [Metric.mem_closure_iff] at hno
  push Not at hno
  obtain ⟨ε, hε, hdist⟩ := hno
  let tube := fun L => hull out L + Metric.closedBall (0 : X) (ε / 2)
  let W := toWeakSpace ℝ X
  have avoid : ∀ L, valid R H L → (W '' tube L)ᶜ ∈ 𝓝 (W d) := by
    intro L hl
    have hf : (points out L).Finite := (List.finite_toSet L).image _
    have hcl : IsClosed (W '' tube L) := weak_closed
      ((convex_convexHull ℝ (points out L)).add (convex_closedBall _ _))
      (Metric.isClosed_closedBall.add_left_of_isCompact (hf.isCompact_convexHull ℝ))
    apply hcl.isOpen_compl.mem_nhds
    intro h
    obtain ⟨y, hy, z, hz, he⟩ := W.injective.mem_set_image.mp h
    have hlo := hdist y ⟨L, hl, hy⟩
    rw [← he, dist_eq_norm, add_sub_cancel_left] at hlo
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  let State := {s : List A × Set (WeakSpace ℝ X) //
    valid R H s.1 ∧ s.2 ∈ 𝓝 (W d) ∧ IsClosed s.2}
  let L : State → List A := fun s => s.val.1
  let V : State → Set (WeakSpace ℝ X) := fun s => s.val.2
  have progress : ∀ s : State, ∃ t : State, ∃ y : X, y ∈ K ∧ y ∈ hull out (L t) ∧ W y ∈ V t ∧
      V t ⊆ V s ∧ V t ⊆ (W '' tube (L s))ᶜ ∧ hull out (L s) ⊆ hull out (L t) := by
    intro s
    obtain ⟨Z, hz, hc, hsub⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem s.property.2.1 (avoid (L s) s.property.1))
    obtain ⟨_, hZ, y, ⟨a, ha, rfl⟩, rfl⟩ :=
      mem_closure_iff_nhds.mp (hd (H ++ L s)) Z hz
    have hval : valid R H (L s ++ [a]) := valid_append s.property.1 (valid_single ha)
    exact ⟨⟨(L s ++ [a], Z), hval, hz, hc⟩, out a, hin _ _ ha,
      subset_convexHull ℝ _ ⟨a, by simp [L], rfl⟩,
      hZ, hsub.trans inter_subset_left, hsub.trans inter_subset_right, hull_left _ _ _⟩
  choose step y hK hL hV hsub hdis hinc using progress
  let start : State := ⟨([], univ), by intro P a Q he; simp at he, univ_mem, isClosed_univ⟩
  let run : ℕ → State := Nat.rec start (fun _ s => step s)
  have hmono : Monotone (fun n => hull out (L (run n))) :=
    monotone_nat_of_le_succ fun n => hinc (run n)
  have hanti : Antitone (fun n => V (run n)) :=
    antitone_nat_of_succ_le fun n => hsub (run n)
  obtain ⟨_, ⟨z, _, rfl⟩, hcluster⟩ := hw.exists_mapClusterPt (f := atTop)
    (u := fun n => W (y (run n))) (le_principal_iff.mpr (mem_map.mpr
      (Eventually.of_forall fun n => ⟨_, hK (run n), rfl⟩)))
  let M := ⋃ n, hull out (L (run n))
  have hcv : Convex ℝ M :=
    hmono.directed_le.convex_iUnion fun _ => convex_convexHull _ _
  have hz : W z ∈ W '' closure M :=
    (weak_closed hcv.closure isClosed_closure).mem_of_mapClusterPt hcluster
      (Eventually.of_forall fun n => ⟨_, subset_closure (mem_iUnion.mpr
        ⟨n+1, hL (run n)⟩), rfl⟩)
  obtain ⟨u, hu, hzu⟩ := Metric.mem_closure_iff.mp (W.injective.mem_set_image.mp hz)
    (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu
  have hv : W z ∈ V (run (n+1)) := by
    apply (run (n+1)).property.2.2.mem_of_mapClusterPt hcluster
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hanti (Nat.succ_le_succ hm) (hV (run m))
  apply hdis (run n) hv
  refine ⟨z, ⟨u, hn, z - u, ?_, add_sub_cancel _ _⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hzu.le

private lemma weights (out : A → X) {L : List A} {y : X} (hy : y ∈ hull out L) :
    L ≠ [] ∧ ∃ α : Fin L.length → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      (∑ i, α i • out (L.get i)) = y := by
  classical
  let v : Fin L.length → X := fun i => out (L.get i)
  have he : points out L = Set.range v := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L.get i, L.get_mem i, rfl⟩
  change y ∈ convexHull ℝ (points out L) at hy
  rw [he, convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hsum, heq⟩ := hy
  let α := (s : Set (Fin L.length)).indicator w
  have hsum' : ∑ i, α i = 1 := (Finset.sum_indicator_subset w s.subset_univ).trans hsum
  refine ⟨?_, α, ?_, hsum', ?_⟩
  · intro h
    subst L
    simp at hsum'
  · intro i
    by_cases hi : i ∈ s
    · simpa [α, hi] using hw i hi
    · simp [α, hi]
  · rw [Finset.affineCombination_indicator_subset w v s.subset_univ,
      Finset.affineCombination_eq_linear_combination _ _ _ hsum'] at heq
    exact heq

private lemma choose_run (hw : IsCompact (toWeakSpace ℝ X '' K))
    (hin : ∀ L a, R L a → out a ∈ K) {B : Set X}
    (hd : ∀ d ∈ B, ∀ L, toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X '' (out '' {a | R L a})))
    {x : X} (hx : x ∈ closedConvexHull ℝ B) {τ : ℝ} (hτ : 0 < τ) :
    ∃ L : List A, L ≠ [] ∧ valid R [] L ∧ ∃ α : Fin L.length → ℝ, (∀ i, 0 ≤ α i) ∧
      (∑ i, α i) = 1 ∧ ‖(∑ i, α i • out (L.get i)) - x‖ ≤ τ := by
  have hx' : x ∈ ⋂ H, closure (reach R out H) := by
    refine closedConvexHull_min ?_ (reach_convex R out) (isClosed_iInter fun _ => isClosed_closure) hx
    exact fun d h => mem_iInter.mpr (reach_single hw hin (hd d h))
  obtain ⟨y, ⟨L, hl, hy⟩, hxy⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hx' []) τ hτ
  obtain ⟨hne, α, ha, hs, he⟩ := weights out hy
  refine ⟨L, hne, hl, α, ha, hs, ?_⟩
  rw [he, ← dist_eq_norm, dist_comm]
  exact hxy.le

end Adaptive
open Adaptive

/-- Proposition 4.3. The test set, tail and tolerance can depend on all prior choices. -/
theorem prop_4_3_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (p : S) (x : X) (hx : x ∈ closedConvexHull ℝ ((fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})}) p))
    (c : List (S × X) → S) (E : List (S × X) → Set X) (δ : List (S × X) → ℝ)
    (he : ∀ L, E L ⊆ K) (hen : ∀ L, (E L).Nonempty)
    (hek : ∀ L, IsCompact (E L)) (hδ : ∀ L, 0 < δ L) (τ : ℝ) (hτ : 0 < τ) :
    ∃ L : List (S × X), L ≠ [] ∧
      (∀ P t z Q, L = P ++ (t, z) :: Q →
        t ∈ Set.range (c P * ·) ∧ z ∈ D (p * t) ∧
        ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ E P, 1 - δ P ≤ f (T (p * t) z - y)) ∧
      ∃ α : Fin L.length → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
        ‖(∑ i, α i • T (L.get i).1 (L.get i).2) - x‖ ≤ τ := by
  classical
  let B := (fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})}) p
  let out : S × X → X := fun a => T a.1 a.2
  let R : List (S × X) → S × X → Prop := fun L a =>
    a.1 ∈ Set.range (c L * ·) ∧ a.2 ∈ D (p * a.1) ∧
    ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ E L, 1 - δ L ≤ f (T (p * a.1) a.2 - y)
  have hin : ∀ L a, R L a → out a ∈ K :=
    fun _ a h => (hT.1 a.1).1 (hs _ h.2.1)
  have hadd : ∀ d ∈ B, ∀ L, toWeakSpace ℝ X d ∈
      closure (toWeakSpace ℝ X '' (out '' {a | R L a})) := by
    intro d hd' L
    obtain ⟨A, hsub, hfin, hcov⟩ := finite_cover_balls_of_compact (hek L) (half_pos (hδ L))
    let N := hfin.toFinset
    have hnet : ∀ y ∈ E L, ∃ z ∈ N, ‖z - y‖ ≤ δ L / 2 := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy)
      refine ⟨z, hfin.mem_toFinset.mpr hz, ?_⟩
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hyz).le
    have hn : N.Nonempty := by
      obtain ⟨y, hy⟩ := hen L
      obtain ⟨z, hz, _⟩ := hnet y hy
      exact ⟨z, hz⟩
    have hnE : ∀ z ∈ N, z ∈ E L := fun z hz => hsub (hfin.mem_toFinset.mp hz)
    have hc : 0 < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
    let y := (N.card : ℝ)⁻¹ • ∑ z ∈ N, z
    have hy : y ∈ K := by
      have h := hcv.centerMass_mem (t := N) (w := fun _ => (1 : ℝ)) (z := fun z => z)
        (fun _ _ => zero_le_one) (by simpa using hc) (fun z hz => he L (hnE z hz))
      simpa [y, Finset.centerMass] using h
    obtain ⟨ε, hε, hsmall⟩ := exists_between
      (lt_min zero_lt_one (div_pos (hδ L) (mul_pos (by norm_num : (0 : ℝ) < 4) hc)))
    obtain ⟨a, ha⟩ := lemma_3_2_1_proof hS K hne hcv hw T hT hmin hr
      (E L) (he L) (hen L) (hek L) ε hε
    obtain ⟨u, v, huv⟩ := hS (p * c L) a
    refine closure_mono (image_mono ?_) (hd' (c L * u) {y} (singleton_subset_iff.mpr hy)
      (finite_singleton _) ε hε)
    rintro _ ⟨_, ⟨q, rfl⟩, z, hz, rfl, hfar⟩
    refine ⟨(c L * u * q, z), ⟨⟨u * q, (mul_assoc _ _ _).symm⟩, hz, ?_⟩, rfl⟩
    have hdist := hfar _ (mem_singleton y)
    have hpos : 0 < 1 - ε := sub_pos.mpr (lt_min_iff.mp hsmall).1
    obtain ⟨f, hf, hnorm⟩ := exists_dual_vector ℝ _ (hpos.trans_le hdist).ne'
    refine ⟨f, hf, lemma_3_2_2_proof (E L) _ (hδ L) N hn hnet ε hε hsmall _
      hdist ?_ f hf hnorm⟩
    intro w hw'
    change ‖T (p * (c L * u * q)) z - w‖ ≤ 1 + ε
    rw [← mul_assoc, ← mul_assoc, huv, mul_assoc]
    exact ha _ z (hs _ hz) w (hnE w hw')
  obtain ⟨L, hl, hv, hweights⟩ := choose_run hw hin hadd hx hτ
  refine ⟨L, hl, ?_, hweights⟩
  intro P t z Q h
  have hR : R P (t,z) := by simpa only [List.nil_append] using hv P (t,z) Q h
  exact hR

end BruckLeftReversible
