-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import BruckLeftReversible.Proofs.Detector
import Mathlib.Order.Zorn

/-!
# The prefix-decreasing fixed anchor family

Weak closures of the output sets are directed by refinement of tails,
enlargement of the finite set of tests and reduction of the tolerance.
Minimality is taken among families containing their own images.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Set

namespace Anchor

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {T : S → X → X} {D : S → Set X}

private def trial (T : S → X → X) (D : S → Set X) (p a : S) (F : Set X) (δ : ℝ) : Set X :=
  {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
    ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖}

private def base (K : Set X) (T : S → X → X) (D : S → Set X) (p : S) : Set X :=
  {d | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
    toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X '' trial T D p a F δ)}

private def step (K : Set X) (T : S → X → X) (D : S → Set X) (p : S) : Set X :=
  closedConvexHull ℝ (base K T D p)

private def good (K : Set X) (D : S → Set X) : Prop :=
  (∀ u, (D u).Nonempty) ∧ (∀ u, D u ⊆ K) ∧ (∀ p u, D (p * u) ⊆ D u) ∧
  (∀ u, IsClosed (D u)) ∧ ∀ u, Convex ℝ (D u)

private lemma step_mono (K : Set X) (T : S → X → X) : Monotone (step K T) := by
  intro D D' h p
  apply (closedConvexHull ℝ).monotone
  intro d hd a F hsub hfin δ hδ
  refine closure_mono (image_mono ?_) (hd a F hsub hfin δ hδ)
  rintro x ⟨t, ht, z, hz, he, hfar⟩
  exact ⟨t, ht, z, h _ hz, he, hfar⟩

private lemma base_prefix (hT : IsNonexpRep K T) (hg : good K D) (q p : S) :
    base K T D (q * p) ⊆ base K T D p := by
  intro d hd a F hsub hfin δ hδ
  have hq := hd a (T q '' F) ((image_mono hsub).trans (Set.mapsTo_iff_image_subset.mp (hT.1 q).1))
    (hfin.image _) δ hδ
  refine closure_mono (image_mono ?_) hq
  rintro x ⟨t, ht, z, hz, he, hfar⟩
  rw [mul_assoc] at hz hfar
  have hz' := hg.2.2.1 q (p * t) hz
  have hzk := hg.2.1 _ hz'
  refine ⟨t, ht, z, hz', he, fun y hy => ?_⟩
  have h := hfar _ ⟨y, hy, rfl⟩
  rw [hT.2 _ _ _ hzk, ← dist_eq_norm] at h
  rw [← dist_eq_norm]
  exact h.trans ((hT.1 q).2 _ ((hT.1 _).1 hzk) _ (hsub hy))

private lemma step_prefix (hT : IsNonexpRep K T) (hg : good K D) (q p : S) :
    step K T D (q * p) ⊆ step K T D p :=
  (closedConvexHull ℝ).monotone (base_prefix hT hg q p)

private lemma trial_sub (hT : IsNonexpRep K T) (hg : good K D) (p a : S)
    (F : Set X) (δ : ℝ) : trial T D p a F δ ⊆ K := by
  rintro _ ⟨t, _, z, hz, rfl, _⟩
  exact (hT.1 _).1 (hg.2.1 _ hz)

private lemma base_sub (hw : IsCompact (toWeakSpace ℝ X '' K)) (hT : IsNonexpRep K T)
    (hg : good K D) (p : S) : base K T D p ⊆ K := by
  intro d hd
  have h := hd 1 ∅ (empty_subset _) finite_empty 1 zero_lt_one
  exact (toWeakSpace ℝ X).injective.mem_set_image.mp
    (closure_minimal (image_mono (trial_sub hT hg p 1 ∅ 1)) hw.isClosed h)

omit [NormedSpace ℝ X] in
private lemma trial_refine {T : S → X → X} {D : S → Set X} {p a : S} {F G : Set X}
    {δ ε : ℝ} (t : S) (h : F ⊆ G) (he : ε ≤ δ) :
    trial T D p (a * t) G ε ⊆ trial T D p a F δ := by
  rintro x ⟨u, ⟨v, hv⟩, z, hz, hout, hfar⟩
  refine ⟨u, ⟨t * v, (mul_assoc a t v).symm.trans hv⟩, z, hz, hout, fun y hy => ?_⟩
  exact (sub_le_sub_left he _).trans (hfar _ (h hy))

private lemma base_nonempty {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hg : good K D) (p : S) : (base K T D p).Nonempty := by
  let I := S × {F : Set X // F ⊆ K ∧ F.Finite} × {δ : ℝ // 0 < δ}
  have : Nonempty I := ⟨1, ⟨∅, empty_subset _, finite_empty⟩, ⟨1, zero_lt_one⟩⟩
  let V := fun i : I => closure (toWeakSpace ℝ X '' trial T D p i.1 i.2.1.val i.2.2.val)
  have hdir : Directed (· ⊇ ·) V := by
    rintro ⟨a, ⟨F, hf, hfin⟩, ⟨δ, hδ⟩⟩ ⟨b, ⟨G, hg', hgin⟩, ⟨ε, hε⟩⟩
    obtain ⟨u, v, huv⟩ := hS a b
    refine ⟨⟨a * u, ⟨F ∪ G, union_subset hf hg', hfin.union hgin⟩,
      ⟨min δ ε, lt_min hδ hε⟩⟩, ?_, ?_⟩
    · exact closure_mono (image_mono (trial_refine u subset_union_left (min_le_left _ _)))
    · rw [huv]
      exact closure_mono (image_mono (trial_refine v subset_union_right (min_le_right _ _)))
  have hver : ∀ i : I, (V i).Nonempty := by
    rintro ⟨a, ⟨F, hf, hfin⟩, ⟨δ, hδ⟩⟩
    let x := hne.choose
    have hx : x ∈ K := hne.choose_spec
    obtain ⟨t, ht, z, hz, _, _, hfar⟩ := lemma_3_2_3_proof hS K hne hcv hw T hT hmin hr
      D hg.1 hg.2.1 hg.2.2.1 (insert x F) (insert_subset hx hf) (insert_nonempty _ _)
      (hfin.insert x).isCompact δ hδ p a
    exact ⟨_, subset_closure ⟨_, ⟨t, ht, z, hz, rfl,
      fun y hy => (hfar y (mem_insert_of_mem x hy)).2⟩, rfl⟩⟩
  have hk : ∀ i : I, IsCompact (V i) := fun i =>
    hw.of_isClosed_subset isClosed_closure (closure_minimal
      (image_mono (trial_sub hT hg _ _ _ _)) hw.isClosed)
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V hdir hver hk (fun _ => isClosed_closure)
  refine ⟨(toWeakSpace ℝ X).symm d, fun a F hf hfin δ hδ => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact mem_iInter.mp hd ⟨a, ⟨F, hf, hfin⟩, ⟨δ, hδ⟩⟩

private lemma lower_family (hw : IsCompact (toWeakSpace ℝ X '' K))
    {c : Set (S → Set X)} (hg : ∀ D ∈ c, good K D) (hc : IsChain (· ≥ ·) c)
    (hne : c.Nonempty) : good K (fun u => ⋂ D : c, D.val u) := by
  obtain ⟨D₀, h₀⟩ := hne
  have : Nonempty c := ⟨D₀, h₀⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    let W := fun D : c => toWeakSpace ℝ X '' D.val u
    have hdir : Directed (· ⊇ ·) W := by
      intro D E
      obtain ⟨F, hf, hD, hE⟩ := hc.directedOn D D.property E E.property
      exact ⟨⟨F, hf⟩, image_mono (hD u), image_mono (hE u)⟩
    have hcl : ∀ D, IsClosed (W D) := by
      intro D
      have h := hg D D.property
      have he := (h.2.2.2.2 u).toWeakSpace_closure ℝ
      rw [(h.2.2.2.1 u).closure_eq] at he
      change IsClosed (toWeakSpace ℝ X '' D.val u)
      exact he.symm ▸ isClosed_closure
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed W
      hdir (fun D => ((hg D D.property).1 u).image _)
      (fun D => hw.of_isClosed_subset (hcl D) (image_mono ((hg D D.property).2.1 u))) hcl
    obtain ⟨x, _, rfl⟩ := mem_iInter.mp hb ⟨D₀, h₀⟩
    exact ⟨x, mem_iInter.mpr fun D =>
      (toWeakSpace ℝ X).injective.mem_set_image.mp (mem_iInter.mp hb D)⟩
  · exact fun u => (iInter_subset _ (⟨D₀, h₀⟩ : c)).trans ((hg D₀ h₀).2.1 u)
  · exact fun p u => iInter_mono fun D => (hg _ D.property).2.2.1 p u
  · exact fun u => isClosed_iInter fun D => (hg _ D.property).2.2.2.1 u
  · exact fun u => convex_iInter fun D => (hg _ D.property).2.2.2.2 u

end Anchor
open Anchor

/-- Lemma 4.1. Preservation of prefix-decreasing families and monotonicity. -/
theorem lemma_4_1_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1)
    (D : S → Set X) (hd : ∀ u, (D u).Nonempty) (hs : ∀ u, D u ⊆ K)
    (hdec : ∀ p u, D (p * u) ⊆ D u)
    (_hclosed : ∀ u, IsClosed (D u)) (_hconv : ∀ u, Convex ℝ (D u)) :
    let B := fun D : S → Set X => (fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})})
    let F := fun (D : S → Set X) (p : S) => closedConvexHull ℝ (B D p)
    (∀ p, (B D p).Nonempty ∧ IsClosed (toWeakSpace ℝ X '' B D p) ∧
      (F D p).Nonempty ∧ IsClosed (F D p) ∧ Convex ℝ (F D p) ∧ F D p ⊆ K) ∧
    (∀ q p, B D (q * p) ⊆ B D p ∧ F D (q * p) ⊆ F D p) ∧
    (∀ D' : S → Set X, (∀ u, D u ⊆ D' u) → ∀ p, F D p ⊆ F D' p) := by
  let G : good K D := ⟨hd, hs, hdec, _hclosed, _hconv⟩
  have hk : IsClosed K := by
    rw [← preimage_image_eq K (toWeakSpace ℝ X).injective]
    exact hw.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous
  refine ⟨fun p => ?_, fun q p => ⟨base_prefix hT G q p, step_prefix hT G q p⟩,
    fun D' h p => step_mono K T (show D ≤ D' from h) p⟩
  have hb := base_nonempty hS K hne hcv hw T hT hmin hr D G p
  refine ⟨hb, ?_, hb.mono subset_closedConvexHull, isClosed_closedConvexHull,
    convex_closedConvexHull, closedConvexHull_min (base_sub hw hT G p) hcv hk⟩
  let W : Set (WeakSpace ℝ X) :=
    {d | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
      d ∈ closure (toWeakSpace ℝ X '' trial T D p a F δ)}
  change IsClosed (toWeakSpace ℝ X '' ((toWeakSpace ℝ X) ⁻¹' W))
  rw [image_preimage_eq W (toWeakSpace ℝ X).surjective]
  simp only [W, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_closure

/-- Proposition 4.2. A fixed prefix-decreasing family of closed convex anchors. -/
theorem prop_4_2_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1) :
    ∃ D : S → Set X, (∀ u, (D u).Nonempty) ∧ (∀ u, D u ⊆ K) ∧
      (∀ p u, D (p * u) ⊆ D u) ∧
      ∀ p, D p = closedConvexHull ℝ ((fun p : S => {d : X | ∀ a : S, ∀ F : Set X, F ⊆ K → F.Finite → ∀ δ : ℝ, 0 < δ →
        toWeakSpace ℝ X d ∈ closure (toWeakSpace ℝ X ''
          {x | ∃ t ∈ Set.range (a * ·), ∃ z ∈ D (p * t), T t z = x ∧
            ∀ y ∈ F, 1 - δ ≤ ‖T (p * t) z - y‖})}) p) := by
  have hk : IsClosed K := by
    rw [← preimage_image_eq K (toWeakSpace ℝ X).injective]
    exact hw.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous
  have preserve : ∀ D, good K D → good K (step K T D) := by
    intro D hg
    refine ⟨fun p => ?_, fun p => ?_, step_prefix hT hg,
      fun _ => isClosed_closedConvexHull, fun _ => convex_closedConvexHull⟩
    · exact (base_nonempty hS K hne hcv hw T hT hmin hr D hg p).mono subset_closedConvexHull
    · exact closedConvexHull_min (base_sub hw hT hg p) hcv hk
  let P := {D : S → Set X | good K D ∧ step K T D ≤ D}
  have h₀ : good K (fun _ : S => K) :=
    ⟨fun _ => hne, fun _ => Subset.rfl, fun _ _ => Subset.rfl, fun _ => hk, fun _ => hcv⟩
  have hstart : (fun _ : S => K) ∈ P := ⟨h₀, (preserve _ h₀).2.1⟩
  have hchain : ∀ c ⊆ P, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ P, ∀ z ∈ c, lb ≤ z := by
    intro c hc hd y hy
    let L := fun u => ⋂ D : c, D.val u
    have hl : ∀ z ∈ c, L ≤ z := fun z hz u => iInter_subset _ (⟨z, hz⟩ : c)
    refine ⟨L, ⟨lower_family hw (fun _ h => (hc h).1) hd ⟨y, hy⟩, ?_⟩, hl⟩
    intro u
    exact subset_iInter fun D =>
      ((step_mono K T (hl D D.property)) u).trans ((hc D.property).2 u)
  obtain ⟨D, _, hD⟩ := zorn_ge_nonempty₀ P hchain _ hstart
  obtain ⟨hg, hle⟩ := hD.prop
  have he : D = step K T D := hD.eq_of_ge
    ⟨preserve _ hg, step_mono K T hle⟩ hle
  exact ⟨D, hg.1, hg.2.1, hg.2.2.1, congrFun he⟩

end BruckLeftReversible
