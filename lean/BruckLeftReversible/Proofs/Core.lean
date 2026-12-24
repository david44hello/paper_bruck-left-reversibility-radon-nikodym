-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
public import BruckLeftReversible.Tree.Main
public import BruckLeftReversible.Proofs.CurveOfTree
public import BruckLeftReversible.Proofs.Anchor
public import BruckLeftReversible.Proofs.Adaptive
public import BruckLeftReversible.Proofs.Terminal
public import BruckLeftReversible.Proofs.Detector
public import BruckLeftReversible.Proofs.Algebra
public import BruckLeftReversible.Proofs.Retraction
public import BruckLeftReversible.Proofs.Reductions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-!
# From minimal invariant sets to Theorems 7.3 and 1.1

Section 3 (the minimal set and its Chebyshev radius), the passage from complex to real scalars, the
curve of Theorem 7.3, and Theorem 1.1 under condition (d). Instead of rescaling the norm by `1/r`
the set `K` is rescaled, which is the same.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set

/-! ### Weak compactness -/

section Weak

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- Weak compactness over `𝕜` gives weak compactness over `ℝ`. -/
theorem IsWeaklyCompact.real {C : Set X} (h : IsWeaklyCompact 𝕜 C) : IsWeaklyCompact ℝ C := by
  have h1 : Continuous fun y : WeakSpace 𝕜 X => toWeakSpace ℝ X ((toWeakSpace 𝕜 X).symm y) := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f => ?_
    have h2 : Continuous fun y : WeakSpace 𝕜 X =>
        RCLike.re ((StrongDual.extendRCLike (𝕜 := 𝕜) f) ((toWeakSpace 𝕜 X).symm y)) :=
      RCLike.continuous_re.comp (WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip
        (StrongDual.extendRCLike (𝕜 := 𝕜) f))
    refine h2.congr fun y => ?_
    simp [StrongDual.re_extendRCLike_apply]
    rfl
  have h3 := h.image h1
  rw [image_image] at h3
  simpa [IsWeaklyCompact] using h3

/-- Closed convex subsets of weakly compact sets are weakly compact. -/
theorem IsWeaklyCompact.subset {C M : Set X} (h : IsWeaklyCompact 𝕜 C) (hM : M ⊆ C)
    (hcl : IsClosed M) (hcv : Convex ℝ M) : IsWeaklyCompact 𝕜 M := by
  refine h.of_isClosed_subset ?_ (image_mono hM)
  have h1 := hcv.toWeakSpace_closure 𝕜
  rw [hcl.closure_eq] at h1
  exact h1.symm ▸ isClosed_closure

end Weak

section RealWeak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsWeaklyCompact.isClosed {C : Set X} (h : IsWeaklyCompact ℝ C) : IsClosed C := by
  have h1 := (IsCompact.isClosed h).preimage (toWeakSpaceCLM ℝ X).continuous
  rw [← preimage_image_eq C (toWeakSpace ℝ X).injective]
  exact h1

/-- A weakly compact set is norm bounded. -/
theorem IsWeaklyCompact.exists_bound {C : Set X} (h : IsWeaklyCompact ℝ C) :
    ∃ B, ∀ x ∈ C, ‖x‖ ≤ B := by
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun x : C => NormedSpace.inclusionInDoubleDual ℝ X x)
    (fun f => by
      have h1 : Continuous fun y : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm y) :=
        WeakBilin.eval_continuous _ f
      obtain ⟨c, hc⟩ := (IsCompact.image h h1).isBounded.exists_norm_le
      exact ⟨c, fun x => hc _ ⟨_, ⟨x, x.2, rfl⟩, by simp⟩⟩)
  exact ⟨B, fun x hx => by
    rw [← (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map x]; exact hB ⟨x, hx⟩⟩

theorem IsWeaklyCompact.image_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set X}
    (h : IsWeaklyCompact ℝ C) (f : X →L[ℝ] Y) : IsWeaklyCompact ℝ (f '' C) := by
  have h1 := IsCompact.image h (WeakSpace.map f).continuous
  rw [image_image] at h1
  rw [IsWeaklyCompact, image_image]
  exact h1

end RealWeak

/-! ### The minimal set -/

section Minimal

variable {S X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Section 3: a weakly compact convex invariant set contains an inclusion-minimal one. -/
theorem exists_minimal {C : Set X} (hne : C.Nonempty) (hw : IsWeaklyCompact ℝ C)
    (hcv : Convex ℝ C) {T : S → X → X} (hinv : IsInvariant C T) :
    ∃ K ⊆ C, K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ IsInvariant K T ∧
      ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K := by
  let 𝒦 : Set (Set X) := {M | M ⊆ C ∧ M.Nonempty ∧ IsClosed M ∧ Convex ℝ M ∧ IsInvariant M T}
  obtain ⟨K, hK⟩ := zorn_superset 𝒦 (fun c hc hchain => by
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨C, ⟨Subset.rfl, hne, hw.isClosed, hcv, hinv⟩, by simp⟩
    · have hcne' : Nonempty c := hcne.to_subtype
      refine ⟨⋂₀ c, ⟨?_, ?_, isClosed_sInter fun M hM => (hc hM).2.2.1,
        convex_sInter fun M hM => (hc hM).2.2.2.1, fun s x hx M hM => (hc hM).2.2.2.2 s (hx M hM)⟩,
        fun M hM => sInter_subset_of_mem hM⟩
      · obtain ⟨M, hM⟩ := hcne
        exact (sInter_subset_of_mem hM).trans (hc hM).1
      · have h1 : (⋂ M : c, toWeakSpace ℝ X '' (M : Set X)).Nonempty := by
          refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
            (fun M => (hc M.2).2.1.image _)
            (fun M => hw.subset (hc M.2).1 (hc M.2).2.2.1 (hc M.2).2.2.2.1)
            (fun M => IsCompact.isClosed (hw.subset (hc M.2).1 (hc M.2).2.2.1 (hc M.2).2.2.2.1))
          intro M N
          rcases hchain.total M.2 N.2 with h | h
          · exact ⟨M, Subset.rfl, image_mono h⟩
          · exact ⟨N, image_mono h, Subset.rfl⟩
        obtain ⟨y, hy⟩ := h1
        refine ⟨(toWeakSpace ℝ X).symm y, fun M hM => ?_⟩
        obtain ⟨x, hx, hxy⟩ := mem_iInter.mp hy ⟨M, hM⟩
        rw [← hxy]
        simpa using hx)
  refine ⟨K, hK.prop.1, hK.prop.2.1, hK.prop.2.2.1, hK.prop.2.2.2.1, hK.prop.2.2.2.2,
    fun M hM h1 h2 h3 h4 => ?_⟩
  exact hM.antisymm (hK.le_of_le ⟨hM.trans hK.prop.1, h1, h2, h3, h4⟩ hM)

/-- Sections 3 to 6 for a minimal set of Chebyshev radius one: there is a switching tree. -/
theorem exists_switchTree_of_minimal [Monoid S] (hS : IsLeftReversible S) {K : Set X}
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hw : IsWeaklyCompact ℝ K) {T : S → X → X}
    (hT : IsNonexpRep K T) (h1 : ∀ x ∈ K, T 1 x = x)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1) : Nonempty (SwitchTree K) := by
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := prop_4_2_proof hS K hne hcv hw T hT hmin hr
  obtain ⟨𝒰, hU1, -, hU3⟩ := prop_5_1_proof hS K hne hcv hw T hT hmin hr
  have h : Tree.Setup K T D 𝒰 :=
    { rev := hS
      cv := hcv
      wc := hw
      rep := hT
      one := h1
      bdd := hw.exists_bound
      tail := fun E hE hf δ hδ => by
        rcases E.eq_empty_or_nonempty with rfl | hEne
        · exact ⟨1, fun _ _ _ y hy => absurd hy (notMem_empty y)⟩
        · obtain ⟨a, ha⟩ := lemma_3_2_1_proof hS K hne hcv hw T hT hmin hr E hE hEne hf.isCompact δ hδ
          exact ⟨a, ha⟩
      D_ne := hD1
      D_sub := hD2
      adapt := fun p x hx c E δ hE1 hE2 hE3 hδ τ hτ =>
        prop_4_3_proof hS K hne hcv hw T hT hmin hr D hD1 hD2 hD3 p x (hD4 p ▸ hx) c E δ hE1 hE2
          hE3 hδ τ hτ
      lift := hU1
      ball := hU3 }
  exact h.exists_switchTree

/-- Theorem 7.3 over the real numbers. -/
theorem curve_of_minimal [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) {K : Set X}
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hw : IsWeaklyCompact ℝ K) {T : S → X → X}
    (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hfix : FixSet K T = ∅) :
    ∃ γ : ℝ → X, LipschitzOnWith 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) K ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  -- the Chebyshev radius
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ K, q ≠ p := by
    by_contra! hcon
    exact (eq_empty_iff_forall_notMem.mp hfix p) ⟨hp, fun s => hcon _ ((hT.1 s).1 hp)⟩
  obtain ⟨B, hB⟩ := hw.exists_bound
  let R : Set ℝ := {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r}
  have hRne : R.Nonempty := ⟨B + B, p, hp, fun z hz => (norm_sub_le _ _).trans
    (add_le_add (hB z hz) (hB p hp))⟩
  have hRlow : ∀ r ∈ R, ‖q - p‖ / 2 ≤ r := by
    rintro r ⟨y, -, hy⟩
    have h1 := norm_sub_le_norm_sub_add_norm_sub q y p
    rw [norm_sub_rev y p] at h1
    linarith [hy q hq, hy p hp]
  have hglb : IsGLB R (sInf R) := isGLB_csInf hRne ⟨_, hRlow⟩
  set ρ := sInf R with hρdef
  have hρ : 0 < ρ := (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))).trans_le
    (le_csInf hRne hRlow)
  have hρ0 := hρ.ne'
  -- the rescaled set and action of the monoid `S¹`
  obtain ⟨hS1, hT1, hF1, hI1⟩ := lemma_2_2_1_proof K T hS hT
  let c : X →L[ℝ] X := ρ⁻¹ • ContinuousLinearMap.id ℝ X
  have hc : ∀ x, c x = ρ⁻¹ • x := fun x => rfl
  have hcρ : ∀ x, ρ • c x = x := fun x => by rw [hc, smul_inv_smul₀ hρ0]
  let K' : Set X := c '' K
  let T' : WithOne S → X → X := fun s x => c (extendOne T s (ρ • x))
  have hK' : ∀ x, x ∈ K' ↔ ρ • x ∈ K := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hcρ]
    · exact fun hx => ⟨_, hx, by rw [hc, inv_smul_smul₀ hρ0]⟩
  have hT' : IsNonexpRep K' T' := by
    refine ⟨fun s => ⟨fun x hx => ⟨_, (hT1.1 s).1 ((hK' x).mp hx), rfl⟩, fun x hx y hy => ?_⟩,
      fun a b x hx => ?_⟩
    · have h1 := (hT1.1 s).2 _ ((hK' x).mp hx) _ ((hK' y).mp hy)
      simp only [T', hc, dist_smul₀] at h1 ⊢
      rw [norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
      rwa [Real.norm_of_nonneg hρ.le] at h1
    · simp only [T', hcρ]
      rw [hT1.2 a b _ ((hK' x).mp hx)]
  have hmin' : ∀ M ⊆ K', M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T' → M = K' := by
    intro M hM h1 h2 h3 h4
    have hpre : (ρ • ·) ⁻¹' ((ρ • ·) '' M) = M := preimage_image_eq _ (smul_right_injective X hρ0)
    have h5 : (ρ • ·) '' M = K := by
      refine hmin _ ?_ (h1.image _) ?_ ?_ ((hI1 _).mp ?_)
      · rintro _ ⟨x, hx, rfl⟩; exact (hK' x).mp (hM hx)
      · exact (Homeomorph.smulOfNeZero ρ hρ0).isClosedMap M h2
      · exact h3.smul ρ
      · rintro s _ ⟨x, hx, rfl⟩
        exact ⟨_, h4 s hx, hcρ _⟩
    refine hM.antisymm fun x hx => ?_
    have h6 := (hK' x).mp hx
    rw [← h5] at h6
    rwa [← hpre]
  have hr' : IsGLB {r : ℝ | ∃ y ∈ K', ∀ z ∈ K', ‖z - y‖ ≤ r} 1 := by
    have hscale : ∀ r, (∃ y ∈ K', ∀ z ∈ K', ‖z - y‖ ≤ r) ↔ ρ * r ∈ R := by
      intro r
      constructor
      · rintro ⟨y, hy, h1⟩
        refine ⟨ρ • y, (hK' y).mp hy, fun z hz => ?_⟩
        have h2 := h1 (c z) ⟨z, hz, rfl⟩
        have h3 : z - ρ • y = ρ • (c z - y) := by rw [smul_sub, hcρ]
        rw [h3, norm_smul, Real.norm_of_nonneg hρ.le]
        exact mul_le_mul_of_nonneg_left h2 hρ.le
      · rintro ⟨y, hy, h1⟩
        refine ⟨c y, ⟨y, hy, rfl⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [← map_sub, hc, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
        exact h1 z hz
    constructor
    · intro r hr
      have h1 := hglb.1 ((hscale r).mp hr)
      nlinarith
    · intro r hr
      have h1 : ρ * r ≤ ρ := hglb.2 fun r' hr' => by
        have h2 := hr ((hscale (ρ⁻¹ * r')).mpr (by rwa [mul_inv_cancel_left₀ hρ0]))
        rwa [← le_inv_mul_iff₀ hρ]
      nlinarith
  obtain ⟨Tr⟩ := exists_switchTree_of_minimal (K := K') hS1 ⟨c p, p, hp, rfl⟩ (hcv.linear_image c.toLinearMap)
    (hw.image_clm c) hT' (fun x _ => by
      show c (extendOne T 1 (ρ • x)) = x
      rw [show extendOne T 1 (ρ • x) = ρ • x from rfl, hc, inv_smul_smul₀ hρ0]) hmin' hr'
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := exists_curve_of_switchTree (hw.image_clm c)
    (hcv.linear_image c.toLinearMap) Tr
  -- back to the original scale
  let m := min 1 ρ⁻¹
  have hm : 0 < m := lt_min one_pos (inv_pos.mpr hρ)
  have hmρ : 0 < m * ρ := mul_pos hm hρ
  have hmρ1 : m * ρ ≤ 1 := by
    calc m * ρ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
      _ = 1 := inv_mul_cancel₀ hρ0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun t => ρ • γ 0 + m • (ρ • γ t - ρ • γ 0), ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have h1 := hγ1.dist_le_mul s hs t ht
    rw [dist_add_left, dist_smul₀, dist_sub_right, dist_smul₀, Real.norm_of_nonneg hm.le,
      Real.norm_of_nonneg hρ.le, ← mul_assoc]
    calc m * ρ * dist (γ s) (γ t) ≤ 1 * dist (γ s) (γ t) :=
          mul_le_mul_of_nonneg_right hmρ1 dist_nonneg
      _ ≤ _ := by rw [one_mul]; exact h1
  · intro t ht
    have h1 := (hK' _).mp (hγ2 ht)
    have h2 := (hK' _).mp (hγ2 h0)
    have h3 := hcv h2 h1 (sub_nonneg.mpr (min_le_left 1 ρ⁻¹)) hm.le (sub_add_cancel 1 m)
    convert h3 using 1
    change ρ • γ 0 + m • (ρ • γ t - ρ • γ 0) = _
    rw [sub_smul, one_smul, smul_sub]
    abel
  · filter_upwards [hγ3] with t ht hd
    refine ht ?_
    have h1 : γ = fun s => (m * ρ)⁻¹ • ((ρ • γ 0 + m • (ρ • γ s - ρ • γ 0)) - (ρ • γ 0 - m • ρ • γ 0)) := by
      funext s
      have h2 : (ρ • γ 0 + m • (ρ • γ s - ρ • γ 0)) - (ρ • γ 0 - m • ρ • γ 0) = (m * ρ) • γ s := by
        rw [smul_sub, mul_smul]; abel
      rw [h2, inv_smul_smul₀ hmρ.ne']
    rw [h1]
    exact (hd.sub_const _).const_smul _

/-- The form of Theorem 7.3 in the abstract, over the real numbers. -/
theorem curve_of_fixFree [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) {C : Set X}
    (hne : C.Nonempty) (hcv : Convex ℝ C) (hw : IsWeaklyCompact ℝ C) {T : S → X → X}
    (hT : IsNonexpRep C T) (hfix : FixSet C T = ∅) :
    ∃ γ : ℝ → X, LipschitzOnWith 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  obtain ⟨K, hKC, h1, h2, h3, h4, h5⟩ := exists_minimal hne hw hcv (T := T) fun s => (hT.1 s).1
  have hTK : IsNonexpRep K T := ⟨fun s => ⟨h4 s, fun x hx y hy => (hT.1 s).2 x (hKC hx) y (hKC hy)⟩,
    fun p u x hx => hT.2 p u x (hKC hx)⟩
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := curve_of_minimal hS h1 h3 (hw.subset hKC h2 h3) hTK h5
    (by
      rw [eq_empty_iff_forall_notMem] at hfix ⊢
      exact fun x hx => hfix x ⟨hKC hx.1, hx.2⟩)
  exact ⟨γ, hγ1, hγ2.mono_right hKC, hγ3⟩

/-- Condition (d) passes to subsets. -/
theorem HasCurveDerivatives.mono {C M : Set X} (h : HasCurveDerivatives C) (hM : M ⊆ C) :
    HasCurveDerivatives M := fun γ hγ hm => h γ hγ (hm.mono_right hM)

/-- Theorem 1.1(1) under condition (d). -/
theorem fix_nonempty [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) {C : Set X}
    (hne : C.Nonempty) (hcv : Convex ℝ C) (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C)
    {T : S → X → X} (hT : IsNonexpRep C T) : (FixSet C T).Nonempty := by
  by_contra hfix
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := curve_of_fixFree hS hne hcv hw hT (not_nonempty_iff_eq_empty.mp hfix)
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := hd γ ⟨1, hγ1⟩ hγ2
  rw [ae_restrict_iff' measurableSet_Icc] at hγ3
  refine hE3.ne' (measure_mono_null (fun t ht => ?_) hγ3)
  exact fun h => h (hE1 ht) (hE4 t ht)

/-- Theorem 1.1(1), (2) under condition (d). -/
theorem retraction_of_curves [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) {C : Set X}
    (hne : C.Nonempty) (hcv : Convex ℝ C) (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C)
    {T : S → X → X} (hT : IsNonexpRep C T) : (FixSet C T).Nonempty ∧
      ∃ P : X → X, IsNonexpRetraction C (FixSet C T) P ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M := by
  refine ⟨fix_nonempty hS hne hcv hw hd hT, sec8_retraction_proof C hne hcv hw T hT.1 ?_⟩
  intro M hMC h1 h2 h3 h4
  obtain ⟨x, hx⟩ := fix_nonempty hS h1 h3 (hw.subset hMC h2 h3) (hd.mono hMC) (T := T)
    ⟨fun s => ⟨h4 s, fun x hx y hy => (hT.1 s).2 x (hMC hx) y (hMC hy)⟩,
      fun p u x hx => hT.2 p u x (hMC hx)⟩
  exact ⟨x, hx.1, hx.2⟩

/-- Theorem 1.1(3) under condition (d). -/
theorem retraction_on_retract [Semigroup S] [Nonempty S] (hS : IsLeftReversible S) {C : Set X}
    (hne : C.Nonempty) (hcv : Convex ℝ C) (hw : IsWeaklyCompact ℝ C) (hd : HasCurveDerivatives C)
    {D : Set X} (hDC : D ⊆ C) (hD : ∃ R, IsNonexpRetraction C D R)
    {T : S → X → X} (hT : IsNonexpRep D T) : (FixSet D T).Nonempty ∧
      ∃ P : X → X, IsNonexpRetraction C (FixSet D T) P ∧
        ∀ M ⊆ D, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo P M M := by
  obtain ⟨R, hR⟩ := hD
  obtain ⟨h1, h2, -, h4⟩ := sec8_retract_domain_proof C D hDC R hR T hT
  obtain ⟨h5, P, h6, h7⟩ := retraction_of_curves hS hne hcv hw hd h1
  rw [h2] at h5 h6
  exact ⟨h5, P, h6, fun M hM h8 h9 h10 => h7 M (hM.trans hDC) h8 h9 (h4 M hM h10)⟩

end Minimal

end BruckLeftReversible
