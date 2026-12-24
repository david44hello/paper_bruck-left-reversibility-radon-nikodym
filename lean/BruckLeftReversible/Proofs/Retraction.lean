-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Zorn

/-!
# The retraction from the invariant-subset fixed-point property

Use weak coordinates in the product space of all maps to express the compactness
argument. Values outside the domain may be arbitrary points of the domain. This
keeps the product compact without imposing a continuity assumption on the given maps.
-/

public section
open Set
namespace BruckLeftReversible
namespace Retraction
noncomputable section

variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private abbrev WMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → WeakSpace ℝ E

private def val (P : WMap X) (x : X) : X := (toWeakSpace ℝ X).symm (P x)

private def lift (P : X → X) : WMap X := fun x => toWeakSpace ℝ X (P x)

@[simp] private lemma val_lift (P : X → X) (x : X) :
    val (lift P) x = P x := (toWeakSpace ℝ X).symm_apply_apply _

private def controls (C : Set X) (d : X → X → ℝ) (P : WMap X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ‖val P x - val P y‖ ≤ d x y

private def profile (P : WMap X) (x y : X) : ℝ := ‖val P x - val P y‖

private def invariant (C : Set X) (T : S → X → X) (M : Set X) : Prop :=
  M ⊆ C ∧ IsClosed M ∧ Convex ℝ M ∧ ∀ s, MapsTo (T s) M M

private def admissible (C : Set X) (T : S → X → X) : Set (WMap X) :=
  {P | (∀ x, val P x ∈ C) ∧ controls C (fun x y => ‖x - y‖) P ∧
    (∀ x ∈ FixSet C T, val P x = x) ∧
    ∀ M, invariant C T M → ∀ x ∈ M, val P x ∈ M}

private lemma closed_weak {M : Set X} (hcl : IsClosed M) (hcv : Convex ℝ M) :
    IsClosed (toWeakSpace ℝ X '' M) := by
  have h := hcv.toWeakSpace_closure ℝ
  rw [hcl.closure_eq] at h
  exact h.symm ▸ isClosed_closure

private lemma closed_all {Y : Type*} [TopologicalSpace Y] {ι : Sort*}
    {p : ι → Y → Prop} (h : ∀ i, IsClosed {y | p i y}) : IsClosed {y | ∀ i, p i y} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

private lemma controls_closed (C : Set X) (d : X → X → ℝ) :
    IsClosed {P : WMap X | controls C d P} := by
  unfold controls
  refine closed_all fun x => closed_all fun _ => closed_all fun y => closed_all fun _ => ?_
  let ball := Metric.closedBall (0 : X) (d x y)
  have hc := closed_weak (M := ball) Metric.isClosed_closedBall (convex_closedBall _ _)
  have h : {P : WMap X | ‖val P x - val P y‖ ≤ d x y} =
      (fun P => P x - P y) ⁻¹' (toWeakSpace ℝ X '' ball) := by
    ext P
    change ‖val P x - val P y‖ ≤ d x y ↔ P x - P y ∈ toWeakSpace ℝ X '' ball
    rw [show P x - P y = toWeakSpace ℝ X (val P x - val P y) by simp [val]]
    rw [(toWeakSpace ℝ X).injective.mem_set_image]
    simp [ball, Metric.mem_closedBall]
  rw [h]
  exact hc.preimage ((continuous_apply x).sub (continuous_apply y))

private lemma val_mem_iff {P : WMap X} {x : X} {M : Set X} :
    val P x ∈ M ↔ P x ∈ toWeakSpace ℝ X '' M := by
  constructor
  · exact fun hx => ⟨_, hx, (toWeakSpace ℝ X).apply_symm_apply _⟩
  · rintro ⟨y, hy, he⟩
    simpa [val, ← he] using hy

private lemma admissible_compact (C : Set X) (T : S → X → X)
    (hw : IsCompact (toWeakSpace ℝ X '' C)) : IsCompact (admissible C T) := by
  have box : IsCompact (univ.pi (fun _ : X => toWeakSpace ℝ X '' C)) :=
    isCompact_univ_pi fun _ => hw
  refine box.of_isClosed_subset ?_ ?_
  · unfold admissible
    simp only [ofPred_and]
    refine IsClosed.inter ?_ ((controls_closed _ _).inter (IsClosed.inter ?_ ?_))
    · refine closed_all fun x => ?_
      convert hw.isClosed.preimage (continuous_apply (A := fun _ : X => WeakSpace ℝ X) x) using 1
      ext P
      change val P x ∈ C ↔ P x ∈ toWeakSpace ℝ X '' C
      exact val_mem_iff
    · refine closed_all fun x => closed_all fun _ => ?_
      simp only [val, LinearEquiv.symm_apply_eq]
      exact isClosed_eq (continuous_apply _) continuous_const
    · refine closed_all fun M => closed_all fun h => closed_all fun x => closed_all fun _ => ?_
      have hc := closed_weak h.2.1 h.2.2.1
      convert hc.preimage (continuous_apply (A := fun _ : X => WeakSpace ℝ X) x) using 1
      ext P
      change val P x ∈ M ↔ P x ∈ toWeakSpace ℝ X '' M
      exact val_mem_iff
  · intro P hp x _
    exact ⟨_, hp.1 x, (toWeakSpace ℝ X).apply_symm_apply _⟩

/-- Compact lower sections yield a minimal pairwise distance profile. -/
private lemma minimal_profile (C : Set X) (K : Set (WMap X)) (hne : K.Nonempty)
    (hk : IsCompact K) :
    ∃ P ∈ K, ∀ Q ∈ K, controls C (profile P) Q → controls C (profile Q) P := by
  let r : K → K → Prop := fun P Q => controls C (profile P.val) Q.val
  have hr : ∀ P, r P P := fun _ _ _ _ _ => le_rfl
  have ht : ∀ {P Q R}, r P Q → r Q R → r P R :=
    fun {_ _ _} hp hq x hx y hy => le_trans (hq x hx y hy) (hp x hx y hy)
  have : Nonempty K := hne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Std.Refl r := ⟨hr⟩
  suffices h : ∃ P, ∀ Q, r P Q → r Q P from by
    obtain ⟨P, hp⟩ := h
    exact ⟨P, P.property, fun Q hq => hp ⟨Q, hq⟩⟩
  refine exists_maximal_of_nonempty_chains_bounded ?_ ht
  intro c hc hcne
  have := hcne.to_subtype
  let low : c → Set K := fun P => {Q | r P.val Q}
  have hl : ∀ P, IsClosed (low P) := fun P =>
    (controls_closed C (profile P.val.val)).preimage continuous_subtype_val
  have hd : Directed (· ⊇ ·) low := by
    intro P Q
    obtain ⟨R, hR, hP, hQ⟩ := hc.directedOn P P.property Q Q.property
    exact ⟨⟨R, hR⟩, fun _ h => ht hP h, fun _ h => ht hQ h⟩
  obtain ⟨R, hR⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    low hd (fun P => ⟨P.val, hr _⟩) (fun P => (hl P).isCompact) hl
  exact ⟨R, fun P hp => mem_iInter.mp hR ⟨P, hp⟩⟩

variable {C : Set X} {T : S → X → X}

private lemma extend_id (hne : C.Nonempty) : (admissible C T).Nonempty := by
  classical
  obtain ⟨c, hc⟩ := hne
  let P := lift (fun x => if x ∈ C then x else c)
  have hi : ∀ x ∈ C, val P x = x := fun x hx => by simp [P, hx]
  refine ⟨P, ?_, ?_, fun x hx => hi x hx.1, ?_⟩
  · intro x
    by_cases hx : x ∈ C <;> simp [P, hx, hc]
  · intro x hx y hy
    rw [hi x hx, hi y hy]
  · intro M hM x hx
    rwa [hi x (hM.1 hx)]

private lemma admissible_comp {P : WMap X} (hP : P ∈ admissible C T)
    {Q : X → X} (hQ : NonexpansiveOn C Q) (hfix : ∀ x ∈ FixSet C T, Q x = x)
    (hinv : ∀ M, invariant C T M → MapsTo Q M M) :
    lift (Q ∘ val P) ∈ admissible C T ∧ controls C (profile P) (lift (Q ∘ val P)) := by
  have h : controls C (profile P) (lift (Q ∘ val P)) := by
    intro x _ y _
    simpa only [val_lift, Function.comp_apply, profile, dist_eq_norm] using
      hQ.2 _ (hP.1 x) _ (hP.1 y)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h⟩
  · intro x
    rw [val_lift]
    exact hQ.1 (hP.1 x)
  · exact fun x hx y hy => (h x hx y hy).trans (hP.2.1 x hx y hy)
  · intro x hx
    rw [val_lift, Function.comp_apply, hP.2.2.1 x hx, hfix x hx]
  · intro M hM x hx
    rw [val_lift]
    exact hinv M hM (hP.2.2.2 M hM x hx)

private lemma admissible_avg (hcv : Convex ℝ C) {P Q : WMap X}
    (hp : P ∈ admissible C T) (hq : Q ∈ admissible C T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lift (fun x => a • val P x + b • val Q x) ∈ admissible C T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [val_lift]
    exact hcv (hp.1 x) (hq.1 x) ha hb hab
  · intro x hx y hy
    simp only [val_lift]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hl := add_le_add (mul_le_mul_of_nonneg_left (hp.2.1 x hx y hy) ha)
      (mul_le_mul_of_nonneg_left (hq.2.1 x hx y hy) hb)
    rwa [← add_mul, hab, one_mul] at hl
  · intro x hx
    rw [val_lift, hp.2.2.1 x hx, hq.2.2.1 x hx, ← add_smul, hab, one_smul]
  · intro M hM x hx
    rw [val_lift]
    exact hM.2.2.1 (hp.2.2.2 M hM x hx) (hq.2.2.2 M hM x hx) ha hb hab

/-- Evaluation at a point produces a closed convex invariant subset of the domain. -/
private lemma evaluation (hcv : Convex ℝ C) (hT : ∀ s, NonexpansiveOn C (T s))
    (hk : IsCompact (admissible C T)) (x : X) :
    invariant C T ((fun Q => val Q x) '' admissible C T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨P, hp, rfl⟩
    exact hp.1 x
  · have hw := (hk.image (continuous_apply x)).isClosed
    have he : (fun Q => val Q x) '' admissible C T =
        (toWeakSpace ℝ X) ⁻¹' ((fun Q => Q x) '' admissible C T) := by
      ext y
      simp [val, LinearEquiv.symm_apply_eq]
    rw [he]
    exact hw.preimage (toWeakSpaceCLM ℝ X).continuous
  · rintro _ ⟨P, hp, rfl⟩ _ ⟨Q, hq, rfl⟩ a b ha hb hab
    exact ⟨_, admissible_avg hcv hp hq ha hb hab, val_lift _ _⟩
  · rintro s _ ⟨P, hp, rfl⟩
    have h := (admissible_comp hp (hT s) (fun _ hx => hx.2 s)
      (fun _ hM => hM.2.2.2 s)).1
    exact ⟨_, h, val_lift _ _⟩

private lemma nonexp {P : WMap X} (hp : P ∈ admissible C T) :
    NonexpansiveOn C (val P) := by
  refine ⟨fun {x} _ => hp.1 x, ?_⟩
  intro x hx y hy
  simpa only [dist_eq_norm] using hp.2.1 x hx y hy

end
end Retraction
open Retraction

/-- Section 8. The fixed-point property is an explicit hypothesis of this deduction. -/
theorem sec8_retraction_proof {S X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X)
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCw : IsCompact (toWeakSpace ℝ X '' C))
    (T : S → X → X) (hT : ∀ s, NonexpansiveOn C (T s))
    (hfix : ∀ M ⊆ C, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T →
      ∃ x ∈ M, ∀ s, T s x = x) :
    ∃ P : X → X, IsNonexpRetraction C (FixSet C T) P ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → Set.MapsTo P M M := by
  have hk := admissible_compact C T hCw
  obtain ⟨P, hp, hmin⟩ := minimal_profile C _ (extend_id hCne) hk
  refine ⟨val P, ⟨nonexp hp, ?_, hp.2.2.1⟩, ?_⟩
  · intro a ha
    have hm := evaluation hCconv hT hk (val P a)
    obtain ⟨c, ⟨Q, hq, he⟩, hc⟩ := hfix _ hm.1 ⟨_, P, hp, rfl⟩ hm.2.1 hm.2.2.1 hm.2.2.2
    have hcf : c ∈ FixSet C T := ⟨he ▸ hq.1 (val P a), hc⟩
    obtain ⟨hr, hle⟩ := admissible_comp hp (nonexp hq) hq.2.2.1
      (fun M hM {_} hx => hq.2.2.2 M hM _ hx)
    have hdist := hmin _ hr hle a ha c hcf.1
    change val Q (val P a) = c at he
    simp only [profile, val_lift, Function.comp_apply, he, hp.2.2.1 c hcf,
      hq.2.2.1 c hcf, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hdist
    exact hdist.symm ▸ hcf
  · intro M hM hcl hconv hinv x hx
    exact hp.2.2.2 M ⟨hM, hcl, hconv, hinv⟩ x hx

end BruckLeftReversible
