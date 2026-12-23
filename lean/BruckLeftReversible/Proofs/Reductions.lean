-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The elementary reductions

The isometry clauses of Theorem 1.2, the reduction in the proof of Theorem 1.3 (Section 9), and
the reduction in the proof of Theorem 1.1(3) (Section 8).
-/

open Set

namespace BruckLeftReversible

public theorem thm_1_2_isometries_proof {G X : Type*} [Group G] [PseudoMetricSpace X] (D : Set X)
    (T : G → X → X) (hT : IsNonexpRep D T) :
    ((∀ x ∈ D, T 1 x = x) → ∀ g : G,
        (∀ x ∈ D, ∀ y ∈ D, dist (T g x) (T g y) = dist x y) ∧ Set.SurjOn (T g) D D) ∧
      IsNonexpRetraction D (T 1 '' D) (T 1) ∧
      ∀ g : G, Set.MapsTo (T g) (T 1 '' D) (T 1 '' D) ∧
        (∀ x ∈ T 1 '' D, ∀ y ∈ T 1 '' D, dist (T g x) (T g y) = dist x y) ∧
        Set.SurjOn (T g) (T 1 '' D) (T 1 '' D) := by
  obtain ⟨hne, hlaw⟩ := hT
  have inv_left : ∀ g, ∀ x ∈ D, T g⁻¹ (T g x) = T 1 x := fun g x hx => by
    rw [← hlaw g⁻¹ g x hx, inv_mul_cancel]
  have inv_right : ∀ g, ∀ x ∈ D, T g (T g⁻¹ x) = T 1 x := fun g x hx => by
    rw [← hlaw g g⁻¹ x hx, mul_inv_cancel]
  have one_right : ∀ g, ∀ x ∈ D, T g (T 1 x) = T g x := fun g x hx => by
    rw [← hlaw g 1 x hx, mul_one]
  have one_left : ∀ g, ∀ x ∈ D, T 1 (T g x) = T g x := fun g x hx => by
    rw [← hlaw 1 g x hx, one_mul]
  have fix0 : ∀ x ∈ T 1 '' D, T 1 x = x := by
    rintro _ ⟨z, hz, rfl⟩
    exact one_left 1 z hz
  have sub0 : T 1 '' D ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hne 1).1 hz
  have maps0 : ∀ g, Set.MapsTo (T g) (T 1 '' D) (T 1 '' D) := by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨T g z, (hne g).1 hz, by rw [one_left g z hz, one_right g z hz]⟩
  have iso : ∀ g, ∀ x ∈ D, ∀ y ∈ D, T 1 x = x → T 1 y = y →
      dist (T g x) (T g y) = dist x y := by
    intro g x hx y hy h1x h1y
    apply le_antisymm ((hne g).2 x hx y hy)
    calc dist x y = dist (T g⁻¹ (T g x)) (T g⁻¹ (T g y)) := by
          rw [inv_left g x hx, inv_left g y hy, h1x, h1y]
      _ ≤ dist (T g x) (T g y) := (hne g⁻¹).2 _ ((hne g).1 hx) _ ((hne g).1 hy)
  have surj : ∀ g, ∀ x ∈ D, T 1 x = x → T g (T g⁻¹ x) = x := fun g x hx h1 => by
    rw [inv_right g x hx, h1]
  refine ⟨fun h1 g => ⟨fun x hx y hy => iso g x hx y hy (h1 x hx) (h1 y hy),
      fun x hx => ⟨T g⁻¹ x, (hne g⁻¹).1 hx, surj g x hx (h1 x hx)⟩⟩,
    ⟨hne 1, fun x hx => ⟨x, hx, rfl⟩, fix0⟩,
    fun g => ⟨maps0 g, fun x hx y hy => iso g x (sub0 hx) y (sub0 hy) (fix0 x hx) (fix0 y hy),
      fun x hx => ⟨T g⁻¹ x, maps0 g⁻¹ hx, surj g x (sub0 hx) (fix0 x hx)⟩⟩⟩

/-- Every word in the retractions fixes the range of every retraction far enough down the family. -/
private theorem word_absorbs {X ι : Type*} [PseudoMetricSpace X] (C : Set X)
    (F : ι → Set X) (hdir : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (ρ : ι → Function.End C)
    (hρ : ∀ i, LipschitzWith 1 (ρ i : C → C) ∧ (∀ x : C, ((ρ i : C → C) x : X) ∈ F i) ∧
      ∀ x : C, (x : X) ∈ F i → (ρ i : C → C) x = x)
    (w : Function.End C) (hw : w ∈ Subsemigroup.closure (Set.range ρ)) :
    ∃ i, ∀ j, F j ⊆ F i → ∀ x : C, (w : C → C) ((ρ j : C → C) x) = (ρ j : C → C) x := by
  induction hw using Subsemigroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact ⟨i, fun j hji x => (hρ i).2.2 _ (hji ((hρ j).2.1 x))⟩
  | mul w₁ w₂ _ _ ih₁ ih₂ =>
    obtain ⟨i₁, h₁⟩ := ih₁
    obtain ⟨i₂, h₂⟩ := ih₂
    obtain ⟨k, hk⟩ := hdir i₁ i₂
    refine ⟨k, fun j hjk x => ?_⟩
    have hj₁ : F j ⊆ F i₁ := fun y hy => (hk (hjk hy)).1
    have hj₂ : F j ⊆ F i₂ := fun y hy => (hk (hjk hy)).2
    show (w₁ : C → C) ((w₂ : C → C) ((ρ j : C → C) x)) = (ρ j : C → C) x
    rw [h₂ j hj₂ x, h₁ j hj₁ x]

public theorem thm_1_3_reduction_proof {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι] (C : Set X)
    (F : ι → Set X) (hFC : ∀ i, F i ⊆ C) (hFne : ∀ i, (F i).Nonempty)
    (hdir : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (ρ : ι → Function.End C)
    (hρ : ∀ i, LipschitzWith 1 (ρ i : C → C) ∧ (∀ x : C, ((ρ i : C → C) x : X) ∈ F i) ∧
      ∀ x : C, (x : X) ∈ F i → (ρ i : C → C) x = x) :
    IsLeftReversible (Subsemigroup.closure (Set.range ρ)) ∧
      (∀ w ∈ Subsemigroup.closure (Set.range ρ), LipschitzWith 1 (w : C → C)) ∧
      (∀ x : C, (∀ w ∈ Subsemigroup.closure (Set.range ρ), (w : C → C) x = x) ↔
        (x : X) ∈ ⋂ i, F i) ∧
      ∀ M : Set C, (∀ w ∈ Subsemigroup.closure (Set.range ρ), Set.MapsTo (w : C → C) M M) ↔
        ∀ i, Set.MapsTo (ρ i : C → C) M M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨i, hi⟩ := word_absorbs C F hdir ρ hρ a ha
    obtain ⟨j, hj⟩ := word_absorbs C F hdir ρ hρ b hb
    obtain ⟨k, hk⟩ := hdir i j
    have hmem : ρ k ∈ Subsemigroup.closure (Set.range ρ) := Subsemigroup.subset_closure ⟨k, rfl⟩
    refine ⟨⟨ρ k, hmem⟩, ⟨ρ k, hmem⟩, Subtype.ext ?_⟩
    show (fun z => (a : C → C) ((ρ k : C → C) z)) = fun z => (b : C → C) ((ρ k : C → C) z)
    funext z
    rw [hi k (fun y hy => (hk hy).1) z, hj k (fun y hy => (hk hy).2) z]
  · intro w hw
    induction hw using Subsemigroup.closure_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact (hρ i).1
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      show LipschitzWith 1 ((w₁ : C → C) ∘ (w₂ : C → C))
      simpa using ih₁.comp ih₂
  · intro x
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun i => by
        have hx := h (ρ i) (Subsemigroup.subset_closure ⟨i, rfl⟩)
        rw [← hx]
        exact (hρ i).2.1 x
    · intro hx w hw
      have hx' := Set.mem_iInter.mp hx
      induction hw using Subsemigroup.closure_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact (hρ i).2.2 x (hx' i)
      | mul w₁ w₂ _ _ ih₁ ih₂ =>
        show (w₁ : C → C) ((w₂ : C → C) x) = x
        rw [ih₂, ih₁]
  · intro M
    constructor
    · intro h i
      exact h (ρ i) (Subsemigroup.subset_closure ⟨i, rfl⟩)
    · intro h w hw
      induction hw using Subsemigroup.closure_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact h i
      | mul w₁ w₂ _ _ ih₁ ih₂ =>
        exact ih₁.comp ih₂

public theorem sec8_retract_domain_proof {S X : Type*} [Mul S] [Nonempty S] [PseudoMetricSpace X]
    (C D : Set X) (hDC : D ⊆ C) (R : X → X) (hR : IsNonexpRetraction C D R) (T : S → X → X)
    (hT : IsNonexpRep D T) :
    IsNonexpRep C (fun s x => T s (R x)) ∧ FixSet C (fun s x => T s (R x)) = FixSet D T ∧
      D = {x | x ∈ C ∧ R x = x} ∧
      ∀ M ⊆ D, IsInvariant M T → IsInvariant M (fun s x => T s (R x)) := by
  obtain ⟨⟨_, hRd⟩, hRmaps, hRfix⟩ := hR
  obtain ⟨hne, hlaw⟩ := hT
  refine ⟨⟨fun s => ⟨fun x hx => hDC ((hne s).1 (hRmaps hx)), fun x hx y hy => ?_⟩,
      fun p u x hx => ?_⟩, ?_, ?_, ?_⟩
  · exact ((hne s).2 _ (hRmaps hx) _ (hRmaps hy)).trans (hRd x hx y hy)
  · show T (p * u) (R x) = T p (R (T u (R x)))
    rw [hRfix _ ((hne u).1 (hRmaps hx)), hlaw p u _ (hRmaps hx)]
  · ext x
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨s⟩ := ‹Nonempty S›
      have hxD : x ∈ D := by
        rw [← h s]
        exact (hne s).1 (hRmaps hx)
      have hRx : R x = x := hRfix x hxD
      refine ⟨hxD, fun t => ?_⟩
      have := h t
      simp only [hRx] at this
      exact this
    · rintro ⟨hx, h⟩
      exact ⟨hDC hx, fun s => by simp only [hRfix x hx, h s]⟩
  · ext x
    constructor
    · intro hx
      exact ⟨hDC hx, hRfix x hx⟩
    · rintro ⟨hx, hRx⟩
      rw [← hRx]
      exact hRmaps hx
  · intro M hMD hM s x hx
    show T s (R x) ∈ M
    rw [hRfix x (hMD hx)]
    exact hM s hx

end BruckLeftReversible
