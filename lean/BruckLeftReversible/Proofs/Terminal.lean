-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import BruckLeftReversible.Proofs.Detector
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Exact lifted terminal assignments

A finite set of allowed edge labels and a depth bound suffice. Choose a common
right multiple at each depth, then extend all the subtrees. Passing to an
ultrafilter over these two parameters retains every fixed edge constraint.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Set

namespace Terminal

open Filter

variable {S X : Type*} [Monoid S] {K : Set X} {T : S → X → X}

private abbrev Address (S : Type*) := List (S × ℕ+)

private lemma finite_lifts (hS : IsLeftReversible S) (hmap : ∀ s, MapsTo (T s) K K)
    (hmul : ∀ p u, ∀ x ∈ K, T (p * u) x = T p (T u x))
    (F : Finset S) (n : ℕ) :
    ∃ a : S, ∀ x ∈ K, ∃ b : Address S → K, (b [] : X) = T a x ∧
      ∀ w : Address S, w.length < n → ∀ t ∈ F, ∀ m : ℕ+,
        (b w : X) = T t (b (w ++ [(t, m)])) := by
  classical
  induction n with
  | zero =>
    refine ⟨1, fun x hx => ⟨fun _ => ⟨T 1 x, hmap 1 hx⟩, rfl, ?_⟩⟩
    intro w hw
    exact (Nat.not_lt_zero _ hw).elim
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨a, ha⟩ := Detector.common_tail hS F (fun t y => ∃ r : S, y = t * d * r)
      (fun t _ => ⟨t * d, fun r => ⟨r, rfl⟩⟩)
    have hr : ∀ t : S, ∃ r : S, t ∈ F → a = t * d * r := by
      intro t
      by_cases ht : t ∈ F
      · obtain ⟨r, he⟩ := ha t ht 1
        exact ⟨r, fun _ => by simpa using he⟩
      · exact ⟨1, fun h => (ht h).elim⟩
    choose r hroot using hr
    refine ⟨a, fun x hx => ?_⟩
    choose c hc hl using fun t => hd (T (r t) x) (hmap _ hx)
    let b : Address S → K
      | [] => ⟨T a x, hmap a hx⟩
      | (t, _) :: w => c t w
    refine ⟨b, rfl, ?_⟩
    rintro (_ | ⟨⟨s, k⟩, w⟩) hw t ht m
    · change T a x = T t (c t [])
      rw [hc t, hroot t ht, mul_assoc, hmul _ _ x hx, hmul _ _ x hx]
    · exact hl s w (Nat.lt_of_succ_lt_succ hw) t ht m

/-- The exact lifting property itself uses only the semigroup action law. -/
theorem exact_lifts (hS : IsLeftReversible S) (hne : K.Nonempty)
    (hmap : ∀ s, MapsTo (T s) K K)
    (hmul : ∀ p u, ∀ x ∈ K, T (p * u) x = T p (T u x)) :
    ∃ U : Ultrafilter (List (S × ℕ+) → K),
      ∀ w t m, {b | (b w : X) = T t (b (w ++ [(t, m)]))} ∈ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  have h : ∀ i : ℕ × Finset S, ∃ b : Address S → K,
      ∀ w : Address S, w.length < i.1 → ∀ t ∈ i.2, ∀ m : ℕ+,
        (b w : X) = T t (b (w ++ [(t, m)])) := by
    intro i
    obtain ⟨_, ha⟩ := finite_lifts hS hmap hmul i.2 i.1
    obtain ⟨b, _, hb⟩ := ha x hx
    exact ⟨b, hb⟩
  choose b hb using h
  refine ⟨Ultrafilter.map b (Ultrafilter.of atTop), fun w t m => ?_⟩
  apply Ultrafilter.mem_map.mpr
  apply Ultrafilter.of_le
  apply mem_of_superset (mem_atTop (w.length + 1, ({t} : Finset S)))
  intro i hi
  exact hb i w hi.1 t (hi.2 (Finset.mem_singleton_self t)) m

end Terminal

/-- Proposition 5.1. Exact lifts, range constraints and ball bounds for one ultrafilter. -/
theorem prop_5_1_proof {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsLeftReversible S) (K : Set X) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hw : IsCompact (toWeakSpace ℝ X '' K)) (T : S → X → X) (hT : IsNonexpRep K T)
    (hmin : ∀ M ⊆ K, M.Nonempty → IsClosed M → Convex ℝ M → IsInvariant M T → M = K)
    (hr : IsGLB {r : ℝ | ∃ y ∈ K, ∀ z ∈ K, ‖z - y‖ ≤ r} 1) :
    ∃ U : Ultrafilter (List (S × ℕ+) → K),
      (∀ w t m, {b | (b w : X) = T t (b (w ++ [(t, m)]))} ∈ U) ∧
      (∀ w a, {b | (b w : X) ∈ T a '' K} ∈ U) ∧
      (∀ w, ∀ y ∈ K, ∀ δ : ℝ, 0 < δ → {b | ‖(b w : X) - y‖ ≤ 1 + δ} ∈ U) := by
  obtain ⟨U, hu⟩ := Terminal.exact_lifts hS hne (fun s => (hT.1 s).1) hT.2
  have hrange : ∀ w a, {b | (b w : X) ∈ T a '' K} ∈ U := by
    intro w a
    apply Filter.mem_of_superset (hu w a 1)
    intro b hb
    exact ⟨_, (b (w ++ [(a, 1)])).property, hb.symm⟩
  refine ⟨U, hu, hrange, fun w y hy δ hδ => ?_⟩
  obtain ⟨a, ha⟩ := lemma_3_2_1_proof hS K hne hcv hw T hT hmin hr {y}
    (singleton_subset_iff.mpr hy) (singleton_nonempty _) isCompact_singleton δ hδ
  apply Filter.mem_of_superset (hrange w a)
  rintro b ⟨z, hz, he⟩
  change ‖(b w : X) - y‖ ≤ 1 + δ
  rw [← he]
  simpa only [mul_one] using ha 1 z hz y (mem_singleton _)

end BruckLeftReversible
