-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
import Mathlib.Tactic.Linarith

/-!
# The algebra of left reversibility

Section 1 (commutative semigroups, left amenable semigroups and groups are algebraically left
reversible) and Lemma 2.2 (the adjoined identity and tails).
-/

open Set

namespace BruckLeftReversible

public theorem sec1_comm_left_reversible_proof (S : Type*) [CommSemigroup S] :
    IsLeftReversible S := by
  intro a b
  exact ⟨b, a, mul_comm a b⟩

/-- The indicator of the principal right ideal `a S` as an element of `ℓ^∞(S)`. -/
private noncomputable def idealIndicator {S : Type*} [Mul S] (a : S) : lp (fun _ : S => ℝ) ⊤ :=
  ⟨(Set.range fun x => a * x).indicator 1, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ Set.range fun x => a * x <;> simp [Set.indicator, h]⟩

private theorem idealIndicator_apply {S : Type*} [Mul S] (a x : S) :
    idealIndicator a x = (Set.range fun y => a * y).indicator 1 x := rfl

/-- A left invariant mean gives mean `1` to the indicator of `a S`. -/
private theorem mean_idealIndicator {S : Type*} [Semigroup S]
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsLeftInvariantMean S m) (a : S) :
    m (idealIndicator a) = 1 := by
  have hone : ∀ x, (1 : lp (fun _ : S => ℝ) ⊤) x = 1 := fun x => by
    simp [lp.infty_coeFn_one]
  have hshift : ∀ x, (1 : lp (fun _ : S => ℝ) ⊤) x = idealIndicator a (a * x) := fun x => by
    rw [hone, idealIndicator_apply,
      Set.indicator_of_mem (show a * x ∈ Set.range fun y => a * y from ⟨x, rfl⟩)]
    simp
  rw [← hm.2 a (idealIndicator a) 1 hshift]
  exact hm.1.2 1 hone

public theorem sec1_left_amenable_left_reversible_proof (S : Type*) [Semigroup S]
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsLeftInvariantMean S m) :
    IsLeftReversible S := by
  intro a b
  by_contra hne
  push Not at hne
  have hdisj : ∀ x, idealIndicator a x + idealIndicator b x ≤ 1 := by
    intro x
    simp only [idealIndicator_apply]
    by_cases ha : x ∈ Set.range fun y => a * y
    · have hb : x ∉ Set.range fun y => b * y := by
        rintro ⟨y, rfl⟩
        obtain ⟨z, hz⟩ := ha
        exact hne z y hz
      simp [Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    · by_cases hb : x ∈ Set.range fun y => b * y
      · simp [Set.indicator_of_mem hb, Set.indicator_of_notMem ha]
      · simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  have hpos := hm.1.1 (1 - idealIndicator a - idealIndicator b) (fun x => by
    have hx := hdisj x
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
    linarith)
  have hone : m 1 = 1 := hm.1.2 1 (fun x => by simp [lp.infty_coeFn_one])
  rw [map_sub, map_sub, hone, mean_idealIndicator m hm a, mean_idealIndicator m hm b] at hpos
  linarith

public theorem sec1_group_left_reversible_proof (G : Type*) [Group G] :
    (∀ a : G, Set.range (fun x => a * x) = Set.univ) ∧ IsLeftReversible G := by
  refine ⟨fun a => Set.eq_univ_of_forall fun y => ⟨a⁻¹ * y, by group⟩, fun a b => ?_⟩
  exact ⟨a⁻¹, b⁻¹, by group⟩

public theorem lemma_2_2_1_proof {S X : Type*} [Semigroup S] [PseudoMetricSpace X] (C : Set X)
    (T : S → X → X) (hS : IsLeftReversible S) (hT : IsNonexpRep C T) :
    IsLeftReversible (WithOne S) ∧ IsNonexpRep C (extendOne T) ∧
      FixSet C (extendOne T) = FixSet C T ∧
      ∀ M : Set X, IsInvariant M (extendOne T) ↔ IsInvariant M T := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    induction a using WithOne.cases_on with
    | one => exact ⟨b, 1, by simp⟩
    | coe a =>
      induction b using WithOne.cases_on with
      | one => exact ⟨1, (a : WithOne S), by simp⟩
      | coe b =>
        obtain ⟨x, y, hxy⟩ := hS a b
        exact ⟨(x : WithOne S), (y : WithOne S), by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hxy]⟩
  · intro w
    induction w using WithOne.cases_on with
    | one => exact ⟨fun x hx => hx, fun x _ y _ => le_rfl⟩
    | coe s => exact hT.1 s
  · intro p u x hx
    induction p using WithOne.cases_on with
    | one => simp [extendOne]
    | coe p =>
      induction u using WithOne.cases_on with
      | one => simp [extendOne]
      | coe u =>
        simp only [extendOne, ← WithOne.coe_mul, WithOne.recOneCoe_coe]
        exact hT.2 p u x hx
  · ext x
    simp only [FixSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun s => h (s : WithOne S)⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun w => ?_⟩
      induction w using WithOne.cases_on with
      | one => rfl
      | coe s => exact h s
  · intro M
    constructor
    · intro h s
      exact h (s : WithOne S)
    · intro h w
      induction w using WithOne.cases_on with
      | one => exact fun x hx => hx
      | coe s => exact h s

public theorem lemma_2_2_2_proof {M : Type*} [Monoid M] (hM : IsLeftReversible M) (l : List M) :
    ∃ c : M, ∀ a ∈ l, Set.range (fun r => c * r) ⊆ Set.range (fun r => a * r) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons a l ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨x, y, hxy⟩ := hM a c
    refine ⟨a * x, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rintro _ ⟨r, rfl⟩
      exact ⟨x * r, by show b * (x * r) = b * x * r; rw [mul_assoc]⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := hc b hb ⟨y * r, rfl⟩
      refine ⟨r', ?_⟩
      simp only at hr' ⊢
      rw [hr', hxy, mul_assoc]

public theorem lemma_2_2_3_proof {M : Type*} [Monoid M] (hM : IsLeftReversible M) :
    (∀ p a : M, ∃ b : M, ∀ t ∈ Set.range (fun r => b * r), p * t ∈ Set.range (fun r => a * r)) ∧
      ∀ p b : M, (fun t => p * t) '' Set.range (fun r => b * r) =
        Set.range (fun r => (p * b) * r) := by
  refine ⟨fun p a => ?_, fun p b => ?_⟩
  · obtain ⟨b, c, hbc⟩ := hM p a
    refine ⟨b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact ⟨c * r, by show a * (c * r) = p * (b * r); rw [← mul_assoc, ← mul_assoc, hbc]⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, by simp [mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨b * r, ⟨r, rfl⟩, by simp [mul_assoc]⟩

end BruckLeftReversible
