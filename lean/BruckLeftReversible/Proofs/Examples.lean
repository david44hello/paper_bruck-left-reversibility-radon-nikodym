-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The explicit examples

Theorem 1.4(1) (the right-zero band on the square with the sup norm), Theorem 1.5(1) (the
left-zero semigroup and the free semigroups and monoids acting on `[0,1]`), and the pointwise
identities behind Alspach's map in Theorem 1.5(3).
-/

open Set

namespace BruckLeftReversible

/-! ## Theorem 1.4(1) -/

private theorem rz_ne : RightZero2.s₂ ≠ RightZero2.s₁ := by decide

/-- `δ_{s₁}` as an element of `ℓ^∞(S_r)`. -/
private noncomputable def rzDelta : lp (fun _ : RightZero2 => ℝ) ⊤ :=
  ⟨fun x => if x = RightZero2.s₁ then 1 else 0,
    memℓp_infty (Set.finite_range _).bddAbove⟩

private theorem rz_no_mean (m : lp (fun _ : RightZero2 => ℝ) ⊤ →ₗ[ℝ] ℝ)
    (hm : IsRightInvariantMean RightZero2 m) : False := by
  have h₂ : m 0 = m rzDelta := hm.2 RightZero2.s₂ rzDelta 0 (fun x => by
    show (0 : ℝ) = if RightZero2.s₂ = RightZero2.s₁ then 1 else 0
    rw [ite_eq_right rz_ne])
  have h₁ : m 1 = m rzDelta := hm.2 RightZero2.s₁ rzDelta 1 (fun x => by
    rw [lp.infty_coeFn_one]
    show (1 : ℝ) = if RightZero2.s₁ = RightZero2.s₁ then 1 else 0
    rw [ite_eq_left rfl])
  have hone : m 1 = 1 := hm.1.2 1 (fun x => by rw [lp.infty_coeFn_one]; rfl)
  rw [map_zero] at h₂
  linarith

private theorem sq_dist_first (p q : ℝ × ℝ) :
    dist ((p.1, (0 : ℝ)) : ℝ × ℝ) (q.1, 0) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, dist_self]
  simp only
  exact max_le (le_max_left _ _) (le_trans dist_nonneg (le_max_left _ _))

private theorem sq_dist_max (p q : ℝ × ℝ) :
    dist ((max p.1 p.2, (0 : ℝ)) : ℝ × ℝ) (max q.1 q.2, 0) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only
  refine max_le (abs_max_sub_max_le_max _ _ _ _) ?_
  exact le_trans (abs_nonneg _) (le_max_left _ _)

private theorem nonexp_first :
    NonexpansiveOn (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) :=
  ⟨fun p hp => ⟨hp.1, by norm_num⟩, fun p _ q _ => sq_dist_first p q⟩

private theorem nonexp_max :
    NonexpansiveOn (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ))) :=
  ⟨fun p hp => ⟨⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩, by norm_num⟩,
    fun p _ q _ => sq_dist_max p q⟩

public theorem thm_1_4_1_proof :
    IsLeftReversible RightZero2 ∧ (¬ ∃ m, IsRightInvariantMean RightZero2 m) ∧
      IsNonexpRep (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (fun s : RightZero2 => if s = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
          else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) ∧
      IsNonexpRetraction (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0})
        (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) ∧
      IsNonexpRetraction (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0})
        (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ))) ∧
      FixSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
          (fun s : RightZero2 => if s = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
            else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) =
        Set.Icc (0 : ℝ) 1 ×ˢ {0} ∧
      ¬ ∃ P : ℝ × ℝ → ℝ × ℝ,
        Set.MapsTo P (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0}) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ), P x = x) ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, P (x.1, 0) = P (max x.1 x.2, 0) := by
  -- the two maps fix every point of `F = [0,1] × {0}`
  have fixF₁ : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ), ((p.1, (0 : ℝ)) : ℝ × ℝ) = p := by
    rintro ⟨a, b⟩ ⟨_, hb⟩
    simp only [Set.mem_singleton_iff] at hb
    simp [hb]
  have fixF₂ : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ),
      ((max p.1 p.2, (0 : ℝ)) : ℝ × ℝ) = p := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at hb
    simp only [hb, max_eq_left ha.1]
  have mapsF₁ : Set.MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0}) :=
    fun p hp => ⟨hp.1, rfl⟩
  have mapsF₂ : Set.MapsTo (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ {0}) :=
    fun p hp => ⟨⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩, rfl⟩
  have FsubC : Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at hb
    exact ⟨ha, by simp [hb]⟩
  refine ⟨fun a _ => ⟨a, a, rfl⟩, fun ⟨m, hm⟩ => rz_no_mean m hm, ⟨fun s => ?_, ?_⟩,
    ⟨nonexp_first, mapsF₁, fixF₁⟩, ⟨nonexp_max, mapsF₂, fixF₂⟩, ?_, ?_⟩
  · by_cases hs : s = RightZero2.s₁
    · dsimp only; rw [ite_eq_left hs]; exact nonexp_first
    · dsimp only; rw [ite_eq_right hs]; exact nonexp_max
  · intro p u x hx
    -- `p * u = u` in the right-zero band; `T p` fixes `T u x ∈ F`
    have hux : (if u = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
        else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) x ∈ Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
      by_cases hu : u = RightZero2.s₁
      · rw [ite_eq_left hu]; exact mapsF₁ hx
      · rw [ite_eq_right hu]; exact mapsF₂ hx
    show (if u = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
        else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) x =
      (if p = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
        else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ))))
        ((if u = RightZero2.s₁ then (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
          else (fun p : ℝ × ℝ => (max p.1 p.2, (0 : ℝ)))) x)
    by_cases hp : p = RightZero2.s₁
    · rw [ite_eq_left hp]; exact (fixF₁ _ hux).symm
    · rw [ite_eq_right hp]; exact (fixF₂ _ hux).symm
  · ext x
    constructor
    · rintro ⟨hx, h⟩
      have h₁ := h RightZero2.s₁
      dsimp only at h₁
      rw [ite_eq_left rfl] at h₁
      rw [← h₁]
      exact mapsF₁ hx
    · intro hx
      refine ⟨FsubC hx, fun s => ?_⟩
      by_cases hs : s = RightZero2.s₁
      · dsimp only; rw [ite_eq_left hs]; exact fixF₁ x hx
      · dsimp only; rw [ite_eq_right hs]; exact fixF₂ x hx
  · rintro ⟨P, _, hPfix, hP⟩
    have h := hP ((0 : ℝ), (1 : ℝ)) ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    simp only at h
    rw [max_eq_right zero_le_one, hPfix ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, zero_le_one⟩, rfl⟩,
      hPfix ((1 : ℝ), (0 : ℝ)) ⟨⟨zero_le_one, le_rfl⟩, rfl⟩] at h
    have := congrArg Prod.fst h
    norm_num at this

/-! ## Theorem 1.5(1) -/

private theorem withOne_cases {β : Type*} (w : WithOne β) : w = 1 ∨ ∃ z : β, w = z := by
  induction w using WithOne.cases_on with
  | one => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, rfl⟩

private theorem lz_ne : LeftZero2.e₂ ≠ LeftZero2.e₁ := by decide

private theorem lz_cases : ∀ z : LeftZero2, z ≠ LeftZero2.e₁ → z = LeftZero2.e₂ := by decide

/-- The action of `S₀` on `[0,1]`: `e₁` acts as the constant `0`, `e₂` as the constant `1`. -/
private noncomputable def lzVal (z : LeftZero2) : ℝ := if z = LeftZero2.e₁ then 0 else 1

private theorem lzVal_mem (z : LeftZero2) : lzVal z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold lzVal
  split_ifs <;> norm_num

private theorem lzVal_e₁ : lzVal LeftZero2.e₁ = 0 := by simp [lzVal]

private theorem lzVal_e₂ : lzVal LeftZero2.e₂ = 1 := by simp [lzVal, lz_ne]

private theorem const_nonexp (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    NonexpansiveOn (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => c) :=
  ⟨fun _ _ => hc, fun x _ y _ => by simp [dist_nonneg]⟩

/-- The evaluation at `e₁`, a right invariant mean on `ℓ^∞(S₀)`. -/
private noncomputable def lzMean : lp (fun _ : LeftZero2 => ℝ) ⊤ →ₗ[ℝ] ℝ where
  toFun f := f LeftZero2.e₁
  map_add' f g := by simp
  map_smul' c f := by simp

public theorem thm_1_5_1_proof :
    (IsRightReversible LeftZero2 ∧ (∃ m, IsRightInvariantMean LeftZero2 m) ∧
        ¬ IsLeftReversible LeftZero2) ∧
      (∀ (S : Type*) [Semigroup S] (π : S →ₙ* LeftZero2), Function.Surjective π →
        ∃ T : S → ℝ → ℝ, IsNonexpRep (Set.Icc 0 1) T ∧ (∀ s, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T s) ∧
          (∀ s, Continuous (fun y : WeakSpace ℝ ℝ => toWeakSpace ℝ ℝ (T s ((toWeakSpace ℝ ℝ).symm y)))) ∧
          FixSet (Set.Icc 0 1) T = ∅) ∧
      (∀ (α : Type*) [Nontrivial α], ∃ π : FreeSemigroup α →ₙ* LeftZero2, Function.Surjective π) ∧
      (∀ (α : Type*) [Nontrivial α], ∃ T : FreeMonoid α → ℝ → ℝ, IsNonexpRep (Set.Icc 0 1) T ∧
        T 1 = id ∧ (∀ w, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T w) ∧
        (∀ w, Continuous (fun y : WeakSpace ℝ ℝ => toWeakSpace ℝ ℝ (T w ((toWeakSpace ℝ ℝ).symm y)))) ∧
        FixSet (Set.Icc 0 1) T = ∅) := by
  classical
  refine ⟨⟨fun a _ => ⟨a, a, rfl⟩, ⟨lzMean, ⟨fun f hf => hf _, fun f hf => hf _⟩, ?_⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · intro s f g hfg
    show g LeftZero2.e₁ = f LeftZero2.e₁
    rw [hfg]
    rfl
  · intro h
    obtain ⟨x, y, hxy⟩ := h LeftZero2.e₁ LeftZero2.e₂
    exact lz_ne hxy.symm
  · intro S _ π hπ
    refine ⟨fun s _ => lzVal (π s), ⟨fun s => const_nonexp _ (lzVal_mem _), fun p u x _ => ?_⟩,
      fun s => ⟨AffineMap.const ℝ ℝ (lzVal (π s)), rfl⟩, fun s => continuous_const, ?_⟩
    · show lzVal (π (p * u)) = lzVal (π p)
      rw [map_mul]
      rfl
    · ext x
      simp only [FixSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      obtain ⟨s₁, hs₁⟩ := hπ LeftZero2.e₁
      obtain ⟨s₂, hs₂⟩ := hπ LeftZero2.e₂
      have h₁ := hx s₁
      have h₂ := hx s₂
      rw [hs₁, lzVal_e₁] at h₁
      rw [hs₂, lzVal_e₂] at h₂
      rw [← h₁] at h₂
      norm_num at h₂
  · intro α _
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    refine ⟨⟨fun w => if w.head = a then LeftZero2.e₁ else LeftZero2.e₂, fun x y => rfl⟩, ?_⟩
    intro z
    by_cases hz : z = LeftZero2.e₁
    · exact ⟨FreeSemigroup.of a, by simp [hz]⟩
    · exact ⟨FreeSemigroup.of b, by simp [Ne.symm hab, lz_cases z hz]⟩
  · intro α _
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    -- first letter, as a monoid homomorphism into `S₀ ∪ {1}`
    let φ : FreeMonoid α →* WithOne LeftZero2 :=
      FreeMonoid.lift fun x => ((if x = a then LeftZero2.e₁ else LeftZero2.e₂ : LeftZero2) :
        WithOne LeftZero2)
    let T : FreeMonoid α → ℝ → ℝ := fun w => extendOne (fun z _ => lzVal z) (φ w)
    have hT1 : ∀ w x, φ w = 1 → T w x = x := fun w x h => by
      simp only [T, h, extendOne, WithOne.recOneCoe_one]
    have hTz : ∀ w x (z : LeftZero2), φ w = z → T w x = lzVal z := fun w x z h => by
      simp only [T, h, extendOne, WithOne.recOneCoe_coe]
    refine ⟨T, ⟨fun w => ?_, fun p u x hx => ?_⟩, ?_, fun w => ?_, fun w => ?_, ?_⟩
    · rcases withOne_cases (φ w) with hw | ⟨z, hw⟩
      · exact ⟨fun x hx => by rw [hT1 w x hw]; exact hx, fun x _ y _ => by
          rw [hT1 w x hw, hT1 w y hw]⟩
      · exact ⟨fun x _ => by rw [hTz w x z hw]; exact lzVal_mem z, fun x _ y _ => by
          rw [hTz w x z hw, hTz w y z hw, dist_self]; exact dist_nonneg⟩
    · rcases withOne_cases (φ p) with hp | ⟨z, hp⟩
      · rw [hT1 p _ hp]
        show extendOne (fun z _ => lzVal z) (φ (p * u)) x = T u x
        rw [map_mul, hp, one_mul]
      · rw [hTz p _ z hp]
        apply hTz (p * u) x z
        rcases withOne_cases (φ u) with hu | ⟨t, hu⟩
        · rw [map_mul, hp, hu, mul_one]
        · rw [map_mul, hp, hu, ← WithOne.coe_mul]
          rfl
    · funext x
      exact hT1 1 x (map_one φ)
    · rcases withOne_cases (φ w) with hw | ⟨z, hw⟩
      · exact ⟨AffineMap.id ℝ ℝ, funext fun x => (hT1 w x hw).symm⟩
      · exact ⟨AffineMap.const ℝ ℝ (lzVal z), funext fun x => (hTz w x z hw).symm⟩
    · rcases withOne_cases (φ w) with hw | ⟨z, hw⟩
      · rw [show T w = id from funext fun x => hT1 w x hw]
        exact continuous_id
      · rw [show T w = fun _ => lzVal z from funext fun x => hTz w x z hw]
        exact continuous_const
    · ext x
      simp only [FixSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      have h₁ := hx (FreeMonoid.of a)
      have h₂ := hx (FreeMonoid.of b)
      rw [hTz _ x LeftZero2.e₁ (by simp [φ]), lzVal_e₁] at h₁
      rw [hTz _ x LeftZero2.e₂ (by simp [φ, Ne.symm hab]), lzVal_e₂] at h₂
      rw [← h₁] at h₂
      norm_num at h₂

/-! ## Theorem 1.5(3), the pointwise identities -/

private theorem phi_sum (u : ℝ) : min 2 (2 * u) + max 0 (2 * u - 2) = 2 * u := by
  rcases le_total u 1 with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private theorem phi_abs_of_le (u v : ℝ) (huv : u ≤ v) :
    |min 2 (2 * u) - min 2 (2 * v)| + |max 0 (2 * u - 2) - max 0 (2 * v - 2)| =
      2 * |u - v| := by
  have h₁ : min 2 (2 * u) - min 2 (2 * v) ≤ 0 := by
    have := min_le_min (le_refl (2 : ℝ)) (show 2 * u ≤ 2 * v by linarith)
    linarith
  have h₂ : max 0 (2 * u - 2) - max 0 (2 * v - 2) ≤ 0 := by
    have := max_le_max (le_refl (0 : ℝ)) (show 2 * u - 2 ≤ 2 * v - 2 by linarith)
    linarith
  rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos (by linarith : u - v ≤ 0)]
  have := phi_sum u
  have := phi_sum v
  linarith

public theorem thm_1_5_3_pointwise_proof :
    Set.MapsTo (fun u : ℝ => min 2 (2 * u)) (Set.Icc 0 2) (Set.Icc 0 2) ∧
      Set.MapsTo (fun u : ℝ => max 0 (2 * u - 2)) (Set.Icc 0 2) (Set.Icc 0 2) ∧
      MonotoneOn (fun u : ℝ => min 2 (2 * u)) (Set.Icc 0 2) ∧
      MonotoneOn (fun u : ℝ => max 0 (2 * u - 2)) (Set.Icc 0 2) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 2, min 2 (2 * u) + max 0 (2 * u - 2) = 2 * u) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 2, ∀ v ∈ Set.Icc (0 : ℝ) 2,
        |min 2 (2 * u) - min 2 (2 * v)| + |max 0 (2 * u - 2) - max 0 (2 * v - 2)| =
          2 * |u - v|) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = u ^ 2) ∧
      (∀ u ∈ Set.Icc (1 : ℝ) 2,
        ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = (2 - u) ^ 2) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 2, 0 < ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2) := by
  have sq₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = u ^ 2 := by
    intro u hu
    rw [min_eq_right (by linarith [hu.2]), max_eq_left (by linarith [hu.2])]
    ring
  have sq₂ : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      ((min 2 (2 * u)) ^ 2 + (max 0 (2 * u - 2)) ^ 2) / 2 - u ^ 2 = (2 - u) ^ 2 := by
    intro u hu
    rw [min_eq_left (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]
    ring
  refine ⟨fun u hu => ⟨le_min (by norm_num) (by linarith [hu.1]), min_le_left _ _⟩,
    fun u hu => ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hu.2])⟩,
    fun u _ v _ huv => min_le_min le_rfl (by linarith),
    fun u _ v _ huv => max_le_max le_rfl (by linarith),
    fun u _ => phi_sum u, fun u _ v _ => ?_, sq₁, sq₂, fun u hu => ?_⟩
  · rcases le_total u v with h | h
    · exact phi_abs_of_le u v h
    · rw [abs_sub_comm (min 2 (2 * u)), abs_sub_comm (max 0 (2 * u - 2)), abs_sub_comm u]
      exact phi_abs_of_le v u h
  · rcases le_total u 1 with h | h
    · rw [sq₁ u ⟨hu.1.le, h⟩]
      exact pow_pos hu.1 2
    · rw [sq₂ u ⟨h, hu.2.le⟩]
      have : 0 < 2 - u := by linarith [hu.2]
      positivity

end BruckLeftReversible
