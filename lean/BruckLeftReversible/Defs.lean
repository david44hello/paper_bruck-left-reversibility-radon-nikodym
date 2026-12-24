-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Definitions

The notions that the formalized statements name, as the paper defines them in Section 1:
algebraic left reversibility (1.3), nonexpansive self-maps of a set (1.1), nonexpansive
representations of a semigroup (1.2), common fixed-point sets, invariant subsets, nonexpansive
retractions, the two-element left-zero and right-zero semigroups of Theorems 1.4 and 1.5, left
and right invariant means on `ℓ^∞(S)`, the simplex of `ℓ¹(ℕ)`, and the two rotations (C.14).

Maps are unbundled maps `X → X` restricted to a set `C` through `Set.MapsTo` and distance bounds
on `C`, so that a map of `C` into itself is any function that sends `C` into `C`.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

/-- Algebraic left reversibility (1.3): any two principal right ideals meet, `aS ∩ bS ≠ ∅`. -/
def IsLeftReversible (S : Type*) [Mul S] : Prop :=
  ∀ a b : S, ∃ x y : S, a * x = b * y

/-- Right reversibility: any two principal left ideals meet, `Sa ∩ Sb ≠ ∅`. -/
def IsRightReversible (S : Type*) [Mul S] : Prop :=
  ∀ a b : S, ∃ x y : S, x * a = y * b

/-- A nonexpansive self-map of `C` (1.1): `T` maps `C` into `C` and `‖Tx - Ty‖ ≤ ‖x - y‖` on `C`. -/
def NonexpansiveOn {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → X) : Prop :=
  Set.MapsTo T C C ∧ ∀ x ∈ C, ∀ y ∈ C, dist (T x) (T y) ≤ dist x y

/-- A nonexpansive representation of `S` on `C` (1.2): each `T s` is a nonexpansive self-map of
`C`, and `T (p * u) x = T p (T u x)` for `x ∈ C`. -/
def IsNonexpRep {S X : Type*} [Mul S] [PseudoMetricSpace X] (C : Set X) (T : S → X → X) : Prop :=
  (∀ s, NonexpansiveOn C (T s)) ∧ ∀ p u : S, ∀ x ∈ C, T (p * u) x = T p (T u x)

/-- The common fixed-point set `Fix_C(S) = {x ∈ C : T s x = x for all s}`. -/
def FixSet {S X : Type*} (C : Set X) (T : S → X → X) : Set X :=
  {x | x ∈ C ∧ ∀ s, T s x = x}

/-- `M` is `S`-invariant: every `T s` maps `M` into `M`. -/
def IsInvariant {S X : Type*} (M : Set X) (T : S → X → X) : Prop :=
  ∀ s, Set.MapsTo (T s) M M

/-- `P` is nonexpansive on `C`, maps `C` into `F`, and fixes every point of `F`. For `F ⊆ C`, as in
all theorems, this says that `P` is a nonexpansive retraction of `C` onto `F`. -/
def IsNonexpRetraction {X : Type*} [PseudoMetricSpace X] (C F : Set X) (P : X → X) : Prop :=
  NonexpansiveOn C P ∧ Set.MapsTo P C F ∧ ∀ x ∈ F, P x = x

/-- The extension of an action of `S` to the monoid `S¹ = S ∪ {1}` of Lemma 2.2, with
`T 1 = id`. -/
def extendOne {S X : Type*} (T : S → X → X) : WithOne S → X → X :=
  fun w => WithOne.recOneCoe (fun x => x) T w

/-- The two-element left-zero semigroup `S₀ = {e₁, e₂}` of Theorem 1.5(1): `x y = x`. -/
def LeftZero2 : Type := Fin 2

/-- The two-element right-zero semigroup `S_r = {s₁, s₂}` of Theorem 1.4(1): `x y = y`. -/
def RightZero2 : Type := Fin 2

instance : Semigroup LeftZero2 where
  mul x _ := x
  mul_assoc _ _ _ := rfl

instance : Semigroup RightZero2 where
  mul _ y := y
  mul_assoc _ _ _ := rfl

instance : DecidableEq LeftZero2 := inferInstanceAs (DecidableEq (Fin 2))
instance : DecidableEq RightZero2 := inferInstanceAs (DecidableEq (Fin 2))
instance : Fintype LeftZero2 := inferInstanceAs (Fintype (Fin 2))
instance : Fintype RightZero2 := inferInstanceAs (Fintype (Fin 2))

/-- The element `e₁` of `S₀`. -/
def LeftZero2.e₁ : LeftZero2 := (0 : Fin 2)

/-- The element `e₂` of `S₀`. -/
def LeftZero2.e₂ : LeftZero2 := (1 : Fin 2)

/-- The element `s₁` of `S_r`. -/
def RightZero2.s₁ : RightZero2 := (0 : Fin 2)

/-- The element `s₂` of `S_r`. -/
def RightZero2.s₂ : RightZero2 := (1 : Fin 2)

/-- A mean on `ℓ^∞(S)` (the bounded real functions on `S`): a linear functional that is
nonnegative on nonnegative functions and takes the value `1` on the constant function `1`. -/
def IsMean {S : Type*} (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : lp (fun _ : S => ℝ) ⊤, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
    ∀ f : lp (fun _ : S => ℝ) ⊤, (∀ x, f x = 1) → m f = 1

/-- A left invariant mean on `ℓ^∞(S)`: a mean with `m(f(a ·)) = m(f)` for every `a ∈ S`. -/
def IsLeftInvariantMean (S : Type*) [Mul S] (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) : Prop :=
  IsMean m ∧ ∀ (a : S) (f g : lp (fun _ : S => ℝ) ⊤), (∀ x, g x = f (a * x)) → m g = m f

/-- A right invariant mean on `ℓ^∞(S)`: a mean with `m(f(· s)) = m(f)` for every `s ∈ S`. -/
def IsRightInvariantMean (S : Type*) [Mul S] (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) : Prop :=
  IsMean m ∧ ∀ (s : S) (f g : lp (fun _ : S => ℝ) ⊤), (∀ x, g x = f (x * s)) → m g = m f

/-- The positive probability simplex of `ℓ¹(ℕ)` in Theorem 1.5(2):
`{x : x n ≥ 0 for all n, ∑ x n = 1}`. -/
def l1Simplex : Set (lp (fun _ : ℕ => ℝ) 1) :=
  {x | (∀ n, 0 ≤ x n) ∧ ∑' n, x n = 1}

/-- The rotation `A` of (C.14). -/
def rotA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

/-- The rotation `B` of (C.14). -/
def rotB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 3 / 5, -4 / 5; 0, 4 / 5, 3 / 5]

end BruckLeftReversible
