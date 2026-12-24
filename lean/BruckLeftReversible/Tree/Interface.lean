-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces

/-!
# The switching tree, as Section 7 uses it

A node of the tree is the list of the child numbers on its path, the deepest number first, so the
root is `[]` and the children of `u` are `i :: u` with `i < deg u`. For every depth `N`, the leaves
of depth `N` are switched one at a time from right to left, and `U N v` and `V N v` are the root
outputs just before the first and just after the last leaf below `v` is switched. Section 7 uses
only the data and the properties listed here; they are the content of Theorem 6.1.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

/-- The nodes of a tree in which `u` has the children `i :: u`, `i < deg u`. -/
def IsNode (deg : List ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | i :: u => i < deg u ∧ IsNode deg u

/-- The weight `W v`: the product of the weights on the path from the root to `v`. -/
def pathWeight (wt : List ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | i :: u => wt (i :: u) * pathWeight wt u

/-- The conclusion of Theorem 6.1: a tree with weights, the root outputs of the switching process at
every depth, unit functionals `f v` and errors `e v`. (Weights may be zero here; a node of weight
zero never matters.) -/
structure SwitchTree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X) where
  /-- The number of children. -/
  deg : List ℕ → ℕ
  /-- The weight of a node among its siblings. -/
  wt : List ℕ → ℝ
  /-- The root output just before the leaves of depth `N` below `v` are switched. -/
  U : ℕ → List ℕ → X
  /-- The root output just after the leaves of depth `N` below `v` are switched. -/
  V : ℕ → List ℕ → X
  /-- The functional of a node. -/
  f : List ℕ → StrongDual ℝ X
  /-- The error of a node. -/
  e : List ℕ → ℝ
  deg_pos : ∀ u, IsNode deg u → 0 < deg u
  wt_nonneg : ∀ i u, IsNode deg (i :: u) → 0 ≤ wt (i :: u)
  wt_sum : ∀ u, IsNode deg u → ∑ i ∈ Finset.range (deg u), wt (i :: u) = 1
  U_mem : ∀ N v, 1 ≤ N → IsNode deg v → v.length ≤ N → U N v ∈ K
  V_mem : ∀ N v, 1 ≤ N → IsNode deg v → v.length ≤ N → V N v ∈ K
  /-- The rightmost child is switched first. -/
  U_last : ∀ N v, 1 ≤ N → IsNode deg v → v.length < N → U N ((deg v - 1) :: v) = U N v
  /-- The leftmost child is switched last. -/
  V_first : ∀ N v, 1 ≤ N → IsNode deg v → v.length < N → V N (0 :: v) = V N v
  /-- After the child `i + 1` comes the child `i`. -/
  V_succ : ∀ N v i, 1 ≤ N → IsNode deg v → v.length < N → i + 1 < deg v →
    V N ((i + 1) :: v) = U N (i :: v)
  norm_f : ∀ i u, IsNode deg (i :: u) → ‖f (i :: u)‖ = 1
  e_pos : ∀ v, 0 < e v
  e_summable : Summable e
  /-- Part (1): the errors have sum at most `2⁻¹⁰`. -/
  e_sum : ∑' v, e v ≤ 1 / 2 ^ 10
  /-- Part (2): every block moves the root output by almost its full weight. -/
  gap : ∀ N i u, 1 ≤ N → IsNode deg (i :: u) → (i :: u).length ≤ N →
    pathWeight wt (i :: u) - 5 * e (i :: u) ≤ f (i :: u) (U N (i :: u) - V N (i :: u))
  /-- Part (3): a single leaf moves it by at most about its weight. -/
  leaf : ∀ N s, 1 ≤ N → IsNode deg s → s.length = N →
    ‖U N s - V N s‖ ≤ pathWeight wt s * (1 + 1 / 2 ^ (N + 10))
  /-- Part (4): the functional of a node hardly distinguishes the root outputs of smaller depths. -/
  blind : ∀ i u, IsNode deg (i :: u) → ∀ N₁ s₁ N₂ s₂, 1 ≤ N₁ → 1 ≤ N₂ → N₁ ≤ u.length →
    N₂ ≤ u.length → IsNode deg s₁ → IsNode deg s₂ → s₁.length ≤ N₁ → s₂.length ≤ N₂ →
    ∀ r₁ r₂, (r₁ = U N₁ s₁ ∨ r₁ = V N₁ s₁) → (r₂ = U N₂ s₂ ∨ r₂ = V N₂ s₂) →
      |f (i :: u) (r₁ - r₂)| ≤ 2 * e (i :: u)

end BruckLeftReversible
