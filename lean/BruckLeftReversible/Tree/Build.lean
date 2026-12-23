-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Tree.Congr
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Choosing the nodes

Appendix D.2 of the paper: the two demands on the children of a node, the choice of the children by
adaptive finite selection (Proposition 4.3), and the recursion over all nodes in breadth-first
order.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Tree

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- What the construction takes from Sections 3 to 5: the minimal set `K` in its rescaled norm, the
fixed family `D` of Proposition 4.2 with adaptive finite selection, and the ultrafilter of
Proposition 5.1. -/
structure Setup (K : Set X) (T : S → X → X) (D : S → Set X)
    (𝒰 : Ultrafilter (List (S × ℕ+) → K)) : Prop where
  rev : IsLeftReversible S
  cv : Convex ℝ K
  wc : IsCompact (toWeakSpace ℝ X '' K)
  rep : IsNonexpRep K T
  one : ∀ x ∈ K, T 1 x = x
  bdd : ∃ B, ∀ x ∈ K, ‖x‖ ≤ B
  /-- Lemma 3.2(1) for finite sets. -/
  tail : ∀ E ⊆ K, E.Finite → ∀ δ : ℝ, 0 < δ → ∃ a : S, ∀ s, ∀ z ∈ K, ∀ y ∈ E,
    ‖T (a * s) z - y‖ ≤ 1 + δ
  D_ne : ∀ u, (D u).Nonempty
  D_sub : ∀ u, D u ⊆ K
  /-- Proposition 4.3. -/
  adapt : ∀ (p : S), ∀ x ∈ D p, ∀ (c : List (S × X) → S) (E : List (S × X) → Set X)
    (δ : List (S × X) → ℝ), (∀ L, E L ⊆ K) → (∀ L, (E L).Nonempty) → (∀ L, IsCompact (E L)) →
    (∀ L, 0 < δ L) → ∀ τ : ℝ, 0 < τ → ∃ L : List (S × X), L ≠ [] ∧
      (∀ P t z Q, L = P ++ (t, z) :: Q → t ∈ Set.range (c P * ·) ∧ z ∈ D (p * t) ∧
        ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ E P, 1 - δ P ≤ f (T (p * t) z - y)) ∧
      ∃ α : Fin L.length → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
        ‖(∑ i, α i • T (L.get i).1 (L.get i).2) - x‖ ≤ τ
  lift : ∀ w t m, ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, (b w : X) = T t (b (w ++ [(t, m)]))
  ball : ∀ w, ∀ y ∈ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, ‖(b w : X) - y‖ ≤ 1 + δ

variable {K : Set X} {T : S → X → X} {D : S → Set X} {𝒰 : Ultrafilter (List (S × ℕ+) → K)}
  {x₀ : X} {Q Q' : List ℕ → Kids S X} {e : List ℕ → ℝ}

/-- Two tails contain a common tail. -/
lemma Setup.common (h : Setup K T D 𝒰) (a₁ a₂ : S) :
    ∃ a : S, ∀ s, (∃ s₁, a * s = a₁ * s₁) ∧ ∃ s₂, a * s = a₂ * s₂ := by
  obtain ⟨x, y, hxy⟩ := h.rev a₁ a₂
  exact ⟨a₁ * x, fun s => ⟨⟨x * s, mul_assoc _ _ _⟩, ⟨y * s, by rw [hxy, mul_assoc]⟩⟩⟩

/-- Lemma 3.2(1) after a fixed prefix `q`. -/
lemma Setup.tail_prefix (h : Setup K T D 𝒰) (q : S) {E : Set X} (hE : E ⊆ K) (hf : E.Finite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : S, ∀ s, ∀ z ∈ K, ∀ y ∈ E, ‖T (q * (a * s)) z - y‖ ≤ 1 + δ := by
  obtain ⟨a₁, h1⟩ := h.tail E hE hf δ hδ
  obtain ⟨x, y, hxy⟩ := h.rev q a₁
  refine ⟨x, fun s z hz w hw => ?_⟩
  rw [← mul_assoc, hxy, mul_assoc]
  exact h1 _ z hz w hw

/-- Demand 1: for labels in a suitable tail the image of the output at every ancestor has distance
at most `1 + δ` from the outputs of the finished subtrees on its left. -/
lemma Setup.tail_lnear (h : Setup K T D 𝒰) (hQ : Valid x₀ Q K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (v : List ℕ) (n : ℕ) (q : S), IsNode (deg Q) v →
      ∃ a : S, ∀ s, ∀ z ∈ K, LNear T x₀ Q (1 + δ) v n (T (q * (a * s)) z)
  | [], _, _, _ => ⟨1, fun _ _ _ => trivial⟩
  | i :: u, n, q, hv => by
    obtain ⟨a₁, h1⟩ := h.tail_prefix q
      (E := (fun j => own T x₀ Q n (j :: u)) '' (Set.Iio i))
      (by
        rintro _ ⟨j, hj, rfl⟩
        exact own_mem h.rep h.cv hQ n _ ⟨(Set.mem_Iio.mp hj).trans hv.1, hv.2⟩)
      ((Set.finite_Iio i).image _) hδ
    obtain ⟨a₂, h2⟩ := h.tail_lnear hQ hδ u (n + 1) (lab x₀ Q u * q) hv.2
    obtain ⟨a, ha⟩ := h.common a₁ a₂
    refine ⟨a, fun s z hz => ⟨fun j hj => ?_, ?_⟩⟩
    · obtain ⟨s₁, hs⟩ := (ha s).1
      rw [hs, norm_sub_rev]
      exact h1 s₁ z hz _ ⟨j, hj, rfl⟩
    · obtain ⟨s₂, hs⟩ := (ha s).2
      rw [hs, ← h.rep.2 _ _ z hz, ← mul_assoc]
      exact h2 s₂ z hz

/-- Weak limits along the ultrafilter exist in `K`. -/
lemma exists_weak_lim (hw : IsCompact (toWeakSpace ℝ X '' K)) {Ω : Type*} (𝒱 : Ultrafilter Ω)
    (g : Ω → X) (hg : ∀ b, g b ∈ K) :
    ∃ z ∈ K, ∀ φ : StrongDual ℝ X, Tendsto (fun b => φ (g b)) 𝒱 (𝓝 (φ z)) := by
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hw.ultrafilter_le_nhds (𝒱.map fun b => toWeakSpace ℝ X (g b))
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.mpr (Filter.univ_mem' fun b => ⟨g b, hg b, rfl⟩))
  refine ⟨z, hz, fun φ => ?_⟩
  have h1 : Continuous fun y : WeakSpace ℝ X => φ ((toWeakSpace ℝ X).symm y) :=
    WeakBilin.eval_continuous _ φ
  exact (h1.tendsto _).comp (show Tendsto (fun b => toWeakSpace ℝ X (g b)) 𝒱 _ from hy)

/-- The point that a node receives when `i` children with outputs `y h` have weights `θ h` and
the rest is switched. -/
def partialMix (i : ℕ) (y : ℕ → X) (θ : ℕ → ℝ) (c : X) : X :=
  ∑ h ∈ range i, θ h • y h + (1 - ∑ h ∈ range i, θ h) • c

lemma partialMix_mem (hK : Convex ℝ K) {i : ℕ} {y : ℕ → X} {θ : ℕ → ℝ} {c : X}
    (hy : ∀ h < i, y h ∈ K) (hθ : ∀ h, 0 ≤ θ h) (hs : ∑ h ∈ range i, θ h ≤ 1) (hc : c ∈ K) :
    partialMix i y θ c ∈ K := by
  have h1 : partialMix i y θ c = ∑ h ∈ range (i + 1),
      (if h < i then θ h else 1 - ∑ h ∈ range i, θ h) • (if h < i then y h else c) := by
    rw [sum_range_succ, partialMix]
    congr 1
    · exact sum_congr rfl fun h hh => by simp [mem_range.mp hh]
    · simp
  rw [h1]
  refine hK.sum_mem (fun h _ => ?_) ?_ fun h _ => ?_
  · split_ifs
    exacts [hθ h, by linarith]
  · rw [sum_range_succ, sum_congr rfl fun h hh => ite_eq_left (mem_range.mp hh)]
    simp
  · split_ifs with h2
    exacts [hy h h2, hc]

lemma partialMix_sub_le {i : ℕ} {y : ℕ → X} {θ θ' : ℕ → ℝ} {c : X} {B : ℝ}
    (hy : ∀ h < i, ‖y h‖ ≤ B) (hc : ‖c‖ ≤ B) :
    ‖partialMix i y θ c - partialMix i y θ' c‖ ≤ 2 * B * ∑ h ∈ range i, |θ h - θ' h| := by
  have h1 : partialMix i y θ c - partialMix i y θ' c =
      ∑ h ∈ range i, (θ h - θ' h) • (y h - c) := by
    simp only [partialMix, sub_smul, smul_sub, sum_sub_distrib, sum_smul, one_smul]
    abel
  rw [h1, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [norm_sub_le (y h) c, hy h (mem_range.mp hh)]

/-- Demand 2: the weak limits of the root outputs that can still occur form a compact set. -/
lemma Setup.compact_far (h : Setup K T D 𝒰) (hQ : Valid x₀ Q K) {u : List ℕ}
    (hu : IsNode (deg Q) u) (i : ℕ) (y : ℕ → X) (hy : ∀ h < i, y h ∈ K) :
    ∃ E ⊆ K, E.Nonempty ∧ IsCompact E ∧ ∀ (f : StrongDual ℝ X) (a : X) (δ : ℝ), 0 < δ →
      (∀ z ∈ E, 1 - δ ≤ f (a - z)) → ∀ θ : ℕ → ℝ, (∀ h, 0 ≤ θ h) → ∑ h ∈ range i, θ h ≤ 1 →
        ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, 1 - 2 * δ ≤ f (a - up T x₀ Q (fun w => (b w : X)) u 1
          (T (lab x₀ Q u) (partialMix i y θ (b (adr x₀ Q u))))) := by
  obtain ⟨B, hB⟩ := h.bdd
  let ext : (Fin i → ℝ) → ℕ → ℝ := fun θ h => if hh : h < i then θ ⟨h, hh⟩ else 0
  let Δ : Set (Fin i → ℝ) := {θ | (∀ h, 0 ≤ θ h) ∧ ∑ h, θ h ≤ 1}
  let G : (Fin i → ℝ) → (List (S × ℕ+) → K) → X := fun θ b =>
    up T x₀ Q (fun w => (b w : X)) u 1 (T (lab x₀ Q u) (partialMix i y (ext θ) (b (adr x₀ Q u))))
  have ext_sum : ∀ (θ : Fin i → ℝ) (F : ℝ → ℕ → ℝ), ∑ h ∈ range i, F (ext θ h) h =
      ∑ h : Fin i, F (θ h) h := fun θ F => by
    rw [← Fin.sum_univ_eq_sum_range (fun h => F (ext θ h) h)]
    exact sum_congr rfl fun h _ => by simp [ext]
  have hmix : ∀ θ ∈ Δ, ∀ b : List (S × ℕ+) → K,
      partialMix i y (ext θ) (b (adr x₀ Q u)) ∈ K := fun θ hθ b => by
    refine partialMix_mem h.cv hy (fun k => ?_) ?_ (b _).2
    · by_cases hk : k < i
      · simpa [ext, hk] using hθ.1 ⟨k, hk⟩
      · simp [ext, hk]
    · rw [ext_sum θ fun r _ => r]; exact hθ.2
  have hG : ∀ θ ∈ Δ, ∀ b, G θ b ∈ K := fun θ hθ b =>
    up_mem h.rep h.cv hQ (fun w => (b w).2) u 1 _ hu ((h.rep.1 _).1 (hmix θ hθ b))
  have hlim : ∀ θ : Fin i → ℝ, ∃ z, θ ∈ Δ → z ∈ K ∧
      ∀ φ : StrongDual ℝ X, Tendsto (fun b => φ (G θ b)) 𝒰 (𝓝 (φ z)) := fun θ => by
    by_cases hθ : θ ∈ Δ
    · obtain ⟨z, hz, h1⟩ := exists_weak_lim h.wc 𝒰 (G θ) (hG θ hθ)
      exact ⟨z, fun _ => ⟨hz, h1⟩⟩
    · exact ⟨0, fun h' => absurd h' hθ⟩
  choose W hW using hlim
  have hlip : ∀ θ ∈ Δ, ∀ θ' ∈ Δ, ‖W θ - W θ'‖ ≤ 2 * B * ∑ h, |θ h - θ' h| := by
    intro θ hθ θ' hθ'
    obtain ⟨φ, hφ, hφ'⟩ := exists_dual_vector'' ℝ (W θ - W θ')
    have h1 : Tendsto (fun b => φ (G θ b) - φ (G θ' b)) 𝒰 (𝓝 (φ (W θ) - φ (W θ'))) :=
      ((hW θ hθ).2 φ).sub ((hW θ' hθ').2 φ)
    have h2 : φ (W θ) - φ (W θ') = ‖W θ - W θ'‖ := by rw [← map_sub]; exact hφ'
    rw [← h2]
    refine le_of_tendsto h1 (Filter.univ_mem' fun b => ?_)
    have h3 := up_sub_le h.rep h.cv hQ (fun w => (b w).2) u 1 _ _ hu
      ((h.rep.1 (lab x₀ Q u)).1 (hmix θ hθ b)) ((h.rep.1 (lab x₀ Q u)).1 (hmix θ' hθ' b))
    have h4 := (h.rep.1 (lab x₀ Q u)).2 _ (hmix θ hθ b) _ (hmix θ' hθ' b)
    rw [dist_eq_norm, dist_eq_norm] at h4
    have h5 := partialMix_sub_le (θ := ext θ) (θ' := ext θ') (fun k hk => hB _ (hy k hk))
      (hB _ (b (adr x₀ Q u)).2)
    have h6 : ∑ k ∈ range i, |ext θ k - ext θ' k| = ∑ k, |θ k - θ' k| := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => |ext θ k - ext θ' k|)]
      exact sum_congr rfl fun k _ => by simp [ext]
    rw [h6] at h5
    show φ (G θ b) - φ (G θ' b) ≤ _
    rw [← map_sub]
    calc φ (G θ b - G θ' b) ≤ ‖φ‖ * ‖G θ b - G θ' b‖ := (le_abs_self _).trans (φ.le_opNorm _)
      _ ≤ 1 * ‖G θ b - G θ' b‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ ≤ 1 * (1 * (2 * B * ∑ k, |θ k - θ' k|)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) zero_le_one
          exact mul_le_mul (pathWeight_le_one hQ u hu) (h4.trans h5) (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have hcont : ContinuousOn W Δ := by
    intro θ hθ
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun θ' : Fin i → ℝ => 2 * B * ∑ h, |θ' h - θ h|) (𝓝[Δ] θ) (𝓝 0) := by
      have h2 : Continuous fun θ' : Fin i → ℝ => 2 * B * ∑ h, |θ' h - θ h| := by fun_prop
      simpa using (h2.tendsto θ).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with θ' hθ' using hlip θ' hθ' θ hθ
  have hΔc : IsCompact Δ := by
    refine (isCompact_Icc (a := (0 : Fin i → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have h1 : Δ = (⋂ h, {θ | 0 ≤ θ h}) ∩ {θ | ∑ h, θ h ≤ 1} := by
        ext θ; simp [Δ]
      rw [h1]
      exact (isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)).inter
        (isClosed_le (by fun_prop) continuous_const)
    · intro θ hθ
      exact ⟨fun h => hθ.1 h, fun h =>
        (single_le_sum (f := θ) (fun j _ => hθ.1 j) (mem_univ h)).trans hθ.2⟩
  refine ⟨W '' Δ, ?_, ⟨W 0, 0, ⟨fun _ => le_rfl, by simp⟩, rfl⟩, hΔc.image_of_continuousOn hcont,
    fun f a δ hδ hf θ hθ hs => ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (hW θ hθ).1
  · let θ' : Fin i → ℝ := fun h => θ h
    have hθ' : θ' ∈ Δ := ⟨fun h => hθ h, by
      show ∑ h : Fin i, θ h ≤ 1
      rwa [Fin.sum_univ_eq_sum_range θ]⟩
    have h1 : ∀ b : List (S × ℕ+) → K, partialMix i y (ext θ') (b (adr x₀ Q u)) =
        partialMix i y θ (b (adr x₀ Q u)) := fun b => by
      have h2 : ∀ k ∈ range i, ext θ' k = θ k := fun k hk => by simp [ext, θ', mem_range.mp hk]
      simp only [partialMix]
      rw [sum_congr rfl h2, sum_congr rfl fun k hk => by rw [h2 k hk]]
    have h3 : Tendsto (fun b => f a - f (G θ' b)) 𝒰 (𝓝 (f a - f (W θ'))) :=
      tendsto_const_nhds.sub ((hW θ' hθ').2 f)
    have h4 := hf _ ⟨θ', hθ', rfl⟩
    rw [map_sub] at h4
    filter_upwards [h3.eventually (lt_mem_nhds (show 1 - 2 * δ < _ by linarith))] with b hb
    rw [map_sub, ← h1 b]
    exact hb.le

section Cond

variable (K T D 𝒰 x₀ e Q)

/-- The label of the `i`-th pair of a list. -/
def tt (L : List (S × X)) (i : ℕ) : S := (L.getD i (1, x₀)).1

/-- The anchor of the `i`-th pair of a list. -/
def zz (L : List (S × X)) (i : ℕ) : X := (L.getD i (1, x₀)).2

/-- What the children `k` of the node `u` have to satisfy in the tree `Q`. -/
structure Cond (u : List ℕ) (k : Kids S X) : Prop where
  len_pos : 0 < k.L.length
  nonneg : ∀ i < k.L.length, 0 ≤ k.a i
  sum : ∑ i ∈ range k.L.length, k.a i = 1
  mem : ∀ i < k.L.length, zz x₀ k.L i ∈ D (pr x₀ Q u * tt x₀ k.L i)
  app : ‖∑ i ∈ range k.L.length, k.a i • T (tt x₀ k.L i) (zz x₀ k.L i) - anc x₀ Q u‖ ≤
    (1 / 2) ^ (u.length + 1) * eps e Q u.length
  near : ∀ i < k.L.length, ∀ h < i,
    ‖T (tt x₀ k.L h) (zz x₀ k.L h) - T (tt x₀ k.L i) (zz x₀ k.L i)‖ ≤ 1 + e (i :: u)
  lnear : ∀ i < k.L.length, LNear T x₀ Q (1 + e (i :: u)) u 1
    (T (lab x₀ Q u) (T (tt x₀ k.L i) (zz x₀ k.L i)))
  outs : ∀ i < k.L.length, ∀ r ∈ outsLe K T x₀ e Q u.length,
    ‖T (pr x₀ Q u * tt x₀ k.L i) (zz x₀ k.L i) - r‖ ≤ 1 + e (i :: u) ∧
      1 - e (i :: u) ≤ k.g i (T (pr x₀ Q u * tt x₀ k.L i) (zz x₀ k.L i) - r)
  norm : ∀ i < k.L.length, ‖k.g i‖ = 1
  far : ∀ i < k.L.length, ∀ θ : ℕ → ℝ, (∀ h, 0 ≤ θ h) → ∑ h ∈ range i, θ h ≤ 1 →
    ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, 1 - 2 * e (i :: u) ≤ k.g i (T (pr x₀ Q u * tt x₀ k.L i) (zz x₀ k.L i) -
      up T x₀ Q (fun w => (b w : X)) u 1 (T (lab x₀ Q u)
        (partialMix i (fun h => T (tt x₀ k.L h) (zz x₀ k.L h)) θ (b (adr x₀ Q u)))))

end Cond

lemma cond_congr {u : List ℕ} (h : ∀ w, Bfs w u → Q w = Q' w) (k : Kids S X)
    (hc : Cond K T D 𝒰 x₀ Q e u k) : Cond K T D 𝒰 x₀ Q' e u k := by
  have h1 := short_of_bfs h
  have h2 := leftA_of_bfs h
  exact
    { len_pos := hc.len_pos
      nonneg := hc.nonneg
      sum := hc.sum
      mem := by rw [← pr_congr h1]; exact hc.mem
      app := by rw [← anc_congr h1, ← eps_congr h1]; exact hc.app
      near := hc.near
      lnear := fun i hi => by
        rw [← lnear_congr _ u 1 _ h1 h2, ← lab_congr h1]; exact hc.lnear i hi
      outs := by rw [← pr_congr h1, ← outsLe_congr h1]; exact hc.outs
      norm := hc.norm
      far := fun i hi θ h3 h4 => by
        filter_upwards [hc.far i hi θ h3 h4] with b hb
        rw [← pr_congr h1, ← up_congr _ u 1 _ h1 h2, ← lab_congr h1, ← adr_congr h1]
        exact hb }

/-- The data for the adaptive selection after the history `L`. -/
lemma Setup.step_data (h : Setup K T D 𝒰) (hx : x₀ ∈ K) (hQ : Valid x₀ Q K) {u : List ℕ}
    (hu : IsNode (deg Q) u) (he : ∀ v, 0 < e v) (L : List (S × X)) :
    ∃ (c : S) (E : Set X), E ⊆ K ∧ E.Nonempty ∧ IsCompact E ∧
      ((∀ i < L.length, zz x₀ L i ∈ K) →
        (∀ s, ∀ z ∈ K, (∀ j < L.length, ‖T (tt x₀ L j) (zz x₀ L j) - T (c * s) z‖ ≤
              1 + e (L.length :: u)) ∧
            LNear T x₀ Q (1 + e (L.length :: u)) u 1 (T (lab x₀ Q u) (T (c * s) z)) ∧
            ∀ r ∈ outsLe K T x₀ e Q u.length,
              ‖T (pr x₀ Q u * (c * s)) z - r‖ ≤ 1 + e (L.length :: u)) ∧
        outsLe K T x₀ e Q u.length ⊆ E ∧
        ∀ (f : StrongDual ℝ X) (a : X), (∀ z ∈ E, 1 - e (L.length :: u) ≤ f (a - z)) →
          ∀ θ : ℕ → ℝ, (∀ h, 0 ≤ θ h) → ∑ h ∈ range L.length, θ h ≤ 1 →
            ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, 1 - 2 * e (L.length :: u) ≤ f (a - up T x₀ Q (fun w => (b w : X)) u 1
              (T (lab x₀ Q u) (partialMix L.length (fun h => T (tt x₀ L h) (zz x₀ L h)) θ
                (b (adr x₀ Q u)))))) := by
  by_cases hL : ∀ i < L.length, zz x₀ L i ∈ K
  · have hy : ∀ j < L.length, T (tt x₀ L j) (zz x₀ L j) ∈ K := fun j hj => (h.rep.1 _).1 (hL j hj)
    have hR := outsLe_subset (e := e) h.rep h.cv hQ hx u.length
    have hRf := outsLe_finite (K := K) (T := T) (x₀ := x₀) (e := e) (Q := Q) u.length
    obtain ⟨a₁, h1⟩ := h.tail_prefix 1
      (E := (fun j => T (tt x₀ L j) (zz x₀ L j)) '' Set.Iio L.length)
      (by rintro _ ⟨j, hj, rfl⟩; exact hy j hj) ((Set.finite_Iio _).image _) (he (L.length :: u))
    obtain ⟨a₂, h2⟩ := h.tail_lnear hQ (he (L.length :: u)) u 1 (lab x₀ Q u) hu
    obtain ⟨a₃, h3⟩ := h.tail_prefix (pr x₀ Q u) hR hRf (he (L.length :: u))
    obtain ⟨a₄, h4⟩ := h.common a₁ a₂
    obtain ⟨c, hc⟩ := h.common a₄ a₃
    obtain ⟨E, hE1, hE2, hE3, hE4⟩ := h.compact_far hQ hu L.length _ hy
    refine ⟨c, E ∪ outsLe K T x₀ e Q u.length, Set.union_subset hE1 hR, hE2.mono Set.subset_union_left,
      hE3.union hRf.isCompact, fun _ => ⟨fun s z hz => ?_, Set.subset_union_right, fun f a hf => ?_⟩⟩
    · obtain ⟨⟨s₄, hs₄⟩, s₃, hs₃⟩ := hc s
      obtain ⟨⟨s₁, hs₁⟩, s₂, hs₂⟩ := h4 s₄
      refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
      · rw [hs₄, hs₁, norm_sub_rev]
        simpa using h1 s₁ z hz _ ⟨j, hj, rfl⟩
      · rw [hs₄, hs₂, ← h.rep.2 _ _ z hz]
        exact h2 s₂ z hz
      · rw [hs₃]
        exact h3 s₃ z hz r hr
    · exact hE4 f a _ (he _) fun z hz => hf z (Or.inl hz)
  · exact ⟨1, {x₀}, by simpa using hx, Set.singleton_nonempty _, isCompact_singleton,
      fun h' => absurd h' hL⟩

lemma tt_take {L : List (S × X)} {i h : ℕ} (hh : h < i) : tt x₀ (L.take i) h = tt x₀ L h := by
  simp [tt, List.getD_eq_getElem?_getD, List.getElem?_take, hh]

lemma zz_take {L : List (S × X)} {i h : ℕ} (hh : h < i) : zz x₀ (L.take i) h = zz x₀ L h := by
  simp [zz, List.getD_eq_getElem?_getD, List.getElem?_take, hh]

/-- The children of `u` exist: Proposition 4.3 with the two demands as its adaptive rule. -/
lemma Setup.exists_kids (h : Setup K T D 𝒰) (hx : x₀ ∈ K) (hQ : Valid x₀ Q K) {u : List ℕ}
    (hu : IsNode (deg Q) u) (hanc : anc x₀ Q u ∈ D (pr x₀ Q u)) (he : ∀ v, 0 < e v) :
    ∃ k, Cond K T D 𝒰 x₀ Q e u k := by
  choose c E hE1 hE2 hE3 hE4 using h.step_data (e := e) hx hQ hu he
  obtain ⟨L, hL0, hL, α, hα0, hα1, hα⟩ := h.adapt (pr x₀ Q u) (anc x₀ Q u) hanc c E
    (fun L => e (L.length :: u)) hE1 hE2 hE3 (fun L => he _)
    ((1 / 2) ^ (u.length + 1) * eps e Q u.length) (mul_pos (by positivity) (eps_pos he _))
  have hsplit : ∀ i (hi : i < L.length), L = L.take i ++ (tt x₀ L i, zz x₀ L i) :: L.drop (i + 1) := by
    intro i hi
    have h1 : (tt x₀ L i, zz x₀ L i) = L[i] := by
      rw [tt, zz, List.getD_eq_getElem _ _ hi]
    rw [h1, List.getElem_cons_drop, List.take_append_drop]
  have hlen : ∀ i, i < L.length → (L.take i).length = i := fun i hi => by
    rw [List.length_take]; exact min_eq_left hi.le
  have hstep := fun i (hi : i < L.length) => hL _ _ _ _ (hsplit i hi)
  have hzK : ∀ i < L.length, zz x₀ L i ∈ K := fun i hi => h.D_sub _ (hstep i hi).2.1
  have hP : ∀ i < L.length, ∀ j < (L.take i).length, zz x₀ (L.take i) j ∈ K := by
    intro i hi j hj
    rw [hlen i hi] at hj
    rw [zz_take hj]
    exact hzK j (hj.trans hi)
  have hg : ∀ i, ∃ f : StrongDual ℝ X, i < L.length → ‖f‖ = 1 ∧ ∀ y ∈ E (L.take i),
      1 - e ((L.take i).length :: u) ≤ f (T (pr x₀ Q u * tt x₀ L i) (zz x₀ L i) - y) := by
    intro i
    by_cases hi : i < L.length
    · obtain ⟨f, hf⟩ := (hstep i hi).2.2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose g hg using hg
  have hsum : ∀ F : ℝ → ℕ → X, ∑ i ∈ range L.length,
      F (if hi : i < L.length then α ⟨i, hi⟩ else 0) i = ∑ i : Fin L.length, F (α i) i := by
    intro F
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (if hi : i < L.length then α ⟨i, hi⟩ else 0) i)]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨⟨L, fun i => if hi : i < L.length then α ⟨i, hi⟩ else 0, g⟩, ?_⟩
  refine
    { len_pos := List.length_pos_iff.mpr hL0
      nonneg := fun i hi => by simpa [show i < L.length from hi] using hα0 _
      sum := ?_
      mem := fun i hi => (hstep i hi).2.1
      app := ?_
      near := fun i hi j hj => ?_
      lnear := fun i hi => ?_
      outs := fun i hi r hr => ?_
      norm := fun i hi => (hg i hi).1
      far := fun i hi θ h1 h2 => ?_ }
  · show ∑ i ∈ range L.length, (if hi : i < L.length then α ⟨i, hi⟩ else 0) = 1
    rw [← hα1, ← Fin.sum_univ_eq_sum_range (fun i => if hi : i < L.length then α ⟨i, hi⟩ else 0)]
    exact sum_congr rfl fun i _ => by simp
  · show ‖∑ i ∈ range L.length, (if hi : i < L.length then α ⟨i, hi⟩ else 0) •
      T (tt x₀ L i) (zz x₀ L i) - anc x₀ Q u‖ ≤ _
    rw [hsum fun r i => r • T (tt x₀ L i) (zz x₀ L i)]
    convert hα using 6 with i
    · simp [tt, List.getD_eq_getElem _ _ i.2]
    · simp [zz, List.getD_eq_getElem _ _ i.2]
  · obtain ⟨⟨s, hs⟩, -⟩ := hstep i hi
    have h1 := ((hE4 (L.take i) (hP i hi)).1 s _ (hzK i hi)).1 j (by rwa [hlen i hi])
    rw [tt_take hj, zz_take hj, hlen i hi] at h1
    rw [← hs]
    exact h1
  · obtain ⟨⟨s, hs⟩, -⟩ := hstep i hi
    have h1 := ((hE4 (L.take i) (hP i hi)).1 s _ (hzK i hi)).2.1
    rw [hlen i hi] at h1
    show LNear T x₀ Q _ u 1 (T (lab x₀ Q u) (T (tt x₀ L i) (zz x₀ L i)))
    rw [← hs]
    exact h1
  · obtain ⟨⟨s, hs⟩, -⟩ := hstep i hi
    have h1 := ((hE4 (L.take i) (hP i hi)).1 s _ (hzK i hi)).2.2 r hr
    have h2 := (hg i hi).2 r ((hE4 (L.take i) (hP i hi)).2.1 hr)
    rw [hlen i hi] at h1 h2
    refine ⟨?_, h2⟩
    show ‖T (pr x₀ Q u * tt x₀ L i) (zz x₀ L i) - r‖ ≤ _
    rw [← hs]
    exact h1
  · have h3 := (hE4 (L.take i) (hP i hi)).2.2 (g i) _ (hg i hi).2 θ h1 (by rwa [hlen i hi])
    rw [hlen i hi] at h3
    filter_upwards [h3] with b hb
    have h4 : partialMix i (fun h => T (tt x₀ (L.take i) h) (zz x₀ (L.take i) h)) θ
        (b (adr x₀ Q u) : X) = partialMix i (fun h => T (tt x₀ L h) (zz x₀ L h)) θ
          (b (adr x₀ Q u)) := by
      simp only [partialMix]
      congr 1
      exact sum_congr rfl fun j hj => by rw [tt_take (mem_range.mp hj), zz_take (mem_range.mp hj)]
    rw [h4] at hb
    exact hb

section Recursion

variable (K T D 𝒰 x₀ e)

/-- Children for the nodes that are not built yet: one child with anchor `x₀` and weight one. -/
def dummy : Kids S X := ⟨[(1, x₀)], fun _ => 1, fun _ => 0⟩

open Classical in

/-- The part of the tree `Q` before the node `u`. -/
def trunc (u : List ℕ) (Q : List ℕ → Kids S X) : List ℕ → Kids S X :=
  fun w => if Bfs w u then Q w else dummy x₀

open Classical in

/-- The tree, by recursion in breadth-first order. -/
def tree : List ℕ → Kids S X :=
  bfs_wf.fix fun u prev =>
    let Q' : List ℕ → Kids S X := fun w => if h : Bfs w u then prev w h else dummy x₀
    if h : ∃ k, Cond K T D 𝒰 x₀ Q' e u k then h.choose else dummy x₀

end Recursion

lemma tree_eq (u : List ℕ)
    (h : ∃ k, Cond K T D 𝒰 x₀ (trunc x₀ u (tree K T D 𝒰 x₀ e)) e u k) :
    Cond K T D 𝒰 x₀ (trunc x₀ u (tree K T D 𝒰 x₀ e)) e u (tree K T D 𝒰 x₀ e u) := by
  have h1 : tree K T D 𝒰 x₀ e u = h.choose := by
    delta tree
    rw [WellFounded.fix_eq]
    exact dite_eq_left h
  rw [h1]
  exact h.choose_spec

/-- Every node of the tree has children that satisfy the demands. -/
theorem Setup.tree_cond (h : Setup K T D 𝒰) (hx : x₀ ∈ D 1) (he : ∀ v, 0 < e v) (u : List ℕ) :
    IsNode (deg (tree K T D 𝒰 x₀ e)) u →
      anc x₀ (tree K T D 𝒰 x₀ e) u ∈ D (pr x₀ (tree K T D 𝒰 x₀ e) u) ∧
        Cond K T D 𝒰 x₀ (tree K T D 𝒰 x₀ e) e u (tree K T D 𝒰 x₀ e u) := by
  set Q := tree K T D 𝒰 x₀ e with hQdef
  have hxK := h.D_sub 1 hx
  induction u using bfs_wf.induction with
  | _ u ih =>
  intro hu
  have hagree : ∀ w, Bfs w u → trunc x₀ u Q w = Q w := fun w hw => ite_eq_left hw
  have hs := short_of_bfs hagree
  have hanc : anc x₀ Q u ∈ D (pr x₀ Q u) := by
    obtain - | ⟨i, w⟩ := u
    · exact hx
    · exact (ih w (bfs_of_length (by simp)) hu.2).2.mem i hu.1
  have hnode : ∀ w, Bfs w u → IsNode (deg (trunc x₀ u Q)) w → IsNode (deg Q) w := by
    intro w hw h1
    refine (isNode_congr fun w' hw' => hagree w' ?_).mp h1
    exact bfs_of_length (hw'.trans_le (by
      by_contra hlt
      exact bfs_wf.asymmetric _ _ hw (bfs_of_length (not_le.mp hlt))))
  have hvalid : Valid x₀ (trunc x₀ u Q) K := by
    have hd : ∀ w, ¬ Bfs w u → trunc x₀ u Q w = dummy x₀ := fun w hw => ite_eq_right hw
    refine ⟨fun v hv => ?_, fun w hw => ?_, fun w hw i hi => ?_, fun w hw => ?_⟩
    · obtain - | ⟨i, w⟩ := v
      · exact hxK
      · by_cases hb : Bfs w u
        · have h1 := (ih w hb (hnode w hb hv.2)).2.mem i (by
            have := hv.1; rwa [deg, hagree w hb] at this)
          rw [anc, hagree w hb]
          exact h.D_sub _ h1
        · have h1 := hv.1
          rw [deg, hd w hb] at h1
          have h2 : i = 0 := by simpa [dummy] using h1
          rw [anc, hd w hb, h2]
          exact hxK
    · by_cases hb : Bfs w u
      · rw [deg, hagree w hb]; exact (ih w hb (hnode w hb hw)).2.len_pos
      · rw [deg, hd w hb]; simp [dummy]
    · by_cases hb : Bfs w u
      · rw [deg, hagree w hb] at hi
        rw [wt, hagree w hb]; exact (ih w hb (hnode w hb hw)).2.nonneg i hi
      · rw [wt, hd w hb]; simp [dummy]
    · by_cases hb : Bfs w u
      · simp only [wt, deg, hagree w hb]; exact (ih w hb (hnode w hb hw)).2.sum
      · simp only [wt, deg, hd w hb]; simp [dummy]
  refine ⟨hanc, cond_congr hagree _ (tree_eq u ?_)⟩
  exact h.exists_kids hxK hvalid ((isNode_congr hs).mpr hu)
    (by rw [anc_congr hs, pr_congr hs]; exact hanc) he

end Tree

end BruckLeftReversible
