-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Tree.Build
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# The switching tree exists

Appendix D.3 of the paper: the choice of the switched values (Lemma D.1), the block estimate
(Proposition D.3), and Theorem 6.1.
-/

public section

noncomputable section

namespace BruckLeftReversible

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Tree

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {T : S → X → X} {D : S → Set X} {𝒰 : Ultrafilter (List (S × ℕ+) → K)}
  {x₀ : X} {Q : List ℕ → Kids S X} {e : List ℕ → ℝ}

lemma valid_of_cond (h : Setup K T D 𝒰) (hx : x₀ ∈ K)
    (hc : ∀ u, IsNode (deg Q) u → Cond K T D 𝒰 x₀ Q e u (Q u)) : Valid x₀ Q K where
  anc_mem := by
    rintro (- | ⟨i, u⟩) hv
    · exact hx
    · exact h.D_sub _ ((hc u hv.2).mem i hv.1)
  deg_pos u hu := (hc u hu).len_pos
  wt_nonneg u hu i hi := (hc u hu).nonneg i hi
  wt_sum u hu := (hc u hu).sum

lemma rnear_eventually (h : Setup K T D 𝒰) {δ : ℝ} (hδ : 0 < δ) : ∀ (v : List ℕ), ∀ A ∈ K,
    ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰, RNear T x₀ Q (fun w => (b w : X)) (1 + δ) v A
  | [], _, _ => Eventually.of_forall fun _ => trivial
  | _ :: u, A, hA => by
    filter_upwards [h.ball (adr x₀ Q u) A hA δ hδ,
      rnear_eventually h hδ u _ ((h.rep.1 (lab x₀ Q u)).1 hA)] with b h1 h2
    exact ⟨h1, h2⟩

lemma mix_eq_partialMix {w θ : ℕ → ℝ} {d i : ℕ} (hi : i < d) (hs : ∑ h ∈ range d, w h = 1)
    (hθ : ∀ h < i, θ h = w h) (p : ℕ → X) (c : X) : mix w d i p c c = partialMix i p θ c := by
  have h1 : 1 - ∑ h ∈ range i, θ h = w i + ∑ h ∈ Ico (i + 1) d, w h := by
    rw [sum_congr rfl fun h hh => hθ h (mem_range.mp hh), ← hs, ← sum_range_add_sum_Ico _ hi.le,
      sum_eq_sum_Ico_succ_bot hi]
    ring
  rw [mix, partialMix, h1, add_smul, add_assoc]
  congr 1
  exact sum_congr rfl fun h hh => by rw [hθ h (mem_range.mp hh)]

/-- Lemma D.1: the switched values of depth `N` exist. -/
lemma exists_term (h : Setup K T D 𝒰) (hx : x₀ ∈ K) (he : ∀ v, 0 < e v)
    (hc : ∀ u, IsNode (deg Q) u → Cond K T D 𝒰 x₀ Q e u (Q u)) (N : ℕ) :
    ∃ b, Term K T x₀ e Q N b := by
  have hQ := valid_of_cond h hx hc
  have h1 : ∀ v ∈ (range (N + 1)).biUnion (nodesF Q), ∀ᶠ (b : List (S × ℕ+) → K) in 𝒰,
      ∀ i u, v = i :: u →
        T (lab x₀ Q (i :: u)) (b (adr x₀ Q (i :: u))) = b (adr x₀ Q u) ∧
        1 - 2 * e (i :: u) ≤ fn Q (i :: u) (T (pr x₀ Q (i :: u)) (anc x₀ Q (i :: u)) -
          up T x₀ Q (fun w => (b w : X)) (i :: u) 0 (b (adr x₀ Q u))) ∧
        RNear T x₀ Q (fun w => (b w : X)) (1 + e (i :: u)) (i :: u)
          (T (lab x₀ Q (i :: u)) (anc x₀ Q (i :: u))) ∧
        ‖own T x₀ Q 0 (i :: u) - b (adr x₀ Q u)‖ ≤ 1 + 1 / 2 ^ (N + 10) := by
    intro v hv
    obtain ⟨n, -, hn⟩ := mem_biUnion.mp hv
    obtain ⟨hv, -⟩ := mem_nodesF.mp hn
    obtain - | ⟨i, u⟩ := v
    · exact Eventually.of_forall fun b i u h' => by simp at h'
    have hy : own T x₀ Q 0 (i :: u) ∈ K := own_mem h.rep h.cv hQ 0 _ hv
    let θ : ℕ → ℝ := fun j => if j < deg Q u then wt Q (j :: u) else 0
    have hθ : ∀ j < i, θ j = wt Q (j :: u) := fun j hj => ite_eq_left (hj.trans hv.1)
    have hθ0 : ∀ j, 0 ≤ θ j := fun j => by
      by_cases hj : j < deg Q u
      · simpa [θ, hj] using hQ.wt_nonneg u hv.2 j hj
      · simp [θ, hj]
    have hθ1 : ∑ j ∈ range i, θ j ≤ 1 := by
      rw [sum_congr rfl fun j hj => hθ j (mem_range.mp hj), ← hQ.wt_sum u hv.2]
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hv.1.le)
        fun j hj _ => hQ.wt_nonneg u hv.2 j (mem_range.mp hj)
    filter_upwards [h.lift (adr x₀ Q u) (lab x₀ Q (i :: u)) i.succPNat,
      (hc u hv.2).far i hv.1 θ hθ0 hθ1, rnear_eventually h (he (i :: u)) (i :: u) _ hy,
      h.ball (adr x₀ Q u) _ hy (1 / 2 ^ (N + 10)) (by positivity)] with b hb1 hb2 hb3 hb4
    rintro j w hjw
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hjw
    refine ⟨hb1.symm, ?_, hb3, by rwa [norm_sub_rev]⟩
    rw [up, mix_eq_partialMix hv.1 (hQ.wt_sum u hv.2) hθ]
    exact hb2
  obtain ⟨b, hb⟩ := ((Filter.eventually_all_finset _).mpr h1).exists
  refine ⟨fun w => b w, fun w => (b w).2, fun i u hv hN => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := hb (i :: u) (mem_biUnion.mpr ⟨(i :: u).length,
    mem_range.mpr (Nat.lt_succ_of_le hN), mem_nodesF.mpr ⟨hv, rfl⟩⟩) i u rfl
  exact ⟨h2, h3, h4, fun _ => h5⟩

section Finish

variable (h : Setup K T D 𝒰) (hx : x₀ ∈ K) (he : ∀ v, 0 < e v) (he1 : ∀ v, e v ≤ 1)
  (hc : ∀ u, IsNode (deg Q) u → Cond K T D 𝒰 x₀ Q e u (Q u))

include h hx he hc

lemma bOf_term (N : ℕ) : Term K T x₀ e Q N (bOf K T x₀ e Q N) := by
  have h1 := exists_term h hx he hc N
  rw [bOf, dite_eq_left h1]
  exact h1.choose_spec

lemma lab_bpar {N : ℕ} {v : List ℕ} (hv : IsNode (deg Q) v) (hN : v.length ≤ N) :
    T (lab x₀ Q v) (bOf K T x₀ e Q N (adr x₀ Q v)) = bpar x₀ Q (bOf K T x₀ e Q N) v := by
  have h1 := bOf_term h hx he hc N
  obtain - | ⟨i, u⟩ := v
  · exact h.one _ (h1.1 _)
  · exact (h1.2 i u hv hN).1

/-- Every root output belongs to the root outputs of its depth. -/
lemma mem_outs {N : ℕ} : ∀ (n : ℕ) (v : List ℕ), IsNode (deg Q) v → v.length + n = N →
    up T x₀ Q (bOf K T x₀ e Q N) v n (own T x₀ Q n v) ∈ outs K T x₀ e Q N ∧
      up T x₀ Q (bOf K T x₀ e Q N) v n (bpar x₀ Q (bOf K T x₀ e Q N) v) ∈ outs K T x₀ e Q N
  | 0, v, hv, hN => ⟨⟨v, hv, by simpa using hN, Or.inl rfl⟩, ⟨v, hv, by simpa using hN, Or.inr rfl⟩⟩
  | n + 1, v, hv, hN => by
    have hd := (hc v hv).len_pos
    constructor
    · rw [← up_last n v hd]
      exact (mem_outs n ((deg Q v - 1) :: v) ⟨Nat.sub_lt hd one_pos, hv⟩ (by simp only [List.length_cons]; lia)).1
    · rw [← up_first n v hd (hc v hv).sum (lab_bpar h hx he hc hv (by lia))]
      exact (mem_outs n (0 :: v) ⟨hd, hv⟩ (by simp only [List.length_cons]; lia)).2

include he1

lemma close (n : ℕ) {v w : List ℕ} (hv : IsNode (deg Q) v) (h0 : v ≠ []) (hw : IsNode (deg Q) w)
    (hl : w.length = v.length) : ‖own T x₀ Q n w - own T x₀ Q 0 w‖ ≤ e v := by
  have hQ := valid_of_cond h hx hc
  refine (own_close h.rep h.cv hQ (eps_succ_le he he1) (fun k => (eps_pos he k).le)
    (fun u hu => (hc u hu).app) n w hw).trans ?_
  rw [hl]
  calc (1 / 2 : ℝ) ^ v.length * eps e Q v.length ≤ 1 * eps e Q v.length :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (eps_pos he _).le
    _ ≤ e v := by rw [one_mul]; exact eps_le he he1 hv h0

/-- Proposition D.3 and part (2) of Theorem 6.1: the block estimate. -/
lemma block {N n i : ℕ} {u : List ℕ} (hv : IsNode (deg Q) (i :: u))
    (hN : (i :: u).length + n = N) :
    pathWeight (wt Q) (i :: u) - 5 * e (i :: u) ≤ fn Q (i :: u)
      (up T x₀ Q (bOf K T x₀ e Q N) (i :: u) n (own T x₀ Q n (i :: u)) -
        up T x₀ Q (bOf K T x₀ e Q N) (i :: u) n (bpar x₀ Q (bOf K T x₀ e Q N) (i :: u))) := by
  have hQ := valid_of_cond h hx hc
  obtain ⟨hbK, hb⟩ := bOf_term h hx he hc N
  obtain ⟨-, hb2, hb3, -⟩ := hb i u hv (by lia)
  set b := bOf K T x₀ e Q N
  set v := i :: u with hvdef
  set a := T (pr x₀ Q v) (anc x₀ Q v)
  have hev := he v
  have hclose : ∀ w, IsNode (deg Q) w → w.length = v.length + 0 →
      ‖own T x₀ Q n w - own T x₀ Q 0 w‖ ≤ e v := fun w hw hl =>
    close h hx he he1 hc n hv (by simp [hvdef]) hw hl
  have hf : ‖fn Q v‖ = 1 := (hc u hv.2).norm i hv.1
  have hfle : ∀ y, fn Q v y ≤ ‖y‖ := fun y =>
    (le_abs_self _).trans (((fn Q v).le_opNorm y).trans (by rw [hf, one_mul]))
  have hA : own T x₀ Q 0 v ∈ K := own_mem h.rep h.cv hQ 0 v hv
  -- before the switch
  have hU : ‖up T x₀ Q b v n (own T x₀ Q n v) - a‖ ≤ 1 - pathWeight (wt Q) v + 2 * e v := by
    have hl : LNear T x₀ Q (1 + e v) v 0 (own T x₀ Q 0 v) :=
      ⟨fun j hj => (hc u hv.2).near i hv.1 j hj, (hc u hv.2).lnear i hv.1⟩
    have h1 := up_near h.rep h.cv hQ hbK (C := 1 + e v + e v) v n (own T x₀ Q n v)
      (own T x₀ Q 0 v) (e v) hv (own_mem h.rep h.cv hQ n v hv) hA
      (by simpa using lnear_fuel h.rep h.cv hQ v 0 _ hv hl hclose)
      (rnear_mono (by linarith) v _ hb3) (hclose v hv rfl)
    have h2 : img T x₀ Q v (own T x₀ Q 0 v) = a := img_eq h.rep i u _ _ (hQ.anc_mem v hv)
    rw [h2] at h1
    have h3 := pathWeight_nonneg hQ v hv
    nlinarith
  -- after the switch
  have hV : ‖up T x₀ Q b v n (b (adr x₀ Q u)) - up T x₀ Q b v 0 (b (adr x₀ Q u))‖ ≤ e v := by
    simpa using up_fuel h.rep h.cv hQ hbK (n := n) hev.le v 0 (b (adr x₀ Q u)) (b (adr x₀ Q u)) hv
      (hbK _) (hbK _) (by simpa using hev.le) hclose
  show _ ≤ fn Q v (up T x₀ Q b v n (own T x₀ Q n v) - up T x₀ Q b v n (b (adr x₀ Q u)))
  have h4 := hfle (a - up T x₀ Q b v n (own T x₀ Q n v))
  have h5 := hfle (up T x₀ Q b v n (b (adr x₀ Q u)) - up T x₀ Q b v 0 (b (adr x₀ Q u)))
  rw [norm_sub_rev] at h4
  simp only [map_sub] at h4 h5 hb2 ⊢
  linarith

end Finish

/-- Theorem 6.1: the switching tree exists. -/
theorem Setup.exists_switchTree (h : Setup K T D 𝒰) : Nonempty (SwitchTree K) := by
  obtain ⟨x₀, hx⟩ := h.D_ne 1
  have hxK := h.D_sub 1 hx
  let e : List ℕ → ℝ := fun v => (1 / 2) ^ (Encodable.encode v + 11)
  have he : ∀ v, 0 < e v := fun v => by positivity
  have he1 : ∀ v, e v ≤ 1 := fun v => pow_le_one₀ (by norm_num) (by norm_num)
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 11)) (1 / 2 ^ 10) := by
    have h1 := hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ 11)
    simp only [← pow_add] at h1
    convert h1 using 1
    norm_num
  have hes : Summable e := hgeo.summable.comp_injective Encodable.encode_injective
  have hesum : ∑' v, e v ≤ 1 / 2 ^ 10 := by
    rw [← hgeo.tsum_eq]
    exact Summable.tsum_le_tsum_of_inj Encodable.encode Encodable.encode_injective
      (fun n _ => by positivity) (fun v => le_rfl) hes hgeo.summable
  let Q := tree K T D 𝒰 x₀ e
  have hc : ∀ u, IsNode (deg Q) u → Cond K T D 𝒰 x₀ Q e u (Q u) := fun u hu =>
    (h.tree_cond hx he u hu).2
  have hQ := valid_of_cond h hxK hc
  let b := fun N => bOf K T x₀ e Q N
  have hbK : ∀ N w, b N w ∈ K := fun N w => (bOf_term h hxK he hc N).1 w
  have hbp : ∀ N v, bpar x₀ Q (b N) v ∈ K := fun N v => by cases v <;> exact hbK N _
  have hout : ∀ i u, IsNode (deg Q) (i :: u) → ∀ N s, 1 ≤ N → N ≤ u.length → IsNode (deg Q) s →
      s.length ≤ N → ∀ r, (r = up T x₀ Q (b N) s (N - s.length) (own T x₀ Q (N - s.length) s) ∨
        r = up T x₀ Q (b N) s (N - s.length) (bpar x₀ Q (b N) s)) →
      1 - e (i :: u) ≤ fn Q (i :: u) (T (pr x₀ Q (i :: u)) (anc x₀ Q (i :: u)) - r) ∧
        fn Q (i :: u) (T (pr x₀ Q (i :: u)) (anc x₀ Q (i :: u)) - r) ≤ 1 + e (i :: u) := by
    intro i u hv N s hN hNu hs hsN r hr
    have h1 := mem_outs h hxK he hc (N := N) (N - s.length) s hs (by lia)
    have h2 : r ∈ outsLe K T x₀ e Q u.length := by
      rcases hr with rfl | rfl
      exacts [⟨N, hN, hNu, h1.1⟩, ⟨N, hN, hNu, h1.2⟩]
    obtain ⟨h3, h4⟩ := (hc u hv.2).outs i hv.1 r h2
    refine ⟨h4, (le_abs_self _).trans (((fn Q (i :: u)).le_opNorm _).trans ?_)⟩
    rw [show ‖fn Q (i :: u)‖ = 1 from (hc u hv.2).norm i hv.1, one_mul]
    exact h3
  refine ⟨
    { deg := deg Q
      wt := wt Q
      U := fun N v => up T x₀ Q (b N) v (N - v.length) (own T x₀ Q (N - v.length) v)
      V := fun N v => up T x₀ Q (b N) v (N - v.length) (bpar x₀ Q (b N) v)
      f := fn Q
      e := e
      deg_pos := hQ.deg_pos
      wt_nonneg := fun i u hv => hQ.wt_nonneg u hv.2 i hv.1
      wt_sum := hQ.wt_sum
      U_mem := fun N v _ hv _ => up_mem h.rep h.cv hQ (hbK N) v _ _ hv (own_mem h.rep h.cv hQ _ v hv)
      V_mem := fun N v _ hv _ => up_mem h.rep h.cv hQ (hbK N) v _ _ hv (hbp N v)
      U_last := fun N v _ hv hl => ?_
      V_first := fun N v _ hv hl => ?_
      V_succ := fun N v i _ hv hl hi => ?_
      norm_f := fun i u hv => (hc u hv.2).norm i hv.1
      e_pos := he
      e_summable := hes
      e_sum := hesum
      gap := fun N i u _ hv hl => ?_
      leaf := fun N s hN hs hl => ?_
      blind := ?_ }⟩
  · obtain ⟨n, rfl⟩ : ∃ n, N = v.length + 1 + n := ⟨N - v.length - 1, by lia⟩
    have h1 : v.length + 1 + n - v.length = n + 1 := by lia
    have h2 : v.length + 1 + n - ((deg Q v - 1) :: v).length = n := by
      simp only [List.length_cons]; lia
    simp only [h1, h2]
    exact up_last n v (hQ.deg_pos v hv)
  · obtain ⟨n, rfl⟩ : ∃ n, N = v.length + 1 + n := ⟨N - v.length - 1, by lia⟩
    have h1 : v.length + 1 + n - v.length = n + 1 := by lia
    have h2 : v.length + 1 + n - (0 :: v).length = n := by simp only [List.length_cons]; lia
    simp only [h1, h2]
    exact up_first n v (hQ.deg_pos v hv) (hQ.wt_sum v hv) (lab_bpar h hxK he hc hv (by lia))
  · obtain ⟨n, rfl⟩ : ∃ n, N = v.length + 1 + n := ⟨N - v.length - 1, by lia⟩
    have h1 : v.length + 1 + n - ((i + 1) :: v).length = n := by simp only [List.length_cons]; lia
    have h2 : v.length + 1 + n - (i :: v).length = n := by simp only [List.length_cons]; lia
    simp only [h1, h2]
    exact up_succ n v i hi
  · exact block h hxK he he1 hc hv (by lia)
  · obtain - | ⟨i, u⟩ := s
    · simp only [List.length_nil] at hl; lia
    have h1 : N - (i :: u).length = 0 := by lia
    simp only [h1]
    refine (up_sub_le h.rep h.cv hQ (hbK N) (i :: u) 0 _ _ hs (own_mem h.rep h.cv hQ 0 _ hs)
      (hbp N _)).trans (mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg hQ _ hs))
    exact ((bOf_term h hxK he hc N).2 i u hs hl.le).2.2.2 hl
  · intro i u hv N₁ s₁ N₂ s₂ h1 h2 h3 h4 h5 h6 h7 h8 r₁ r₂ hr₁ hr₂
    have h9 := hout i u hv N₁ s₁ h1 h3 h5 h7 r₁ hr₁
    have h10 := hout i u hv N₂ s₂ h2 h4 h6 h8 r₂ hr₂
    simp only [map_sub] at h9 h10 ⊢
    rw [abs_le]
    constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]

end Tree

end BruckLeftReversible
