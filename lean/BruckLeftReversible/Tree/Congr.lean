-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Tree.Eval
public import Mathlib.Data.List.Shortlex
import Mathlib.Tactic

/-!
# What the outputs depend on

The tree of Appendix D is built in breadth-first order, from left to right in every level. Here is
this order on the nodes, and the fact that the outputs which are used when the children of `u` are
chosen depend only on the nodes before `u`. The switched values and the root outputs of a finished
depth are functions of the tree above that depth.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

open Finset

set_option linter.unusedSectionVars false

namespace Tree

/-- The breadth-first order on nodes: smaller depth first, then from left to right. -/
def Bfs (w u : List ℕ) : Prop := List.Shortlex (· < ·) w.reverse u.reverse

lemma bfs_wf : WellFounded Bfs := InvImage.wf List.reverse (List.Shortlex.wf wellFounded_lt)

lemma bfs_of_length {w u : List ℕ} (h : w.length < u.length) : Bfs w u :=
  List.Shortlex.of_length_lt (by simpa using h)

lemma bfs_left {h i : ℕ} (hi : h < i) {w s l : List ℕ} (hw : w.length ≤ s.length) :
    Bfs (w ++ h :: l) (s ++ i :: l) := by
  rcases hw.lt_or_eq with h1 | h1
  · exact bfs_of_length (by simp only [List.length_append, List.length_cons]; lia)
  · refine List.Shortlex.of_lex (by simp [h1]) ?_
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact List.Lex.append_left _ (List.Lex.rel hi) _

lemma bfs_irrefl (u : List ℕ) : ¬ Bfs u u := fun h => bfs_wf.asymmetric _ _ h h

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : S → X → X} {x₀ : X} {Q Q' : List ℕ → Kids S X}

/-- `Q` and `Q'` agree above depth `k`. -/
def Short (Q Q' : List ℕ → Kids S X) (k : ℕ) : Prop := ∀ w : List ℕ, w.length < k → Q w = Q' w

/-- `Q` and `Q'` agree left of the path to `v`, down to `m` levels below `v`. -/
def LeftA (Q Q' : List ℕ → Kids S X) (m : ℕ) (v : List ℕ) : Prop :=
  ∀ s i l, v = s ++ i :: l → ∀ h < i, ∀ w : List ℕ, w.length < m + s.length →
    Q (w ++ h :: l) = Q' (w ++ h :: l)

lemma Short.mono {k k' : ℕ} (h : Short Q Q' k) (hk : k' ≤ k) : Short Q Q' k' :=
  fun w hw => h w (hw.trans_le hk)

lemma Short.symm {k : ℕ} (h : Short Q Q' k) : Short Q' Q k := fun w hw => (h w hw).symm

lemma Short.leftA {N m : ℕ} {v : List ℕ} (h : Short Q Q' N) (hv : v.length + m ≤ N) :
    LeftA Q Q' m v := by
  rintro s i l rfl j - w hw
  refine h _ ?_
  simp only [List.length_append, List.length_cons] at hv ⊢
  lia

lemma leftA_of_bfs {u : List ℕ} (h : ∀ w, Bfs w u → Q w = Q' w) : LeftA Q Q' 1 u := by
  rintro s i l rfl j hj w hw
  exact h _ (bfs_left hj (by lia))

lemma short_of_bfs {u : List ℕ} (h : ∀ w, Bfs w u → Q w = Q' w) : Short Q Q' u.length :=
  fun w hw => h w (bfs_of_length hw)

lemma LeftA.tail {m i : ℕ} {u : List ℕ} (h : LeftA Q Q' m (i :: u)) : LeftA Q Q' (m + 1) u := by
  rintro s j l rfl k hk w hw
  exact h (i :: s) j l rfl k hk w (by simp only [List.length_cons]; lia)

lemma lab_congr : ∀ {v : List ℕ}, Short Q Q' v.length → lab x₀ Q v = lab x₀ Q' v
  | [], _ => rfl
  | _ :: u, h => by rw [lab, lab, h u (by simp)]

lemma anc_congr : ∀ {v : List ℕ}, Short Q Q' v.length → anc x₀ Q v = anc x₀ Q' v
  | [], _ => rfl
  | _ :: u, h => by rw [anc, anc, h u (by simp)]

lemma fn_congr : ∀ {v : List ℕ}, Short Q Q' v.length → fn Q v = fn Q' v
  | [], _ => rfl
  | _ :: u, h => by rw [fn, fn, h u (by simp)]

lemma adr_congr : ∀ {v : List ℕ}, Short Q Q' v.length → adr x₀ Q v = adr x₀ Q' v
  | [], _ => rfl
  | i :: u, h => by rw [adr, adr, lab_congr h, adr_congr (h.mono (by simp))]

lemma pr_congr : ∀ {v : List ℕ}, Short Q Q' v.length → pr x₀ Q v = pr x₀ Q' v
  | [], _ => rfl
  | i :: u, h => by rw [pr, pr, lab_congr h, pr_congr (h.mono (by simp))]

lemma isNode_congr : ∀ {v : List ℕ}, Short Q Q' v.length → (IsNode (deg Q) v ↔ IsNode (deg Q') v)
  | [], _ => Iff.rfl
  | i :: u, h => by
    rw [IsNode, IsNode, isNode_congr (h.mono (by simp)), deg, deg, h u (by simp)]

lemma own_congr : ∀ (m : ℕ) (v : List ℕ), lab x₀ Q v = lab x₀ Q' v → anc x₀ Q v = anc x₀ Q' v →
    (∀ w : List ℕ, w.length < m → Q (w ++ v) = Q' (w ++ v)) →
    own T x₀ Q m v = own T x₀ Q' m v
  | 0, v, h1, h2, _ => by rw [own, own, h1, h2]
  | m + 1, v, h1, _, h => by
    have h0 : Q v = Q' v := h [] (by simp)
    rw [own, own, h1, deg, deg, h0]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [wt, wt, h0, own_congr m (i :: v) (by rw [lab, lab, h0]) (by rw [anc, anc, h0]) fun w hw => ?_]
    simpa using h (w ++ [i]) (by simpa using hw)

lemma own_left_congr {m i j : ℕ} {u : List ℕ} (h : Short Q Q' (i :: u).length)
    (hl : LeftA Q Q' m (i :: u)) (hj : j < i) :
    own T x₀ Q m (j :: u) = own T x₀ Q' m (j :: u) := by
  have h0 : Q u = Q' u := h u (by simp)
  exact own_congr m _ (by rw [lab, lab, h0]) (by rw [anc, anc, h0])
    fun w hw => hl [] i u rfl j hj w (by simpa using hw)

lemma up_congr (b : List (S × ℕ+) → X) : ∀ (v : List ℕ) (m : ℕ) (z : X), Short Q Q' v.length →
    LeftA Q Q' m v → up T x₀ Q b v m z = up T x₀ Q' b v m z
  | [], _, _, _, _ => rfl
  | i :: u, m, z, h, hl => by
    have h0 : Q u = Q' u := h u (by simp)
    have h1 : Short Q Q' u.length := h.mono (by simp)
    have h2 : mix (fun h => wt Q (h :: u)) (deg Q u) i (fun h => own T x₀ Q m (h :: u)) z
        (b (adr x₀ Q u)) = mix (fun h => wt Q' (h :: u)) (deg Q' u) i
          (fun h => own T x₀ Q' m (h :: u)) z (b (adr x₀ Q' u)) := by
      simp only [mix, wt, deg, h0, adr_congr h1]
      congr 2
      exact sum_congr rfl fun j hj => by rw [own_left_congr h hl (mem_range.mp hj)]
    rw [up, up, h2, lab_congr h1, up_congr b u (m + 1) _ h1 hl.tail]

lemma lnear_congr (C : ℝ) : ∀ (v : List ℕ) (m : ℕ) (A : X), Short Q Q' v.length →
    LeftA Q Q' m v → (LNear T x₀ Q C v m A ↔ LNear T x₀ Q' C v m A)
  | [], _, _, _, _ => Iff.rfl
  | i :: u, m, A, h, hl => by
    have h1 : Short Q Q' u.length := h.mono (by simp)
    rw [LNear, LNear, lab_congr h1, lnear_congr C u (m + 1) _ h1 hl.tail]
    refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
    rw [own_left_congr h hl hj]

lemma rnear_congr (b : List (S × ℕ+) → X) (C : ℝ) : ∀ (v : List ℕ) (A : X), Short Q Q' v.length →
    (RNear T x₀ Q b C v A ↔ RNear T x₀ Q' b C v A)
  | [], _, _ => Iff.rfl
  | _ :: u, A, h => by
    have h1 : Short Q Q' u.length := h.mono (by simp)
    rw [RNear, RNear, lab_congr h1, adr_congr h1, rnear_congr b C u _ h1]

section Depth

variable (K : Set X) (T : S → X → X) (x₀ : X) (e : List ℕ → ℝ) (Q : List ℕ → Kids S X)

/-- The switched values of depth `N` (Lemma D.1): they fit together along the tree, they are far
from the images of the own outputs in the direction of the functionals, and they are not too far
from them in norm. -/
def Term (N : ℕ) (b : List (S × ℕ+) → X) : Prop :=
  (∀ w, b w ∈ K) ∧ ∀ i u, IsNode (deg Q) (i :: u) → (i :: u).length ≤ N →
    T (lab x₀ Q (i :: u)) (b (adr x₀ Q (i :: u))) = b (adr x₀ Q u) ∧
    1 - 2 * e (i :: u) ≤ fn Q (i :: u) (T (pr x₀ Q (i :: u)) (anc x₀ Q (i :: u)) -
      up T x₀ Q b (i :: u) 0 (b (adr x₀ Q u))) ∧
    RNear T x₀ Q b (1 + e (i :: u)) (i :: u) (T (lab x₀ Q (i :: u)) (anc x₀ Q (i :: u))) ∧
    ((i :: u).length = N → ‖own T x₀ Q 0 (i :: u) - b (adr x₀ Q u)‖ ≤ 1 + 1 / 2 ^ (N + 10))

open Classical in

/-- A choice of the switched values of depth `N`. -/
def bOf (N : ℕ) : List (S × ℕ+) → X :=
  if h : ∃ b, Term K T x₀ e Q N b then h.choose else fun _ => x₀

/-- The root outputs of depth `N`. -/
def outs (N : ℕ) : Set X :=
  {r | ∃ s, IsNode (deg Q) s ∧ s.length = N ∧
    (r = up T x₀ Q (bOf K T x₀ e Q N) s 0 (own T x₀ Q 0 s) ∨
      r = up T x₀ Q (bOf K T x₀ e Q N) s 0 (bpar x₀ Q (bOf K T x₀ e Q N) s))}

/-- The root outputs of the depths `1, …, k`. -/
def outsLe (k : ℕ) : Set X := {r | ∃ N, 1 ≤ N ∧ N ≤ k ∧ r ∈ outs K T x₀ e Q N}

/-- The nodes of depth `n`. -/
def nodesF : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (nodesF n).biUnion fun u => (range (deg Q u)).image (· :: u)

/-- A positive number below all errors of the nodes of depth `1, …, k`: their product. -/
def eps : ℕ → ℝ
  | 0 => 1
  | k + 1 => eps k * ∏ v ∈ nodesF Q (k + 1), e v

end Depth

lemma mem_nodesF {v : List ℕ} : ∀ {n : ℕ}, v ∈ nodesF Q n ↔ IsNode (deg Q) v ∧ v.length = n
  | 0 => by
    rw [nodesF, mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨trivial, rfl⟩, fun h => List.length_eq_zero_iff.mp h.2⟩
  | n + 1 => by
    simp only [nodesF, mem_biUnion, mem_image, mem_range]
    constructor
    · rintro ⟨u, hu, i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := mem_nodesF.mp hu
      exact ⟨⟨hi, h1⟩, by simp [h2]⟩
    · rintro ⟨h1, h2⟩
      obtain - | ⟨i, u⟩ := v
      · simp at h2
      · exact ⟨u, mem_nodesF.mpr ⟨h1.2, by simpa using h2⟩, i, h1.1, rfl⟩

variable {K : Set X} {e : List ℕ → ℝ}

lemma nodesF_congr {n : ℕ} (h : Short Q Q' n) : nodesF Q n = nodesF Q' n := by
  ext v
  rw [mem_nodesF, mem_nodesF]
  refine and_congr_left fun hv => isNode_congr (h.mono hv.le)

lemma eps_congr : ∀ {k : ℕ}, Short Q Q' k → eps e Q k = eps e Q' k
  | 0, _ => rfl
  | k + 1, h => by rw [eps, eps, eps_congr (h.mono (Nat.le_succ k)), nodesF_congr h]

lemma term_congr {N : ℕ} (h : Short Q Q' N) : Term K T x₀ e Q N = Term K T x₀ e Q' N := by
  funext b
  refine propext (and_congr_right fun _ => forall₂_congr fun i u => ?_)
  by_cases hN : (i :: u).length ≤ N
  · have h1 := h.mono hN
    have h2 : Short Q Q' u.length := h1.mono (by simp)
    rw [isNode_congr h1, lab_congr h1, adr_congr h1, adr_congr h2, fn_congr h1, pr_congr h1,
      anc_congr h1, up_congr b _ 0 _ h1 (h.leftA hN), rnear_congr b _ _ _ h1, own, own,
      lab_congr h1, anc_congr h1]
  · exact ⟨fun _ _ h' => absurd h' hN, fun _ _ h' => absurd h' hN⟩

lemma bOf_congr {N : ℕ} (h : Short Q Q' N) : bOf K T x₀ e Q N = bOf K T x₀ e Q' N := by
  rw [bOf, bOf, term_congr h]

lemma bpar_congr (b : List (S × ℕ+) → X) : ∀ {v : List ℕ}, Short Q Q' v.length →
    bpar x₀ Q b v = bpar x₀ Q' b v
  | [], _ => rfl
  | _ :: u, h => by rw [bpar, bpar, adr_congr (h.mono (by simp))]

lemma outs_congr {N : ℕ} (h : Short Q Q' N) : outs K T x₀ e Q N = outs K T x₀ e Q' N := by
  ext r
  refine exists_congr fun s => ?_
  by_cases hs : s.length = N
  · have h1 := h.mono hs.le
    have h2 := h.leftA (v := s) (m := 0) hs.le
    rw [isNode_congr h1, bOf_congr h, up_congr _ s 0 _ h1 h2, up_congr _ s 0 _ h1 h2, own, own,
      lab_congr h1, anc_congr h1, bpar_congr _ h1]
  · exact ⟨fun h' => absurd h'.2.1 hs, fun h' => absurd h'.2.1 hs⟩

lemma outsLe_congr {k : ℕ} (h : Short Q Q' k) : outsLe K T x₀ e Q k = outsLe K T x₀ e Q' k := by
  ext r
  refine exists_congr fun N => and_congr_right fun _ => and_congr_right fun hN => ?_
  rw [outs_congr (h.mono hN)]

lemma eps_pos (he : ∀ v, 0 < e v) : ∀ k, 0 < eps e Q k
  | 0 => zero_lt_one
  | k + 1 => mul_pos (eps_pos he k) (prod_pos fun v _ => he v)

lemma eps_succ_le (he : ∀ v, 0 < e v) (he1 : ∀ v, e v ≤ 1) (k : ℕ) :
    eps e Q (k + 1) ≤ eps e Q k :=
  mul_le_of_le_one_right (eps_pos he k).le (prod_le_one₀ (fun v _ => (he v).le) fun v _ => he1 v)

lemma eps_le_one (he : ∀ v, 0 < e v) (he1 : ∀ v, e v ≤ 1) : ∀ k, eps e Q k ≤ 1
  | 0 => le_rfl
  | k + 1 => (eps_succ_le he he1 k).trans (eps_le_one he he1 k)

lemma eps_le (he : ∀ v, 0 < e v) (he1 : ∀ v, e v ≤ 1) {v : List ℕ} (hv : IsNode (deg Q) v)
    (h0 : v ≠ []) : eps e Q v.length ≤ e v := by
  obtain - | ⟨i, u⟩ := v
  · exact absurd rfl h0
  · have h1 : i :: u ∈ nodesF Q (u.length + 1) := mem_nodesF.mpr ⟨hv, rfl⟩
    rw [List.length_cons, eps, ← mul_prod_erase _ _ h1]
    have h2 : ∏ w ∈ (nodesF Q (u.length + 1)).erase (i :: u), e w ≤ 1 :=
      prod_le_one₀ (fun v _ => (he v).le) fun v _ => he1 v
    have h3 : 0 ≤ ∏ w ∈ (nodesF Q (u.length + 1)).erase (i :: u), e w :=
      prod_nonneg fun v _ => (he v).le
    calc _ ≤ 1 * (e (i :: u) * 1) :=
          mul_le_mul (eps_le_one he he1 _) (mul_le_mul_of_nonneg_left h2 (he _).le)
            (mul_nonneg (he _).le h3) zero_le_one
      _ = e (i :: u) := by ring

lemma bOf_mem (hx : x₀ ∈ K) (N : ℕ) (w : List (S × ℕ+)) : bOf K T x₀ e Q N w ∈ K := by
  rw [bOf]
  split_ifs with h
  · exact h.choose_spec.1 w
  · exact hx

lemma outs_subset (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) (hx : x₀ ∈ K)
    (N : ℕ) : outs K T x₀ e Q N ⊆ K := by
  have hb := bOf_mem (T := T) (e := e) (Q := Q) hx N
  rintro r ⟨s, hs, -, rfl | rfl⟩
  · exact up_mem hT hK hQ hb s 0 _ hs (own_mem hT hK hQ 0 s hs)
  · refine up_mem hT hK hQ hb s 0 _ hs ?_
    cases s <;> exact hb _

lemma outsLe_subset (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) (hx : x₀ ∈ K)
    (k : ℕ) : outsLe K T x₀ e Q k ⊆ K := by
  rintro r ⟨N, -, -, hr⟩
  exact outs_subset hT hK hQ hx N hr

lemma outsLe_finite (k : ℕ) : (outsLe K T x₀ e Q k).Finite := by
  have h1 : ∀ N, (outs K T x₀ e Q N).Finite := fun N => by
    refine (((nodesF Q N).finite_toSet.image fun s =>
      up T x₀ Q (bOf K T x₀ e Q N) s 0 (own T x₀ Q 0 s)).union
      ((nodesF Q N).finite_toSet.image fun s =>
        up T x₀ Q (bOf K T x₀ e Q N) s 0 (bpar x₀ Q (bOf K T x₀ e Q N) s))).subset ?_
    rintro r ⟨s, hs, hl, h | h⟩
    · exact Or.inl ⟨s, mem_coe.mpr (mem_nodesF.mpr ⟨hs, hl⟩), h.symm⟩
    · exact Or.inr ⟨s, mem_coe.mpr (mem_nodesF.mpr ⟨hs, hl⟩), h.symm⟩
  refine ((Set.finite_Iic k).biUnion fun N _ => h1 N).subset ?_
  rintro r ⟨N, -, h2, h3⟩
  exact Set.mem_biUnion h2 h3

end Tree

end BruckLeftReversible
