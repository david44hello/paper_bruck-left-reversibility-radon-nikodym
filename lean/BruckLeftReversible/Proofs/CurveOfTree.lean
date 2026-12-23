-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Tree.Interface
import BruckLeftReversible.Tree.Build
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic

/-!
# The Lipschitz curve of a switching tree

Section 7 of the paper: Lemmas 7.1 and 7.2 and the curve of Theorem 7.3, from the switching tree.
Every node `v` gets an interval `[lft v, rgt v]` of length `W v`; the intervals of the children fill
the interval of the parent from right to left. The curve is a weak limit of piecewise linear curves
through the root outputs.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace SwitchTree

variable (Tr : SwitchTree K)

/-- The weight of the path to a node. -/
def W (v : List ℕ) : ℝ := pathWeight Tr.wt v

/-- The left end point of the interval of a node. -/
def lft : List ℕ → ℝ
  | [] => 0
  | i :: u => lft u + ∑ j ∈ Finset.Ico (i + 1) (Tr.deg u), Tr.W (j :: u)

/-- The right end point of the interval of a node. -/
def rgt (v : List ℕ) : ℝ := Tr.lft v + Tr.W v

lemma W_nonneg : ∀ v, IsNode Tr.deg v → 0 ≤ Tr.W v
  | [], _ => zero_le_one
  | i :: u, h => mul_nonneg (Tr.wt_nonneg i u h) (W_nonneg u h.2)

lemma W_sum {u : List ℕ} (h : IsNode Tr.deg u) :
    ∑ i ∈ Finset.range (Tr.deg u), Tr.W (i :: u) = Tr.W u := by
  have h1 : ∀ i, Tr.W (i :: u) = Tr.wt (i :: u) * Tr.W u := fun i => rfl
  simp only [h1, ← Finset.sum_mul, Tr.wt_sum u h, one_mul]

lemma tail_nonneg {u : List ℕ} (h : IsNode Tr.deg u) (i : ℕ) :
    0 ≤ ∑ j ∈ Finset.Ico i (Tr.deg u), Tr.W (j :: u) :=
  Finset.sum_nonneg fun _ hj => Tr.W_nonneg _ ⟨(Finset.mem_Ico.mp hj).2, h⟩

lemma rgt_eq {i : ℕ} {u : List ℕ} (h : IsNode Tr.deg (i :: u)) :
    Tr.rgt (i :: u) = Tr.lft u + ∑ j ∈ Finset.Ico i (Tr.deg u), Tr.W (j :: u) := by
  rw [rgt, lft, Finset.sum_eq_sum_Ico_succ_bot h.1]
  ring

lemma rgt_succ {i : ℕ} {u : List ℕ} (h : IsNode Tr.deg ((i + 1) :: u)) :
    Tr.rgt ((i + 1) :: u) = Tr.lft (i :: u) := by rw [Tr.rgt_eq h, lft]

lemma lft_last (u : List ℕ) : Tr.lft ((Tr.deg u - 1) :: u) = Tr.lft u := by
  rw [lft, Finset.Ico_eq_empty (by lia), Finset.sum_empty, add_zero]

lemma rgt_first {u : List ℕ} (h : IsNode Tr.deg u) : Tr.rgt (0 :: u) = Tr.rgt u := by
  rw [Tr.rgt_eq ⟨Tr.deg_pos u h, h⟩, ← Finset.range_eq_Ico, Tr.W_sum h, rgt]

lemma lft_le_rgt {v : List ℕ} (h : IsNode Tr.deg v) : Tr.lft v ≤ Tr.rgt v :=
  le_add_of_nonneg_right (Tr.W_nonneg v h)

lemma lft_le_child {i : ℕ} {u : List ℕ} (h : IsNode Tr.deg (i :: u)) :
    Tr.lft u ≤ Tr.lft (i :: u) := le_add_of_nonneg_right (Tr.tail_nonneg h.2 _)

lemma child_le_rgt {i : ℕ} {u : List ℕ} (h : IsNode Tr.deg (i :: u)) :
    Tr.rgt (i :: u) ≤ Tr.rgt u := by
  rw [Tr.rgt_eq h, rgt, ← Tr.W_sum h.2, Finset.range_eq_Ico]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (Nat.zero_le i)) fun j hj _ => ?_) _
  exact Tr.W_nonneg _ ⟨(Finset.mem_Ico.mp hj).2, h.2⟩

lemma node_of_append : ∀ {w v : List ℕ}, IsNode Tr.deg (w ++ v) → IsNode Tr.deg v
  | [], _, h => h
  | _ :: w, _, h => node_of_append (w := w) h.2

lemma desc_le : ∀ (w : List ℕ) {v : List ℕ}, IsNode Tr.deg (w ++ v) →
    Tr.lft v ≤ Tr.lft (w ++ v) ∧ Tr.rgt (w ++ v) ≤ Tr.rgt v
  | [], _, _ => ⟨le_rfl, le_rfl⟩
  | i :: w, v, h => by
    obtain ⟨h1, h2⟩ := desc_le w h.2
    exact ⟨h1.trans (Tr.lft_le_child h), (Tr.child_le_rgt h).trans h2⟩

lemma lft_root : Tr.lft [] = 0 := by rw [lft]

lemma rgt_root : Tr.rgt [] = 1 := by simp [rgt, lft, W, pathWeight]

lemma mem_unit {v : List ℕ} (h : IsNode Tr.deg v) :
    Tr.lft v ∈ Icc (0 : ℝ) 1 ∧ Tr.rgt v ∈ Icc (0 : ℝ) 1 := by
  have h1 := Tr.desc_le v (v := []) (by simpa using h)
  rw [List.append_nil, Tr.lft_root, Tr.rgt_root] at h1
  have h2 := Tr.lft_le_rgt h
  exact ⟨⟨h1.1, h2.trans h1.2⟩, ⟨h1.1.trans h2, h1.2⟩⟩

/-! ### The curves of finite depth -/

omit [NormedSpace ℝ X] in
/-- Two Lipschitz functions on adjacent intervals with the same value at the common end point. -/
lemma glue {M : NNReal} {g₁ g₂ : ℝ → X} {a b c : ℝ} (h₁ : LipschitzOnWith M g₁ (Icc a b))
    (h₂ : LipschitzOnWith M g₂ (Icc b c)) (hb : g₁ b = g₂ b) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ g : ℝ → X, LipschitzOnWith M g (Icc a c) ∧ EqOn g g₁ (Icc a b) ∧ EqOn g g₂ (Icc b c) := by
  let g : ℝ → X := fun t => if t ≤ b then g₁ t else g₂ t
  have e₁ : EqOn g g₁ (Icc a b) := fun t ht => ite_eq_left ht.2
  have e₂ : EqOn g g₂ (Icc b c) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans hb
    · exact ite_eq_right h.not_ge
  have key : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, s ≤ t → dist (g s) (g t) ≤ M * dist s t := by
    intro s hs t ht hst
    rcases le_total t b with htb | htb
    · rw [e₁ ⟨hs.1, hst.trans htb⟩, e₁ ⟨ht.1, htb⟩]
      exact h₁.dist_le_mul s ⟨hs.1, hst.trans htb⟩ t ⟨ht.1, htb⟩
    · rcases le_total s b with hsb | hsb
      · have h3 := h₁.dist_le_mul s ⟨hs.1, hsb⟩ b ⟨hab, le_rfl⟩
        have h4 := h₂.dist_le_mul b ⟨le_rfl, hbc⟩ t ⟨htb, ht.2⟩
        rw [e₁ ⟨hs.1, hsb⟩, e₂ ⟨htb, ht.2⟩]
        have h5 := dist_triangle (g₁ s) (g₁ b) (g₂ t)
        rw [hb] at h3 h5
        have h6 : dist s t = dist s b + dist b t := by
          rw [dist_comm s t, dist_comm s b, dist_comm b t, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        rw [h6, mul_add]
        linarith
      · rw [e₂ ⟨hsb, hs.2⟩, e₂ ⟨htb, ht.2⟩]
        exact h₂.dist_le_mul s ⟨hsb, hs.2⟩ t ⟨htb, ht.2⟩
  refine ⟨g, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_, e₁, e₂⟩
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [dist_comm, dist_comm s t]; exact key t ht s hs h

/-- The Lipschitz constant at depth `N`. -/
def lipC (N : ℕ) : NNReal := 1 + 1 / 2 ^ (N + 10)

lemma coe_lipC (N : ℕ) : (lipC N : ℝ) = 1 + 1 / 2 ^ (N + 10) := by simp [lipC]

/-- `g` passes through the root outputs of all nodes below `v` down to depth `N`. -/
def Through (N : ℕ) (v : List ℕ) (g : ℝ → X) : Prop :=
  ∀ w, IsNode Tr.deg (w ++ v) → (w ++ v).length ≤ N →
    g (Tr.lft (w ++ v)) = Tr.U N (w ++ v) ∧ g (Tr.rgt (w ++ v)) = Tr.V N (w ++ v)

lemma exists_segment (hcv : Convex ℝ K) {N : ℕ} {v : List ℕ} (hN : 1 ≤ N) (hv : IsNode Tr.deg v)
    (hl : v.length = N) : ∃ g : ℝ → X, LipschitzOnWith (lipC N) g (Icc (Tr.lft v) (Tr.rgt v)) ∧
      MapsTo g (Icc (Tr.lft v) (Tr.rgt v)) K ∧ Tr.Through N v g := by
  have hU := Tr.U_mem N v hN hv hl.le
  have hV := Tr.V_mem N v hN hv hl.le
  have hleaf : ‖Tr.U N v - Tr.V N v‖ ≤ Tr.W v * lipC N := by
    rw [coe_lipC]; exact Tr.leaf N v hN hv hl
  have hthrough : ∀ g : ℝ → X, g (Tr.lft v) = Tr.U N v → g (Tr.rgt v) = Tr.V N v →
      Tr.Through N v g := by
    intro g h1 h2 w _ hw
    have h3 : w = [] := by
      rw [List.length_append] at hw
      exact List.length_eq_zero_iff.mp (by lia)
    subst h3
    exact ⟨h1, h2⟩
  rcases (Tr.W_nonneg v hv).eq_or_lt with h0 | h0
  · have h1 : Tr.U N v = Tr.V N v := by
      rw [← h0, zero_mul] at hleaf
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hleaf)
    exact ⟨fun _ => Tr.U N v, (LipschitzWith.const' _).lipschitzOnWith, fun _ _ => hU,
      hthrough _ rfl h1⟩
  · let g : ℝ → X := fun t => Tr.U N v + ((t - Tr.lft v) / Tr.W v) • (Tr.V N v - Tr.U N v)
    refine ⟨g, LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_, fun t ht => ?_,
      hthrough g (by simp [g]) (by simp [g, rgt, h0.ne'])⟩
    · have h1 : g s - g t = ((s - t) / Tr.W v) • (Tr.V N v - Tr.U N v) := by
        simp only [g]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [dist_eq_norm, h1, norm_smul, norm_div, Real.norm_of_nonneg h0.le,
        dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ h0, norm_sub_rev (Tr.V N v)]
      calc ‖s - t‖ * ‖Tr.U N v - Tr.V N v‖ ≤ ‖s - t‖ * (Tr.W v * lipC N) :=
            mul_le_mul_of_nonneg_left hleaf (norm_nonneg _)
        _ = _ := by ring
    · have h1 : (t - Tr.lft v) / Tr.W v ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by linarith [ht.1]) h0.le, (div_le_one h0).mpr ?_⟩
        have := ht.2
        rw [rgt] at this
        linarith
      exact hcv.add_smul_sub_mem hU hV h1

/-- For every node there is a Lipschitz curve in `K` through all root outputs below it. -/
lemma exists_curve_below (hcv : Convex ℝ K) {N : ℕ} (hN : 1 ≤ N) : ∀ (n : ℕ) (v : List ℕ),
    IsNode Tr.deg v → v.length + n = N →
    ∃ g : ℝ → X, LipschitzOnWith (lipC N) g (Icc (Tr.lft v) (Tr.rgt v)) ∧
      MapsTo g (Icc (Tr.lft v) (Tr.rgt v)) K ∧ Tr.Through N v g
  | 0, v, hv, hl => Tr.exists_segment hcv hN hv (by simpa using hl)
  | n + 1, v, hv, hl => by
    have ih := fun i (hi : i < Tr.deg v) => exists_curve_below hcv hN n (i :: v) ⟨hi, hv⟩
      (by simp only [List.length_cons]; lia)
    have hd := Tr.deg_pos v hv
    have hvN : v.length < N := by lia
    -- glue the children with numbers `deg v - 1, …, deg v - 1 - k`
    have key : ∀ k, k < Tr.deg v → ∃ g : ℝ → X,
        LipschitzOnWith (lipC N) g (Icc (Tr.lft v) (Tr.rgt ((Tr.deg v - 1 - k) :: v))) ∧
        MapsTo g (Icc (Tr.lft v) (Tr.rgt ((Tr.deg v - 1 - k) :: v))) K ∧
        ∀ i < Tr.deg v, Tr.deg v - 1 - k ≤ i → Tr.Through N (i :: v) g := by
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨g, h1, h2, h3⟩ := ih (Tr.deg v - 1) (by lia)
        rw [Tr.lft_last] at h1 h2
        refine ⟨g, h1, h2, fun i hi hi' => ?_⟩
        obtain rfl : i = Tr.deg v - 1 := by lia
        exact h3
      | succ k ihk =>
        intro hk
        obtain ⟨g₁, h1, h2, h3⟩ := ihk (by lia)
        obtain ⟨j, hj⟩ : ∃ j, Tr.deg v - 1 - k = j + 1 := ⟨Tr.deg v - 1 - k - 1, by lia⟩
        have hj' : Tr.deg v - 1 - (k + 1) = j := by lia
        have hjd : j + 1 < Tr.deg v := by lia
        rw [hj] at h1 h2 h3
        rw [hj']
        obtain ⟨g₂, h4, h5, h6⟩ := ih j (by lia)
        have hnode : IsNode Tr.deg ((j + 1) :: v) := ⟨hjd, hv⟩
        have hnode' : IsNode Tr.deg (j :: v) := ⟨by lia, hv⟩
        have hends := Tr.rgt_succ hnode
        rw [hends] at h1 h2
        have hval : g₁ (Tr.lft (j :: v)) = g₂ (Tr.lft (j :: v)) := by
          have h7 := (h3 (j + 1) hjd le_rfl [] hnode (by simp only [List.nil_append, List.length_cons]; lia)).2
          have h8 := (h6 [] hnode' (by simp only [List.nil_append, List.length_cons]; lia)).1
          simp only [List.nil_append] at h7 h8
          rw [← hends, h7, hends, h8]
          exact Tr.V_succ N v j hN hv hvN hjd
        obtain ⟨g, h7, h8, h9⟩ := glue h1 h4 hval (Tr.lft_le_child hnode') (Tr.lft_le_rgt hnode')
        refine ⟨g, h7, fun t ht => ?_, fun i hi hij w hw hwN => ?_⟩
        · rcases le_total t (Tr.lft (j :: v)) with h | h
          · rw [h8 ⟨ht.1, h⟩]; exact h2 ⟨ht.1, h⟩
          · rw [h9 ⟨h, ht.2⟩]; exact h5 ⟨h, ht.2⟩
        · have h10 := Tr.desc_le w hw
          have h11 := Tr.lft_le_rgt hw
          rcases hij.eq_or_lt with rfl | hij
          · rw [h9 ⟨h10.1, h11.trans h10.2⟩, h9 ⟨h10.1.trans h11, h10.2⟩]
            exact h6 w hw hwN
          · have h12 : Tr.rgt (i :: v) ≤ Tr.lft (j :: v) := by
              rw [Tr.rgt_eq ⟨hi, hv⟩, lft]
              refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_left hij) fun l hl _ => ?_) _
              exact Tr.W_nonneg _ ⟨(Finset.mem_Ico.mp hl).2, hv⟩
            have h13 := Tr.lft_le_child (i := i) (u := v) ⟨hi, hv⟩
            rw [h8 ⟨h13.trans h10.1, (h11.trans h10.2).trans h12⟩,
              h8 ⟨(h13.trans h10.1).trans h11, h10.2.trans h12⟩]
            exact h3 i hi hij w hw hwN
    obtain ⟨g, h1, h2, h3⟩ := key (Tr.deg v - 1) (by lia)
    rw [Nat.sub_self, Tr.rgt_first hv] at h1 h2
    refine ⟨g, h1, h2, fun w hw hwN => ?_⟩
    rcases w.eq_nil_or_concat with rfl | ⟨w', i, rfl⟩
    · have h4 := (h3 (Tr.deg v - 1) (by lia) (by lia) [] ⟨by lia, hv⟩
        (by simp only [List.nil_append, List.length_cons]; lia)).1
      have h5 := (h3 0 hd (by lia) [] ⟨hd, hv⟩
        (by simp only [List.nil_append, List.length_cons]; lia)).2
      simp only [List.nil_append] at h4 h5 ⊢
      rw [Tr.lft_last, Tr.U_last N v hN hv hvN] at h4
      rw [Tr.rgt_first hv, Tr.V_first N v hN hv hvN] at h5
      exact ⟨h4, h5⟩
    · have h4 : w'.concat i ++ v = w' ++ i :: v := by simp
      rw [h4] at hw hwN ⊢
      exact h3 i (Tr.node_of_append hw).1 (by lia) w' hw hwN

/-! ### The root outputs and the space `Y` -/

/-- All root outputs. -/
def Out : Set X :=
  {r | ∃ N s, 1 ≤ N ∧ IsNode Tr.deg s ∧ s.length ≤ N ∧ (r = Tr.U N s ∨ r = Tr.V N s)}

/-- The space `Y`: the closed span of the differences of root outputs. -/
def Y : Submodule ℝ X :=
  (Submodule.span ℝ {x | ∃ r₁ ∈ Tr.Out, ∃ r₂ ∈ Tr.Out, x = r₁ - r₂}).topologicalClosure

lemma isClosed_Y : IsClosed (Tr.Y : Set X) := Submodule.isClosed_topologicalClosure _

lemma sub_mem_Y {r₁ r₂ : X} (h₁ : r₁ ∈ Tr.Out) (h₂ : r₂ ∈ Tr.Out) : r₁ - r₂ ∈ Tr.Y :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r₁, h₁, r₂, h₂, rfl⟩)

lemma e_small {ε : ℝ} (hε : 0 < ε) : ∃ k, ∀ v : List ℕ, k ≤ v.length → Tr.e v ≤ ε := by
  have h1 : {v | ¬ Tr.e v < ε}.Finite :=
    (Tr.e_summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hε))
  obtain ⟨k, hk⟩ := (h1.image List.length).bddAbove
  refine ⟨k + 1, fun v hv => ?_⟩
  by_contra hcon
  have := hk ⟨v, fun h => hcon h.le, rfl⟩
  lia

/-- Lemma 7.1: the functionals of deep nodes tend to zero at each point of `Y`. -/
lemma vanish {y : X} (hy : y ∈ Tr.Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ i u, IsNode Tr.deg (i :: u) → k ≤ (i :: u).length → |Tr.f (i :: u) y| ≤ ε := by
  have h1 : ∀ x ∈ Submodule.span ℝ {x | ∃ r₁ ∈ Tr.Out, ∃ r₂ ∈ Tr.Out, x = r₁ - r₂}, ∀ ε > 0,
      ∃ k, ∀ i u, IsNode Tr.deg (i :: u) → k ≤ (i :: u).length → |Tr.f (i :: u) x| ≤ ε := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro ε hε
      obtain ⟨r₁, ⟨N₁, s₁, h1, h2, h3, h4⟩, r₂, ⟨N₂, s₂, h5, h6, h7, h8⟩, rfl⟩ := hx
      obtain ⟨k, hk⟩ := Tr.e_small (half_pos hε)
      refine ⟨max k (max N₁ N₂ + 1), fun i u hv hl => ?_⟩
      have h9 : max N₁ N₂ + 1 ≤ (i :: u).length := (le_max_right _ _).trans hl
      simp only [List.length_cons] at h9
      have h10 := Tr.blind i u hv N₁ s₁ N₂ s₂ h1 h5 (by lia) (by lia) h2 h6 h3 h7 r₁ r₂ h4 h8
      linarith [hk _ ((le_max_left _ _).trans hl)]
    | zero => exact fun ε hε => ⟨0, fun i u _ _ => by simpa using hε.le⟩
    | add x y _ _ ihx ihy =>
      intro ε hε
      obtain ⟨k₁, h1⟩ := ihx _ (half_pos hε)
      obtain ⟨k₂, h2⟩ := ihy _ (half_pos hε)
      refine ⟨max k₁ k₂, fun i u hv hl => ?_⟩
      rw [map_add]
      linarith [abs_add_le (Tr.f (i :: u) x) (Tr.f (i :: u) y),
        h1 i u hv ((le_max_left _ _).trans hl), h2 i u hv ((le_max_right _ _).trans hl)]
    | smul c x _ ih =>
      intro ε hε
      obtain ⟨k, hk⟩ := ih (ε / (|c| + 1)) (by positivity)
      refine ⟨k, fun i u hv hl => ?_⟩
      rw [map_smul, smul_eq_mul, abs_mul]
      calc |c| * |Tr.f (i :: u) x| ≤ (|c| + 1) * (ε / (|c| + 1)) :=
            mul_le_mul (by linarith) (hk i u hv hl) (abs_nonneg _) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := h1 x hx _ (half_pos hε)
  refine ⟨k, fun i u hv hl => ?_⟩
  have h2 : |Tr.f (i :: u) (y - x)| ≤ ‖y - x‖ := by
    have := (Tr.f (i :: u)).le_opNorm (y - x)
    rwa [Tr.norm_f i u hv, one_mul] at this
  rw [← dist_eq_norm] at h2
  have h3 : Tr.f (i :: u) y = Tr.f (i :: u) (y - x) + Tr.f (i :: u) x := by rw [map_sub]; ring
  rw [h3]
  linarith [abs_add_le (Tr.f (i :: u) (y - x)) (Tr.f (i :: u) x), hk i u hv hl]

/-! ### The limit curve -/

/-- What the limit curve satisfies. -/
structure IsLimitCurve (γ : ℝ → X) : Prop where
  lip : LipschitzOnWith 1 γ (Icc 0 1)
  mem : MapsTo γ (Icc 0 1) K
  secant : ∀ v, IsNode Tr.deg v → γ (Tr.lft v) - γ (Tr.rgt v) ∈ Tr.Y
  gap : ∀ i u, IsNode Tr.deg (i :: u) →
    Tr.W (i :: u) - 5 * Tr.e (i :: u) ≤ Tr.f (i :: u) (γ (Tr.lft (i :: u)) - γ (Tr.rgt (i :: u)))

lemma exists_limitCurve (hw : IsCompact (toWeakSpace ℝ X '' K)) (hcv : Convex ℝ K) :
    ∃ γ, Tr.IsLimitCurve γ := by
  have h0 : ∀ N, ∃ g : ℝ → X, LipschitzOnWith (lipC (N + 1)) g (Icc 0 1) ∧ MapsTo g (Icc 0 1) K ∧
      ∀ w, IsNode Tr.deg w → w.length ≤ N + 1 →
        g (Tr.lft w) = Tr.U (N + 1) w ∧ g (Tr.rgt w) = Tr.V (N + 1) w := by
    intro N
    obtain ⟨g, h1, h2, h3⟩ := Tr.exists_curve_below hcv (Nat.le_add_left 1 N) (N + 1) [] trivial
      (by simp)
    rw [Tr.lft_root, Tr.rgt_root] at h1 h2
    exact ⟨g, h1, h2, fun w hw hl => by simpa using h3 w (by simpa using hw) (by simpa using hl)⟩
  choose g hg1 hg2 hg3 using h0
  let 𝒲 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒲 : (𝒲 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hlim : ∀ t, ∃ z, t ∈ Icc (0 : ℝ) 1 → z ∈ K ∧
      ∀ φ : StrongDual ℝ X, Tendsto (fun N => φ (g N t)) 𝒲 (𝓝 (φ z)) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, hz, h1⟩ := Tree.exists_weak_lim hw 𝒲 (fun N => g N t) fun N => hg2 N ht
      exact ⟨z, fun _ => ⟨hz, h1⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose γ hγ using hlim
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ : StrongDual ℝ X,
      Tendsto (fun N => φ (g N s - g N t)) 𝒲 (𝓝 (φ (γ s - γ t))) := by
    intro s hs t ht φ
    simp only [map_sub]
    exact ((hγ s hs).2 φ).sub ((hγ t ht).2 φ)
  have hlarge : ∀ k : ℕ, ∀ᶠ N in 𝒲, k ≤ N + 1 := fun k =>
    h𝒲 ((eventually_ge_atTop k).mono fun N hN => hN.trans (Nat.le_succ N))
  refine ⟨γ, ⟨LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_, fun t ht => (hγ t ht).1,
    fun v hv => ?_, fun i u hv => ?_⟩⟩
  · obtain ⟨φ, hφ, hφ'⟩ := exists_dual_vector'' ℝ (γ s - γ t)
    have h1 : Tendsto (fun N : ℕ => (lipC (N + 1) : ℝ) * dist s t) 𝒲 (𝓝 (((1 : NNReal) : ℝ) * dist s t)) := by
      refine Tendsto.mul_const _ (Tendsto.mono_left ?_ h𝒲)
      simp only [coe_lipC, NNReal.coe_one]
      have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 11)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 11)
      have h3 := h2.const_add 1
      rw [add_zero] at h3
      refine h3.congr fun N => ?_
      rw [one_div_pow]
    rw [dist_eq_norm, ← show φ (γ s - γ t) = ‖γ s - γ t‖ from hφ']
    refine le_of_tendsto_of_tendsto (hsub s hs t ht φ) h1 (Eventually.of_forall fun N => ?_)
    calc φ (g N s - g N t) ≤ ‖φ‖ * ‖g N s - g N t‖ := (le_abs_self _).trans (φ.le_opNorm _)
      _ ≤ 1 * ‖g N s - g N t‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ ≤ _ := by rw [one_mul, ← dist_eq_norm]; exact (hg1 N).dist_le_mul s hs t ht
  · by_contra hcon
    obtain ⟨φ, a, h1, h2⟩ := geometric_hahn_banach_closed_point Tr.Y.convex Tr.isClosed_Y hcon
    have h3 : ∀ y ∈ Tr.Y, φ y = 0 := by
      intro y hy
      by_contra hy0
      have h4 := h1 (((a + 1) / φ y) • y) (Submodule.smul_mem _ _ hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy0] at h4
      linarith
    have h4 : φ (γ (Tr.lft v) - γ (Tr.rgt v)) = 0 := by
      refine tendsto_nhds_unique (hsub _ (Tr.mem_unit hv).1 _ (Tr.mem_unit hv).2 φ)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hlarge v.length] with N hN
      rw [(hg3 N v hv hN).1, (hg3 N v hv hN).2]
      exact (h3 _ (Tr.sub_mem_Y ⟨N + 1, v, by lia, hv, hN, Or.inl rfl⟩
        ⟨N + 1, v, by lia, hv, hN, Or.inr rfl⟩)).symm
    have h5 := h1 0 (Submodule.zero_mem _)
    rw [map_zero] at h5
    rw [h4] at h2
    exact absurd h2 h5.not_gt
  · refine ge_of_tendsto (hsub _ (Tr.mem_unit hv).1 _ (Tr.mem_unit hv).2 (Tr.f (i :: u))) ?_
    filter_upwards [hlarge (i :: u).length] with N hN
    rw [(hg3 N _ hv hN).1, (hg3 N _ hv hN).2]
    exact Tr.gap (N + 1) i u (by lia) hv hN

/-! ### Almost every point -/

lemma exists_child {u : List ℕ} (hu : IsNode Tr.deg u) {t : ℝ} (ht : t ∈ Ioo (Tr.lft u) (Tr.rgt u))
    (hne : ∀ v, t ≠ Tr.lft v ∧ t ≠ Tr.rgt v) :
    ∃ i, IsNode Tr.deg (i :: u) ∧ t ∈ Ioo (Tr.lft (i :: u)) (Tr.rgt (i :: u)) := by
  classical
  have hd := Tr.deg_pos u hu
  have hex : ∃ i, i < Tr.deg u ∧ Tr.lft (i :: u) < t :=
    ⟨Tr.deg u - 1, by lia, by rw [Tr.lft_last]; exact ht.1⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨h1, hu⟩, h2, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, Tr.rgt_first hu]; exact ht.2
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by lia⟩
    have h3 : ¬ (j < Tr.deg u ∧ Tr.lft (j :: u) < t) := Nat.find_min hex (by lia)
    rw [hj] at h1 ⊢
    rw [Tr.rgt_succ ⟨h1, hu⟩]
    have h4 : t ≤ Tr.lft (j :: u) := not_lt.mp fun h => h3 ⟨by lia, h⟩
    exact lt_of_le_of_ne h4 (hne _).1

/-- The branch of nodes whose open intervals contain `t`. -/
lemma exists_branch {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hne : ∀ v, t ≠ Tr.lft v ∧ t ≠ Tr.rgt v) :
    ∃ v : ℕ → List ℕ, (∀ n, (v n).length = n) ∧ (∀ n, IsNode Tr.deg (v n)) ∧
      (∀ n, t ∈ Ioo (Tr.lft (v n)) (Tr.rgt (v n))) ∧ ∀ n, ∃ i, v (n + 1) = i :: v n := by
  let Good := {v : List ℕ // IsNode Tr.deg v ∧ t ∈ Ioo (Tr.lft v) (Tr.rgt v)}
  have hstep : ∀ v : Good, ∃ w : Good, ∃ i, w.1 = i :: v.1 := fun v => by
    obtain ⟨i, h1, h2⟩ := Tr.exists_child v.2.1 v.2.2 hne
    exact ⟨⟨i :: v.1, h1, h2⟩, i, rfl⟩
  choose next hnext using hstep
  let v : ℕ → Good := fun n => Nat.rec
    ⟨[], trivial, by rw [Tr.lft_root, Tr.rgt_root]; exact ht⟩ (fun _ w => next w) n
  refine ⟨fun n => (v n).1, fun n => ?_, fun n => (v n).2.1, fun n => (v n).2.2,
    fun n => hnext (v n)⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, hi⟩ := hnext (v n)
    show (next (v n)).1.length = n + 1
    rw [hi, List.length_cons, ih]

/-- Almost every point avoids all end points and lies in only finitely many intervals whose weight
is not much larger than the error. -/
lemma ae_good : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 ∧
    (∀ v, t ≠ Tr.lft v ∧ t ≠ Tr.rgt v) ∧
    {v | IsNode Tr.deg v ∧ Tr.W v ≤ 20 * Tr.e v ∧ t ∈ Icc (Tr.lft v) (Tr.rgt v)}.Finite := by
  classical
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ v, t ≠ Tr.lft v ∧ t ≠ Tr.rgt v := by
    rw [ae_all_iff]
    exact fun v => (Measure.ae_ne volume _).and (Measure.ae_ne volume _)
  let B : List ℕ → Set ℝ := fun v =>
    if IsNode Tr.deg v ∧ Tr.W v ≤ 20 * Tr.e v then Icc (Tr.lft v) (Tr.rgt v) else ∅
  have h2 : ∑' v, volume (B v) ≠ ⊤ := by
    have h3 : ∀ v, volume (B v) ≤ ENNReal.ofReal (20 * Tr.e v) := fun v => by
      by_cases h : IsNode Tr.deg v ∧ Tr.W v ≤ 20 * Tr.e v
      · simp only [B, ite_eq_left h, Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by rw [rgt]; linarith [h.2])
      · simp only [B, ite_eq_right h, measure_empty, zero_le]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
    exact (Tr.e_summable.mul_left 20).tsum_ofReal_ne_top
  have h3 := ae_finite_setOfPred_mem h2
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1, ae_restrict_of_ae h3]
    with t ht h4 h5
  refine ⟨⟨lt_of_le_of_ne ht.1 fun h => (h4 []).1 (by rw [Tr.lft_root, ← h]),
    lt_of_le_of_ne ht.2 fun h => (h4 []).2 (by rw [Tr.rgt_root, h])⟩, h4, h5.subset ?_⟩
  rintro v ⟨h6, h7, h8⟩
  show t ∈ B v
  simp only [B, ite_eq_left (And.intro h6 h7)]
  exact h8

/-- The contradiction at a good point. -/
lemma not_differentiable {γ : ℝ → X} (hγ : Tr.IsLimitCurve γ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ v, t ≠ Tr.lft v ∧ t ≠ Tr.rgt v)
    (hfin : {v | IsNode Tr.deg v ∧ Tr.W v ≤ 20 * Tr.e v ∧ t ∈ Icc (Tr.lft v) (Tr.rgt v)}.Finite) :
    ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  intro hdiff
  obtain ⟨v, hlen, hnode, hmem, hnext⟩ := Tr.exists_branch ht hne
  have hinj : Function.Injective v := fun m n h => by rw [← hlen m, ← hlen n, h]
  have he : Tendsto (fun n => Tr.e (v n)) atTop (𝓝 0) :=
    (Tr.e_summable.comp_injective hinj).tendsto_atTop_zero
  have hcons : ∀ n, 1 ≤ n → ∃ i u, v n = i :: u := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    obtain ⟨i, hi⟩ := hnext m
    exact ⟨i, _, hi⟩
  have hvanish : ∀ y ∈ Tr.Y, Tendsto (fun n => Tr.f (v n) y) atTop (𝓝 0) := by
    intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := Tr.vanish hy (half_pos hε)
    refine ⟨max k 1, fun n hn => ?_⟩
    obtain ⟨i, u, hiu⟩ := hcons n ((le_max_right _ _).trans hn)
    have h1 := hk i u (hiu ▸ hnode n) (by rw [← hiu, hlen]; exact (le_max_left _ _).trans hn)
    rw [Real.dist_eq, sub_zero, hiu]
    linarith
  have hfle : ∀ n, 1 ≤ n → ∀ y, |Tr.f (v n) y| ≤ ‖y‖ := by
    intro n hn y
    obtain ⟨i, u, hiu⟩ := hcons n hn
    have h1 := (Tr.f (v n)).le_opNorm y
    rwa [hiu, Tr.norm_f i u (hiu ▸ hnode n), one_mul, ← hiu] at h1
  have hgap : ∀ n, 1 ≤ n → Tr.W (v n) - 5 * Tr.e (v n) ≤
      Tr.f (v n) (γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) := by
    intro n hn
    obtain ⟨i, u, hiu⟩ := hcons n hn
    rw [hiu]
    exact hγ.gap i u (hiu ▸ hnode n)
  -- the weights tend to zero along the branch
  have hWeq : ∀ n, Tr.W (v n) = Tr.rgt (v n) - Tr.lft (v n) := fun n => by rw [rgt]; ring
  have hWpos : ∀ n, 0 < Tr.W (v n) := fun n => by rw [hWeq]; linarith [(hmem n).1, (hmem n).2]
  have hmono : Monotone fun n => Tr.lft (v n) := monotone_nat_of_le_succ fun n => by
    obtain ⟨i, hi⟩ := hnext n
    have h1 := hnode (n + 1)
    rw [hi] at h1 ⊢
    exact Tr.lft_le_child h1
  have hanti : Antitone fun n => Tr.rgt (v n) := antitone_nat_of_succ_le fun n => by
    obtain ⟨i, hi⟩ := hnext n
    have h1 := hnode (n + 1)
    rw [hi] at h1 ⊢
    exact Tr.child_le_rgt h1
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n => Tr.lft (v n)) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨t, by rintro _ ⟨n, rfl⟩; exact (hmem n).1.le⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, Tendsto (fun n => Tr.rgt (v n)) atTop (𝓝 r) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨t, by rintro _ ⟨n, rfl⟩; exact (hmem n).2.le⟩⟩
  have hlI : l ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).1)
  have hrI : r ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).2)
  have hγl : Tendsto (fun n => γ (Tr.lft (v n))) atTop (𝓝 (γ l)) :=
    (hγ.lip.continuousOn l hlI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hl, Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).1⟩)
  have hγr : Tendsto (fun n => γ (Tr.rgt (v n))) atTop (𝓝 (γ r)) :=
    (hγ.lip.continuousOn r hrI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hr, Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).2⟩)
  have hDY : γ l - γ r ∈ Tr.Y := Tr.isClosed_Y.mem_of_tendsto (hγl.sub hγr)
    (Eventually.of_forall fun n => hγ.secant _ (hnode n))
  have hW0 : Tendsto (fun n => Tr.W (v n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Tr.W (v n)) atTop (𝓝 (r - l)) := by
      simp only [hWeq]; exact hr.sub hl
    have h2 : Tendsto (fun n => Tr.f (v n) (γ l - γ r) +
        ‖(γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) - (γ l - γ r)‖ + 5 * Tr.e (v n)) atTop (𝓝 0) := by
      have h3 := (hγl.sub hγr).sub_const (γ l - γ r)
      rw [sub_self] at h3
      simpa using ((hvanish _ hDY).add h3.norm).add (he.const_mul 5)
    have h3 : r - l ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop 1).mono fun n hn => ?_)
      have h4 := hgap n hn
      have h5 := (le_abs_self _).trans
        (hfle n hn ((γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) - (γ l - γ r)))
      rw [map_sub] at h5
      show Tr.W (v n) ≤ _
      linarith
    have h4 : 0 ≤ r - l := ge_of_tendsto h1 (Eventually.of_forall fun n => (hWpos n).le)
    rwa [le_antisymm h3 h4] at h1
  -- the derivative
  obtain ⟨γ', hγ'⟩ : ∃ γ', HasDerivWithinAt γ γ' (Icc 0 1) t := ⟨_, hdiff.hasDerivWithinAt⟩
  have hl' : Tendsto (fun n => Tr.lft (v n)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - Tr.W (v n)) (h := fun _ => t)
      (by simpa using hW0.const_sub t) tendsto_const_nhds (fun n => ?_) fun n => (hmem n).1.le
    show t - Tr.W (v n) ≤ _
    rw [hWeq]; linarith [(hmem n).2]
  have hr' : Tendsto (fun n => Tr.rgt (v n)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => t) (h := fun n => t + Tr.W (v n))
      tendsto_const_nhds (by simpa using hW0.const_add t) (fun n => (hmem n).2.le) fun n => ?_
    show _ ≤ t + Tr.W (v n)
    rw [hWeq]; linarith [(hmem n).1]
  have happrox : ∀ ε > 0, ∀ᶠ n in atTop,
      ‖(γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) + Tr.W (v n) • γ'‖ ≤ ε * Tr.W (v n) := by
    intro ε hε
    have h1 := (hasDerivWithinAt_iff_isLittleO.mp hγ').def hε
    have h2 := (tendsto_nhdsWithin_iff.mpr
      ⟨hl', Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).1⟩).eventually h1
    have h3 := (tendsto_nhdsWithin_iff.mpr
      ⟨hr', Eventually.of_forall fun n => (Tr.mem_unit (hnode n)).2⟩).eventually h1
    filter_upwards [h2, h3] with n h4 h5
    have h6 : (γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) + Tr.W (v n) • γ' =
        (γ (Tr.lft (v n)) - γ t - (Tr.lft (v n) - t) • γ') -
          (γ (Tr.rgt (v n)) - γ t - (Tr.rgt (v n) - t) • γ') := by
      rw [hWeq, sub_smul, sub_smul, sub_smul]; abel
    rw [Real.norm_of_nonpos (by linarith [(hmem n).1])] at h4
    rw [Real.norm_of_nonneg (by linarith [(hmem n).2])] at h5
    rw [h6]
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    rw [hWeq]; ring
  have hγY : γ' ∈ Tr.Y := by
    have h1 : Tendsto (fun n => -((Tr.W (v n))⁻¹ • (γ (Tr.lft (v n)) - γ (Tr.rgt (v n))))) atTop
        (𝓝 γ') := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (happrox _ (half_pos hε))
      refine ⟨n₀, fun n hn => ?_⟩
      have h2 := hn₀ n hn
      have h3 : -((Tr.W (v n))⁻¹ • (γ (Tr.lft (v n)) - γ (Tr.rgt (v n)))) - γ' =
          -((Tr.W (v n))⁻¹ • ((γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) + Tr.W (v n) • γ')) := by
        rw [smul_add, inv_smul_smul₀ (hWpos n).ne']; abel
      rw [dist_eq_norm, h3, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (hWpos n).le,
        inv_mul_lt_iff₀ (hWpos n)]
      nlinarith [hWpos n]
    exact Tr.isClosed_Y.mem_of_tendsto h1 (Eventually.of_forall fun n =>
      Submodule.neg_mem _ (Submodule.smul_mem _ _ (hγ.secant _ (hnode n))))
  -- the contradiction
  have h1 : ∀ᶠ n in atTop, 20 * Tr.e (v n) < Tr.W (v n) := by
    have h2 : {n | v n ∈ {v | IsNode Tr.deg v ∧ Tr.W v ≤ 20 * Tr.e v ∧
        t ∈ Icc (Tr.lft v) (Tr.rgt v)}}.Finite := hfin.preimage hinj.injOn
    have h3 := h2.eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at h3
    filter_upwards [h3] with n hn
    exact not_le.mp fun h => hn ⟨hnode n, h, Ioo_subset_Icc_self (hmem n)⟩
  have h2 : ∀ᶠ n in atTop, |Tr.f (v n) γ'| < 1 / 4 := by
    have h3 := (hvanish γ' hγY).abs
    rw [abs_zero] at h3
    exact h3.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, h3, h4, h5, h6⟩ := (h1.and (h2.and ((happrox (1 / 4) (by norm_num)).and
    (eventually_ge_atTop 1)))).exists
  have h7 := hgap n h6
  have h8 := (le_abs_self _).trans (hfle n h6 ((γ (Tr.lft (v n)) - γ (Tr.rgt (v n))) + Tr.W (v n) • γ'))
  rw [map_add, map_smul, smul_eq_mul] at h8
  have h9 := neg_abs_le (Tr.f (v n) γ')
  have h10 := hWpos n
  nlinarith

end SwitchTree

/-- A switching tree in a weakly compact convex set `K` gives a `1`-Lipschitz curve in `K` that is
not norm-differentiable at almost every point of `[0,1]`. -/
theorem exists_curve_of_switchTree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hw : IsCompact (toWeakSpace ℝ X '' K)) (hcv : Convex ℝ K) (Tr : SwitchTree K) :
    ∃ γ : ℝ → X, LipschitzOnWith 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) K ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t := by
  obtain ⟨γ, hγ⟩ := Tr.exists_limitCurve hw hcv
  refine ⟨γ, hγ.lip, hγ.mem, ?_⟩
  filter_upwards [Tr.ae_good] with t ht
  exact Tr.not_differentiable hγ ht.1 ht.2.1 ht.2.2

end BruckLeftReversible
