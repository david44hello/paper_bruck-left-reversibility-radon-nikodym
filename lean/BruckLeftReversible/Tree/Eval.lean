-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Tree.Interface
public import BruckLeftReversible.Defs
import Mathlib.Tactic

/-!
# Outputs of a labelled tree

Appendix D.1 of the paper. A tree is given by the list of children of every node: their labels and
anchors, their weights and their functionals. `own n v` is the output of the untouched subtree of
`v`, cut `n` levels below `v`. `up b v n z` is the root output when the node `v` has the output `z`,
everything to the left of the path to `v` is untouched, and everything to the right is switched to
the values `b`.
-/

@[expose] public section

noncomputable section

namespace BruckLeftReversible

open Finset

/-- The children of one node: labels and anchors, weights, functionals. -/
structure Kids (S X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The pairs (label, anchor), from left to right. -/
  L : List (S × X)
  /-- The weights. -/
  a : ℕ → ℝ
  /-- The functionals. -/
  g : ℕ → StrongDual ℝ X

/-- A convex combination with weights `w`: the points `p h` left of `i`, the point `z` at `i`, and
the point `c` right of `i`. -/
def mix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (w : ℕ → ℝ) (d i : ℕ) (p : ℕ → X)
    (z c : X) : X :=
  ∑ h ∈ range i, w h • p h + w i • z + (∑ h ∈ Ico (i + 1) d, w h) • c

section Mix

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {w : ℕ → ℝ} {d i : ℕ}
  {p p' : ℕ → X} {z z' c A : X} {K : Set X}

lemma mix_eq (hi : i < d) (w : ℕ → ℝ) (p : ℕ → X) (z c : X) :
    mix w d i p z c = ∑ h ∈ range d, w h • (if h < i then p h else if h = i then z else c) := by
  rw [← sum_range_add_sum_Ico _ hi.le, sum_eq_sum_Ico_succ_bot hi, mix, sum_smul, add_assoc]
  congr 1
  · exact sum_congr rfl fun h hh => by simp [mem_range.mp hh]
  · congr 1
    · simp
    · refine sum_congr rfl fun h hh => ?_
      have := (mem_Ico.mp hh).1
      rw [ite_eq_right (by lia), ite_eq_right (by lia)]

lemma mix_mem (hK : Convex ℝ K) (hi : i < d) (hw : ∀ h < d, 0 ≤ w h)
    (hs : ∑ h ∈ range d, w h = 1) (hp : ∀ h < i, p h ∈ K) (hz : z ∈ K) (hc : c ∈ K) :
    mix w d i p z c ∈ K := by
  rw [mix_eq hi]
  refine hK.sum_mem (fun h hh => hw h (mem_range.mp hh)) hs fun h _ => ?_
  split_ifs with h1 h2
  exacts [hp h h1, hz, hc]

lemma norm_wsum_sub_le (hw : ∀ h < d, 0 ≤ w h) (q q' : ℕ → X) :
    ‖∑ h ∈ range d, w h • q h - ∑ h ∈ range d, w h • q' h‖ ≤ ∑ h ∈ range d, w h * ‖q h - q' h‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw h (mem_range.mp hh))]

/-- Changing the point at `i` moves the combination by at most its weight times the change. -/
lemma mix_sub_z (w : ℕ → ℝ) (p : ℕ → X) (z z' c : X) :
    mix w d i p z c - mix w d i p z' c = w i • (z - z') := by
  simp only [mix, smul_sub]; abel

lemma mix_sub_le (hi : i < d) (hw : ∀ h < d, 0 ≤ w h) (hs : ∑ h ∈ range d, w h = 1) {ε : ℝ}
    (hp : ∀ h < i, ‖p h - p' h‖ ≤ ε) (hz : ‖z - z'‖ ≤ ε) (hε : 0 ≤ ε) :
    ‖mix w d i p z c - mix w d i p' z' c‖ ≤ ε := by
  rw [mix_eq hi, mix_eq hi]
  refine (norm_wsum_sub_le hw _ _).trans ?_
  calc _ ≤ ∑ h ∈ range d, w h * ε := by
        refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_ (hw h (mem_range.mp hh))
        split_ifs with h1 h2
        exacts [hp h h1, hz, by simpa using hε]
    _ = ε := by rw [← sum_mul, hs, one_mul]

lemma mix_near (hi : i < d) (hw : ∀ h < d, 0 ≤ w h) (hs : ∑ h ∈ range d, w h = 1) {C ρ : ℝ}
    (hp : ∀ h < i, ‖p h - A‖ ≤ C) (hz : ‖z - A‖ ≤ ρ) (hc : ‖c - A‖ ≤ C) :
    ‖mix w d i p z c - A‖ ≤ w i * ρ + (1 - w i) * C := by
  have hA : A = ∑ h ∈ range d, w h • A := by rw [← sum_smul, hs, one_smul]
  have h1 : ∑ h ∈ range d, w h * (if h = i then ρ else C) = w i * ρ + (1 - w i) * C := by
    have h2 : ∀ h ∈ range d, w h * (if h = i then ρ else C) =
        w h * C + if h = i then w i * (ρ - C) else 0 := by
      intro h _
      split_ifs with h3
      · subst h3; ring
      · ring
    rw [sum_congr rfl h2, sum_add_distrib, ← sum_mul, hs, sum_ite_eq' (range d) i,
      ite_eq_left (mem_range.mpr hi)]
    ring
  rw [mix_eq hi, hA, ← h1]
  refine (norm_wsum_sub_le hw _ _).trans (sum_le_sum fun h hh => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hw h (mem_range.mp hh))
  rcases lt_trichotomy h i with h3 | h3 | h3
  · rw [ite_eq_left h3, ite_eq_right h3.ne]; exact hp h h3
  · rw [ite_eq_right (by lia), ite_eq_left h3, ite_eq_left h3]; exact hz
  · rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]; exact hc

end Mix

namespace Tree

variable {S X : Type*} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]

section Data

variable (T : S → X → X) (x₀ : X) (Q : List ℕ → Kids S X)

/-- The number of children. -/
def deg (u : List ℕ) : ℕ := (Q u).L.length

/-- The label of a node; the root has the label `1`. -/
def lab : List ℕ → S
  | [] => 1
  | i :: u => ((Q u).L.getD i (1, x₀)).1

/-- The anchor of a node; the root has the anchor `x₀`. -/
def anc : List ℕ → X
  | [] => x₀
  | i :: u => ((Q u).L.getD i (1, x₀)).2

/-- The weight of a node among its siblings. -/
def wt : List ℕ → ℝ
  | [] => 1
  | i :: u => (Q u).a i

/-- The functional of a node. -/
def fn : List ℕ → StrongDual ℝ X
  | [] => 0
  | i :: u => (Q u).g i

/-- The address of a node, a word over `S × ℕ_{>0}`. -/
def adr : List ℕ → List (S × ℕ+)
  | [] => []
  | i :: u => adr u ++ [(lab x₀ Q (i :: u), i.succPNat)]

/-- The product of the labels from the root down to the node. -/
def pr : List ℕ → S
  | [] => 1
  | i :: u => pr u * lab x₀ Q (i :: u)

/-- The output of the untouched subtree of `v`, cut `n` levels below `v`. -/
def own : ℕ → List ℕ → X
  | 0, v => T (lab x₀ Q v) (anc x₀ Q v)
  | n + 1, v => T (lab x₀ Q v) (∑ i ∈ range (deg Q v), wt Q (i :: v) • own n (i :: v))

/-- The root output when `v` has the output `z`, the subtrees to the left of the path to `v` are
untouched (cut `n` levels below the depth of `v`), and those to the right are switched. -/
def up (b : List (S × ℕ+) → X) : List ℕ → ℕ → X → X
  | [], _, z => z
  | i :: u, n, z => up b u (n + 1) (T (lab x₀ Q u)
      (mix (fun h => wt Q (h :: u)) (deg Q u) i (fun h => own T x₀ Q n (h :: u)) z (b (adr x₀ Q u))))

/-- The switched value that the node `v` puts out: the value of its parent. -/
def bpar (b : List (S × ℕ+) → X) : List ℕ → X
  | [] => b []
  | _ :: u => b (adr x₀ Q u)

/-- Left of the path to `v`, all outputs have distance at most `C` from the images of `A`. -/
def LNear (C : ℝ) : List ℕ → ℕ → X → Prop
  | [], _, _ => True
  | i :: u, n, A => (∀ h < i, ‖own T x₀ Q n (h :: u) - A‖ ≤ C) ∧
      LNear C u (n + 1) (T (lab x₀ Q u) A)

/-- Right of the path to `v`, the switched values have distance at most `C` from the images of
`A`. -/
def RNear (b : List (S × ℕ+) → X) (C : ℝ) : List ℕ → X → Prop
  | [], _ => True
  | _ :: u, A => ‖b (adr x₀ Q u) - A‖ ≤ C ∧ RNear b C u (T (lab x₀ Q u) A)

/-- The image at the root of an output `A` of the node `v`. -/
def img : List ℕ → X → X
  | [], A => A
  | _ :: u, A => img u (T (lab x₀ Q u) A)

/-- What the estimates need of a tree in `K`. -/
structure Valid (K : Set X) : Prop where
  anc_mem : ∀ v, IsNode (deg Q) v → anc x₀ Q v ∈ K
  deg_pos : ∀ u, IsNode (deg Q) u → 0 < deg Q u
  wt_nonneg : ∀ u, IsNode (deg Q) u → ∀ i < deg Q u, 0 ≤ wt Q (i :: u)
  wt_sum : ∀ u, IsNode (deg Q) u → ∑ i ∈ range (deg Q u), wt Q (i :: u) = 1

end Data

section Estimates

variable {K : Set X} {T : S → X → X} {x₀ : X} {Q : List ℕ → Kids S X} {b : List (S × ℕ+) → X}

lemma own_mem (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) :
    ∀ n v, IsNode (deg Q) v → own T x₀ Q n v ∈ K
  | 0, v, hv => (hT.1 _).1 (hQ.anc_mem v hv)
  | n + 1, v, hv => by
    refine (hT.1 _).1 (hK.sum_mem (fun i hi => hQ.wt_nonneg v hv i (mem_range.mp hi))
      (hQ.wt_sum v hv) fun i hi => ?_)
    exact own_mem hT hK hQ n (i :: v) ⟨mem_range.mp hi, hv⟩

lemma step_mem (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) {i : ℕ} {u : List ℕ}
    (hv : IsNode (deg Q) (i :: u)) (n : ℕ) {z c : X} (hz : z ∈ K) (hc : c ∈ K) :
    mix (fun h => wt Q (h :: u)) (deg Q u) i (fun h => own T x₀ Q n (h :: u)) z c ∈ K :=
  mix_mem hK hv.1 (hQ.wt_nonneg u hv.2) (hQ.wt_sum u hv.2)
    (fun _ hh => own_mem hT hK hQ n _ ⟨hh.trans hv.1, hv.2⟩) hz hc

lemma up_mem (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) (hb : ∀ w, b w ∈ K) :
    ∀ v n z, IsNode (deg Q) v → z ∈ K → up T x₀ Q b v n z ∈ K
  | [], _, _, _, hz => hz
  | _ :: u, n, _, hv, hz =>
    up_mem hT hK hQ hb u (n + 1) _ hv.2 ((hT.1 _).1 (step_mem hT hK hQ hv n hz (hb _)))

lemma pathWeight_nonneg (hQ : Valid x₀ Q K) :
    ∀ v, IsNode (deg Q) v → 0 ≤ pathWeight (wt Q) v
  | [], _ => zero_le_one
  | i :: u, hv => mul_nonneg (hQ.wt_nonneg u hv.2 i hv.1) (pathWeight_nonneg hQ u hv.2)

lemma wt_le_one (hQ : Valid x₀ Q K) {i : ℕ} {u : List ℕ} (hv : IsNode (deg Q) (i :: u)) :
    wt Q (i :: u) ≤ 1 := by
  rw [← hQ.wt_sum u hv.2]
  exact single_le_sum (f := fun i => wt Q (i :: u))
    (fun j hj => hQ.wt_nonneg u hv.2 j (mem_range.mp hj)) (mem_range.mpr hv.1)

lemma pathWeight_le_one (hQ : Valid x₀ Q K) :
    ∀ v, IsNode (deg Q) v → pathWeight (wt Q) v ≤ 1
  | [], _ => le_rfl
  | _ :: u, hv => (mul_le_of_le_one_left (pathWeight_nonneg hQ u hv.2) (wt_le_one hQ hv)).trans
      (pathWeight_le_one hQ u hv.2)

/-- The sensitivity bound: the root output changes by at most `W v` times the change at `v`. -/
lemma up_sub_le (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K)
    (hb : ∀ w, b w ∈ K) : ∀ v n z z', IsNode (deg Q) v → z ∈ K → z' ∈ K →
      ‖up T x₀ Q b v n z - up T x₀ Q b v n z'‖ ≤ pathWeight (wt Q) v * ‖z - z'‖
  | [], _, _, _, _, _, _ => by simp [up, pathWeight]
  | i :: u, n, z, z', hv, hz, hz' => by
    have h1 := step_mem hT hK hQ hv n hz (hb (adr x₀ Q u))
    have h2 := step_mem hT hK hQ hv n hz' (hb (adr x₀ Q u))
    refine (up_sub_le hT hK hQ hb u (n + 1) _ _ hv.2 ((hT.1 _).1 h1) ((hT.1 _).1 h2)).trans ?_
    have h3 := (hT.1 (lab x₀ Q u)).2 _ h1 _ h2
    rw [dist_eq_norm, dist_eq_norm, mix_sub_z, norm_smul,
      Real.norm_of_nonneg (hQ.wt_nonneg u hv.2 i hv.1)] at h3
    calc _ ≤ pathWeight (wt Q) u * (wt Q (i :: u) * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left h3 (pathWeight_nonneg hQ u hv.2)
      _ = _ := by rw [pathWeight]; ring

/-- The estimate of the output before the switch: it is close to the image of `A` at the root, up
to the weight of the path. -/
lemma up_near (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) (hb : ∀ w, b w ∈ K)
    {C : ℝ} : ∀ v n z A ρ, IsNode (deg Q) v → z ∈ K → A ∈ K → LNear T x₀ Q C v n A →
      RNear T x₀ Q b C v A → ‖z - A‖ ≤ ρ →
      ‖up T x₀ Q b v n z - img T x₀ Q v A‖ ≤
        pathWeight (wt Q) v * ρ + (1 - pathWeight (wt Q) v) * C
  | [], _, _, _, _, _, _, _, _, _, h => by simpa [up, img, pathWeight] using h
  | i :: u, n, z, A, ρ, hv, hz, hA, hl, hr, h => by
    have h1 := step_mem hT hK hQ hv n hz (hb (adr x₀ Q u))
    have h2 := (hT.1 (lab x₀ Q u)).2 _ h1 _ hA
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := h2.trans (mix_near hv.1 (hQ.wt_nonneg u hv.2) (hQ.wt_sum u hv.2) hl.1 h hr.1)
    refine (up_near hT hK hQ hb u (n + 1) _ _ _ hv.2 ((hT.1 _).1 h1) ((hT.1 _).1 hA) hl.2 hr.2
      h3).trans (le_of_eq ?_)
    rw [pathWeight]; ring

lemma img_eq (hT : IsNonexpRep K T) : ∀ i u q, ∀ x ∈ K,
    img T x₀ Q (i :: u) (T q x) = T (pr x₀ Q u * q) x
  | _, [], q, x, hx => by simp only [img, lab, pr]; rw [hT.2 _ _ x hx]
  | _, j :: u, q, x, hx => by
    have h : img T x₀ Q (j :: u) (T (lab x₀ Q (j :: u)) (T q x)) =
        T (pr x₀ Q (j :: u) * q) x := by
      rw [← hT.2 _ _ x hx, img_eq hT j u _ x hx, pr, mul_assoc]
    exact h

/-- Cutting `n` levels deeper changes nothing by more than the change at the depth of the first
cut. -/
lemma own_fuel (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) {n : ℕ} {ε : ℝ} :
    ∀ m v, IsNode (deg Q) v → (∀ w, IsNode (deg Q) w → w.length = v.length + m →
      ‖own T x₀ Q n w - own T x₀ Q 0 w‖ ≤ ε) → ‖own T x₀ Q (n + m) v - own T x₀ Q m v‖ ≤ ε
  | 0, v, hv, h => h v hv rfl
  | m + 1, v, hv, h => by
    have h1 : ∀ k, ∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q k (i :: v) ∈ K := fun k =>
      hK.sum_mem (fun i hi => hQ.wt_nonneg v hv i (mem_range.mp hi)) (hQ.wt_sum v hv)
        fun i hi => own_mem hT hK hQ k (i :: v) ⟨mem_range.mp hi, hv⟩
    have h2 := (hT.1 (lab x₀ Q v)).2 _ (h1 (n + m)) _ (h1 m)
    rw [dist_eq_norm, dist_eq_norm] at h2
    refine h2.trans ((norm_wsum_sub_le (hQ.wt_nonneg v hv) _ _).trans ?_)
    calc _ ≤ ∑ i ∈ range (deg Q v), wt Q (i :: v) * ε := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
            (hQ.wt_nonneg v hv i (mem_range.mp hi))
          exact own_fuel hT hK hQ m (i :: v) ⟨mem_range.mp hi, hv⟩ fun w hw hl =>
            h w hw (by simp only [List.length_cons] at hl; lia)
      _ = ε := by rw [← sum_mul, hQ.wt_sum v hv, one_mul]

lemma up_fuel (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) (hb : ∀ w, b w ∈ K)
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : ∀ v m z z', IsNode (deg Q) v → z ∈ K → z' ∈ K → ‖z - z'‖ ≤ ε →
      (∀ w, IsNode (deg Q) w → w.length = v.length + m →
        ‖own T x₀ Q n w - own T x₀ Q 0 w‖ ≤ ε) →
      ‖up T x₀ Q b v (n + m) z - up T x₀ Q b v m z'‖ ≤ ε
  | [], _, _, _, _, _, _, h, _ => h
  | i :: u, m, z, z', hv, hz, hz', h, hw => by
    have h1 := step_mem hT hK hQ hv (n + m) hz (hb (adr x₀ Q u))
    have h2 := step_mem hT hK hQ hv m hz' (hb (adr x₀ Q u))
    refine up_fuel hT hK hQ hb hε u (m + 1) _ _ hv.2 ((hT.1 _).1 h1) ((hT.1 _).1 h2) ?_
      fun w hw' hl => hw w hw' (by simp only [List.length_cons]; lia)
    have h3 := (hT.1 (lab x₀ Q u)).2 _ h1 _ h2
    rw [dist_eq_norm, dist_eq_norm] at h3
    refine h3.trans (mix_sub_le hv.1 (hQ.wt_nonneg u hv.2) (hQ.wt_sum u hv.2) (fun j hj => ?_) h hε)
    exact own_fuel hT hK hQ m (j :: u) ⟨hj.trans hv.1, hv.2⟩ hw

lemma lnear_fuel (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K)
    {n : ℕ} {ε C : ℝ} : ∀ v m A, IsNode (deg Q) v → LNear T x₀ Q C v m A →
      (∀ w, IsNode (deg Q) w → w.length = v.length + m →
        ‖own T x₀ Q n w - own T x₀ Q 0 w‖ ≤ ε) → LNear T x₀ Q (C + ε) v (n + m) A
  | [], _, _, _, _, _ => trivial
  | i :: u, m, A, hv, h, hw => by
    refine ⟨fun j hj => ?_, lnear_fuel hT hK hQ u (m + 1) _ hv.2 h.2
      fun w hw' hl => hw w hw' (by simp only [List.length_cons]; lia)⟩
    have h1 := own_fuel hT hK hQ m (j :: u) ⟨hj.trans hv.1, hv.2⟩ hw
    have h2 := norm_sub_le_norm_sub_add_norm_sub (own T x₀ Q (n + m) (j :: u))
      (own T x₀ Q m (j :: u)) A
    linarith [h.1 j hj]

lemma rnear_mono {C C' : ℝ} (hC : C ≤ C') : ∀ v A, RNear T x₀ Q b C v A → RNear T x₀ Q b C' v A
  | [], _, _ => trivial
  | _ :: u, _, h => ⟨h.1.trans hC, rnear_mono hC u _ h.2⟩

/-- The outputs of untouched subtrees stay close to the own outputs, if the tolerances at the
parents are small. -/
lemma own_close (hT : IsNonexpRep K T) (hK : Convex ℝ K) (hQ : Valid x₀ Q K) {η : ℕ → ℝ}
    (hη : ∀ k, η (k + 1) ≤ η k) (hη0 : ∀ k, 0 ≤ η k)
    (happ : ∀ u, IsNode (deg Q) u → ‖∑ i ∈ range (deg Q u), wt Q (i :: u) • own T x₀ Q 0 (i :: u) -
      anc x₀ Q u‖ ≤ (1 / 2) ^ (u.length + 1) * η u.length) :
    ∀ n v, IsNode (deg Q) v → ‖own T x₀ Q n v - own T x₀ Q 0 v‖ ≤ (1 / 2) ^ v.length * η v.length
  | 0, v, _ => by
    rw [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (hη0 v.length)
  | n + 1, v, hv => by
    have h1 : ∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q n (i :: v) ∈ K :=
      hK.sum_mem (fun i hi => hQ.wt_nonneg v hv i (mem_range.mp hi)) (hQ.wt_sum v hv)
        fun i hi => own_mem hT hK hQ n (i :: v) ⟨mem_range.mp hi, hv⟩
    have h2 := (hT.1 (lab x₀ Q v)).2 _ h1 _ (hQ.anc_mem v hv)
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 : ‖∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q n (i :: v) -
        ∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q 0 (i :: v)‖ ≤
        (1 / 2) ^ (v.length + 1) * η (v.length + 1) := by
      refine (norm_wsum_sub_le (hQ.wt_nonneg v hv) _ _).trans ?_
      calc _ ≤ ∑ i ∈ range (deg Q v), wt Q (i :: v) * ((1 / 2) ^ (v.length + 1) * η (v.length + 1)) := by
            refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
              (hQ.wt_nonneg v hv i (mem_range.mp hi))
            exact own_close hT hK hQ hη hη0 happ n (i :: v) ⟨mem_range.mp hi, hv⟩
        _ = _ := by rw [← sum_mul, hQ.wt_sum v hv, one_mul]
    have h4 := norm_sub_le_norm_sub_add_norm_sub
      (∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q n (i :: v))
      (∑ i ∈ range (deg Q v), wt Q (i :: v) • own T x₀ Q 0 (i :: v)) (anc x₀ Q v)
    have h5 : (1 / 2 : ℝ) ^ (v.length + 1) * η (v.length + 1) ≤
        (1 / 2) ^ (v.length + 1) * η v.length :=
      mul_le_mul_of_nonneg_left (hη _) (by positivity)
    have h6 := happ v hv
    have h7 : (1 / 2 : ℝ) ^ v.length * η v.length =
        (1 / 2) ^ (v.length + 1) * η v.length + (1 / 2) ^ (v.length + 1) * η v.length := by ring
    show ‖T (lab x₀ Q v) _ - T (lab x₀ Q v) _‖ ≤ _
    linarith

end Estimates

section Switching

variable {T : S → X → X} {x₀ : X} {Q : List ℕ → Kids S X} {b : List (S × ℕ+) → X} {K : Set X}

/-- The rightmost child is switched first. -/
lemma up_last (n : ℕ) (v : List ℕ) (hd : 0 < deg Q v) :
    up T x₀ Q b ((deg Q v - 1) :: v) n (own T x₀ Q n ((deg Q v - 1) :: v)) =
      up T x₀ Q b v (n + 1) (own T x₀ Q (n + 1) v) := by
  obtain ⟨d, hd'⟩ : ∃ d, deg Q v = d + 1 := ⟨deg Q v - 1, by lia⟩
  simp only [up, own, mix, hd', Nat.add_sub_cancel, Ico_self, sum_empty, zero_smul, add_zero,
    sum_range_succ]

/-- After the child `i + 1` comes the child `i`. -/
lemma up_succ (n : ℕ) (v : List ℕ) (i : ℕ) (hi : i + 1 < deg Q v) :
    up T x₀ Q b ((i + 1) :: v) n (b (adr x₀ Q v)) =
      up T x₀ Q b (i :: v) n (own T x₀ Q n (i :: v)) := by
  simp only [up, mix]
  congr 2
  rw [sum_range_succ, sum_eq_sum_Ico_succ_bot hi, add_smul]
  abel

/-- The leftmost child is switched last. -/
lemma up_first (n : ℕ) (v : List ℕ) (hd : 0 < deg Q v)
    (hs : ∑ i ∈ range (deg Q v), wt Q (i :: v) = 1) (hb : T (lab x₀ Q v) (b (adr x₀ Q v)) = bpar x₀ Q b v) :
    up T x₀ Q b (0 :: v) n (b (adr x₀ Q v)) = up T x₀ Q b v (n + 1) (bpar x₀ Q b v) := by
  simp only [up, mix, range_zero, sum_empty, zero_add]
  rw [← add_smul, ← hb]
  congr 2
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hd] at hs
  rw [show wt Q (0 :: v) + ∑ h ∈ Ico 1 (deg Q v), wt Q (h :: v) = 1 from hs, one_smul]

end Switching

end Tree

end BruckLeftReversible
