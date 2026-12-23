-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-!
# A Lipschitz curve without a derivative

The construction in the proof of Proposition B.1(2) of the paper. Two small changes make it shorter:
every point of `A` is almost a plain average (with repetitions) of far points of `A`, so all
intervals of one level have the same length `1/Q`; and every level has its own centre `b k ∈ C`, so
the curve is `∑ 2⁻ᵏ⁻¹ (b k + 2ᵏ⁺¹ D k)`.
-/

public section

noncomputable section

namespace BruckLeftReversible

open MeasureTheory Set Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Nowhere

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Step functions on a uniform grid -/

/-- The length of `[0,1] ∩ (-∞, z]`. -/
def cl (z : ℝ) : ℝ := max 0 (min z 1)

lemma cl_nonneg (z : ℝ) : 0 ≤ cl z := le_max_left _ _

lemma cl_le_one (z : ℝ) : cl z ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma cl_mono : Monotone cl := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

lemma cl_of_nonpos {z : ℝ} (h : z ≤ 0) : cl z = 0 := by
  rw [cl, min_eq_left (h.trans zero_le_one), max_eq_left h]

lemma cl_of_one_le {z : ℝ} (h : 1 ≤ z) : cl z = 1 := by
  rw [cl, min_eq_right h, max_eq_right zero_le_one]

lemma sum_cl (z : ℝ) (R : ℕ) : ∑ i ∈ range R, cl (z - i) = max 0 (min z R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih, cl]
    push_cast
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rcases le_total z 0 with h1 | h1
    · rw [min_eq_left (h1.trans hR), max_eq_left h1, min_eq_left (by linarith : z - R ≤ 1),
        max_eq_left (by linarith : z - R ≤ 0), min_eq_left (by linarith : z ≤ R + 1), max_eq_left h1,
        add_zero]
    · rcases le_total z R with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, min_eq_left (by linarith : z - R ≤ 1),
          max_eq_left (by linarith : z - R ≤ 0), min_eq_left (by linarith : z ≤ R + 1),
          max_eq_right h1, add_zero]
      · rw [min_eq_right h2, max_eq_right hR]
        rcases le_total z (R + 1) with h3 | h3
        · rw [min_eq_left (by linarith : z - R ≤ 1), max_eq_right (by linarith : 0 ≤ z - R),
            min_eq_left h3, max_eq_right h1]
          ring
        · rw [min_eq_right (by linarith : 1 ≤ z - R), min_eq_right h3, max_eq_right zero_le_one,
            max_eq_right (by linarith)]

lemma sum_mul_block {E : Type*} [AddCommMonoid E] (f : ℕ → E) (m N : ℕ) :
    ∑ p ∈ range (m * N), f p = ∑ β ∈ range m, ∑ i ∈ range N, f (β * N + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The integral from `0` to `s` of the step function with the value `M p` on `[p, p+1)`, `p < Q`. -/
def stp (Q : ℕ) (M : ℕ → X) (s : ℝ) : X := ∑ p ∈ range Q, cl (s - p) • M p

lemma stp_nat {Q n : ℕ} (h : n ≤ Q) (M : ℕ → X) : stp Q M n = ∑ p ∈ range n, M p := by
  rw [stp, ← sum_subset (range_subset_range.mpr h)]
  · refine sum_congr rfl fun p hp => ?_
    have h1 : (p : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hp
    rw [cl_of_one_le (by linarith), one_smul]
  · intro p _ hp
    have h1 : (n : ℝ) ≤ p := by exact_mod_cast not_lt.mp fun h => hp (mem_range.mpr h)
    rw [cl_of_nonpos (by linarith), zero_smul]

lemma stp_lip {Q : ℕ} {M : ℕ → X} {B : ℝ} (hM : ∀ p < Q, ‖M p‖ ≤ B) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ Q) : ‖stp Q M t - stp Q M s‖ ≤ B * (t - s) := by
  have h1 : ∀ z : ℝ, 0 ≤ z → z ≤ Q → ∑ p ∈ range Q, cl (z - p) = z := fun z h0 h1 => by
    rw [sum_cl, min_eq_left h1, max_eq_right h0]
  rw [stp, stp, ← sum_sub_distrib]
  calc _ ≤ ∑ p ∈ range Q, (cl (t - p) - cl (s - p)) * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have h2 : cl (s - p) ≤ cl (t - p) := cl_mono (by linarith)
        rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h2)]
        exact mul_le_mul_of_nonneg_left (hM p (mem_range.mp hp)) (sub_nonneg.mpr h2)
    _ = _ := by
        rw [← sum_mul, sum_sub_distrib, h1 t (hs.trans hst) ht, h1 s hs (hst.trans ht)]
        ring

/-- The same step function on a finer grid. -/
lemma stp_refine (Q : ℕ) {R : ℕ} (hR : 0 < R) (M : ℕ → X) (s : ℝ) :
    stp (Q * R) (fun p => M (p / R)) (s * R) = (R : ℝ) • stp Q M s := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [stp, sum_mul_block, stp, smul_sum]
  refine sum_congr rfl fun β _ => ?_
  have h1 : ∀ i ∈ range R, cl (s * R - ((β * R + i : ℕ) : ℝ)) • M ((β * R + i) / R) =
      cl ((s - β) * R - i) • M β := by
    intro i hi
    rw [mul_comm β R, Nat.mul_add_div hR, Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    congr 2
    push_cast
    ring
  rw [sum_congr rfl h1, ← sum_smul, sum_cl, smul_smul]
  congr 1
  rw [cl, mul_max_of_nonneg _ _ hR'.le, mul_zero, mul_min_of_nonneg _ _ hR'.le, mul_one, mul_comm]

lemma stp_add (Q : ℕ) (M u : ℕ → X) (s : ℝ) :
    stp Q (fun p => M p + u p) s = stp Q M s + stp Q u s := by
  simp only [stp, smul_add, sum_add_distrib]

lemma stp_congr {Q : ℕ} {M M' : ℕ → X} (h : ∀ p < Q, M p = M' p) (s : ℝ) :
    stp Q M s = stp Q M' s :=
  sum_congr rfl fun p hp => by rw [h p (mem_range.mp hp)]

/-! ### Plain averages -/

/-- The sums of `N` points of `S`. -/
def Sums (S : Set X) (N : ℕ) : Set X := {v | ∃ y : ℕ → X, (∀ i, y i ∈ S) ∧ v = ∑ i ∈ range N, y i}

lemma Sums.add {S : Set X} {N M : ℕ} {v w : X} (hv : v ∈ Sums S N) (hw : w ∈ Sums S M) :
    v + w ∈ Sums S (N + M) := by
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨y', hy', rfl⟩ := hw
  refine ⟨fun i => if i < N then y i else y' (i - N), fun i => ?_, ?_⟩
  · dsimp only; split_ifs
    exacts [hy i, hy' _]
  · rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm
    · exact sum_congr rfl fun i _ => by simp

lemma Sums.nsmul {S : Set X} (hS : S.Nonempty) {N : ℕ} {v : X} (hv : v ∈ Sums S N) :
    ∀ m : ℕ, (m : ℝ) • v ∈ Sums S (m * N)
  | 0 => by
    obtain ⟨a, ha⟩ := hS
    exact ⟨fun _ => a, fun _ => ha, by simp⟩
  | m + 1 => by
    have h1 := Sums.add (Sums.nsmul hS hv m) hv
    rw [Nat.succ_mul]
    push_cast
    rwa [add_smul, one_smul]

/-- Every point of the closed convex hull is a limit of plain averages. -/
lemma exists_average {S : Set X} {x : X} (hx : x ∈ closure (convexHull ℝ S)) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (y : ℕ → X), 0 < N ∧ (∀ i, y i ∈ S) ∧ ‖(N : ℝ)⁻¹ • ∑ i ∈ range N, y i - x‖ ≤ η := by
  have hS : S.Nonempty := convexHull_nonempty_iff.mp (closure_nonempty_iff.mp ⟨x, hx⟩)
  let U : Set X := {z | ∃ N : ℕ, 0 < N ∧ (N : ℝ) • z ∈ Sums S N}
  have hconv : Convex ℝ (closure U) := by
    have h1 : ∀ z ∈ U, ∀ z' ∈ U, ∀ θ ∈ Icc (0 : ℝ) 1, θ • z + (1 - θ) • z' ∈ closure U := by
      rintro z ⟨N, hN, hz⟩ z' ⟨N', hN', hz'⟩
      have h2 : Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
        have h3 := Rat.denseRange_cast (𝕜 := ℝ)
        have h4 : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) :=
          Dense.open_subset_closure_inter h3 isOpen_Ioo
        rw [← closure_Ioo zero_ne_one]
        refine closure_minimal (h4.trans (closure_mono ?_)) isClosed_closure
        exact Set.inter_subset_inter_left _ subset_closure
      have h5 : ∀ θ ∈ Icc (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ), θ • z + (1 - θ) • z' ∈ closure U := by
        rintro _ ⟨⟨h6, h7⟩, q, rfl⟩
        refine subset_closure ?_
        have h8 : 0 ≤ q := by exact_mod_cast h6
        have h9 : q ≤ 1 := by exact_mod_cast h7
        obtain ⟨p, hp⟩ : ∃ p : ℕ, q.num = p := ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_nonneg.mpr h8)).symm⟩
        have hpd : p ≤ q.den := by
          have := Rat.num_le_denom_iff.mpr h9
          rw [hp] at this
          exact_mod_cast this
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpd
        have hq : (q : ℝ) = p / (q.den : ℝ) := by
          rw [Rat.cast_def, hp]; simp
        have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
        refine ⟨q.den * (N * N'), Nat.mul_pos q.den_pos (Nat.mul_pos hN hN'), ?_⟩
        have h10 := Sums.add (Sums.nsmul hS hz (p * N')) (Sums.nsmul hS hz' (r * N))
        have h11 : p * N' * N + r * N * N' = q.den * (N * N') := by rw [hr]; ring
        rw [h11] at h10
        convert h10 using 1
        have hrd : (r : ℝ) = q.den - p := by rw [hr]; push_cast; ring
        rw [hq, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2
        · push_cast; field_simp
        · push_cast; rw [hrd]; field_simp
      intro θ hθ
      have h6 : Continuous fun θ : ℝ => θ • z + (1 - θ) • z' := by fun_prop
      exact closure_minimal h5 (isClosed_closure.preimage h6) (h2 hθ)
    intro z hz z' hz' a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have h2 : Continuous (Function.uncurry fun z z' : X => a • z + (1 - a) • z') := by fun_prop
    have h3 := map_mem_closure₂ h2 hz hz' (fun z hz z' hz' => h1 z hz z' hz' a ⟨ha, by linarith⟩)
    rwa [closure_closure] at h3
  have h1 : S ⊆ closure U := fun a ha => subset_closure ⟨1, one_pos, fun _ => a, fun _ => ha, by simp⟩
  have h2 : closure (convexHull ℝ S) ⊆ closure U :=
    closure_minimal (convexHull_min h1 hconv) isClosed_closure
  obtain ⟨z, ⟨N, hN, y, hy, hz⟩, hxz⟩ := Metric.mem_closure_iff.mp (h2 hx) η hη
  refine ⟨N, y, hN, hy, ?_⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← hz, inv_smul_smul₀ hN', ← dist_eq_norm, dist_comm]
  exact hxz.le

/-! ### One refinement -/

variable {C A : Set X} {δ : ℝ}

/-- The span of the differences. -/
def dspan (C : Set X) : Submodule ℝ X := Submodule.span ℝ {z | ∃ c ∈ C, ∃ c' ∈ C, z = c - c'}

/-- Step 1: a point of `A` and a small number give a periodic sequence of steps with mean zero to
points of `A`. -/
lemma exists_steps (hAZ : A ⊆ closure (dspan C : Set X))
    (hA : ∀ x ∈ A, x ∈ closure (convexHull ℝ (A \ Metric.closedBall x (4 * δ)))) {x : X}
    (hx : x ∈ A) {η : ℝ} (hη : 0 < η) (hηδ : 3 * η ≤ 2 * δ) :
    ∃ (N : ℕ) (y u : ℕ → X), 0 < N ∧ (∀ i, y i ∈ A ∧ u i ∈ dspan C ∧ 2 * δ ≤ ‖u i‖ ∧
      ‖x + u i - y i‖ ≤ 3 * η) ∧ ∀ m, ∑ i ∈ range (m * N), u i = 0 := by
  obtain ⟨N, y, hN, hy, hmean⟩ := exists_average (hA x hx) hη
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set μ := (N : ℝ)⁻¹ • ∑ i ∈ range N, y i
  have hcl : ∀ v ∈ closure (dspan C : Set X), v ∈ (dspan C).topologicalClosure := fun v hv => hv
  have hv : ∀ i, y i - μ ∈ closure (dspan C : Set X) := fun i =>
    Submodule.sub_mem _ (hcl _ (hAZ (hy i).1))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => hcl _ (hAZ (hy j).1)))
  have he : ∀ i, ∃ e ∈ dspan C, ‖(y i - μ) - e‖ ≤ η := fun i => by
    obtain ⟨e, he, h⟩ := Metric.mem_closure_iff.mp (hv i) η hη
    exact ⟨e, he, by rw [← dist_eq_norm]; exact h.le⟩
  choose e he1 he2 using he
  let ν := (N : ℝ)⁻¹ • ∑ i ∈ range N, e i
  have hvsum : ∑ i ∈ range N, (y i - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hN', sub_self]
  have hν : ‖ν‖ ≤ η := by
    have h1 : ν = -((N : ℝ)⁻¹ • ∑ i ∈ range N, ((y i - μ) - e i)) := by
      rw [sum_sub_distrib, hvsum, zero_sub, smul_neg, neg_neg]
    rw [h1, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_le_iff₀ hN0]
    calc _ ≤ ∑ i ∈ range N, η := (norm_sum_le _ _).trans (sum_le_sum fun i _ => he2 i)
      _ = N * η := by rw [sum_const, card_range, nsmul_eq_mul]
  have hclose : ∀ i, ‖x + (e i - ν) - y i‖ ≤ 3 * η := fun i => by
    have h1 : x + (e i - ν) - y i = -((y i - μ) - e i) - ν - (μ - x) := by abel
    rw [h1]
    have h2 := norm_sub_le (-((y i - μ) - e i) - ν) (μ - x)
    have h3 := norm_sub_le (-((y i - μ) - e i)) ν
    rw [norm_neg] at h3
    linarith [he2 i]
  refine ⟨N, fun i => y (i % N), fun i => e (i % N) - ν, hN, fun i => ⟨(hy _).1, ?_, ?_, hclose _⟩,
    fun m => ?_⟩
  · exact Submodule.sub_mem _ (he1 _) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => he1 j))
  · have h1 : 4 * δ < ‖y (i % N) - x‖ := by
      have := (hy (i % N)).2
      rw [Metric.mem_closedBall, not_le, dist_eq_norm] at this
      exact this
    have h2 : y (i % N) - x = (e (i % N) - ν) - (x + (e (i % N) - ν) - y (i % N)) := by abel
    rw [h2] at h1
    have h3 := norm_sub_le (e (i % N) - ν) (x + (e (i % N) - ν) - y (i % N))
    linarith [hclose (i % N)]
  · rw [sum_mul_block]
    refine sum_eq_zero fun β _ => ?_
    have h1 : ∀ i ∈ range N, e ((β * N + i) % N) - ν = e i - ν := fun i hi => by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ hN', sub_self]

/-- Step 2: room inside `C` for finitely many directions. -/
lemma exists_room (hne : C.Nonempty) (hcv : Convex ℝ C) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (v : ι → X) (hv : ∀ i ∈ I, v i ∈ dspan C) :
    ∃ b, ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ι → ℝ, (∀ i ∈ I, |s i| ≤ ρ) → b + ∑ i ∈ I, s i • v i ∈ C := by
  have hhalf : ∀ {a b : X}, a ∈ C → b ∈ C → (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ C := fun ha hb =>
    hcv ha hb (by norm_num) (by norm_num) (by norm_num)
  have h1 : ∀ w ∈ dspan C, ∃ b, ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, |s| ≤ ρ → b + s • w ∈ C := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, c', hc', rfl⟩ := hw
      refine ⟨(1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c', 1 / 2, by norm_num, fun s hs => ?_⟩
      have h2 := abs_le.mp hs
      convert hcv hc hc' (show 0 ≤ 1 / 2 + s by linarith [h2.1]) (show 0 ≤ 1 / 2 - s by linarith [h2.2])
        (by ring) using 1
      rw [add_smul, sub_smul, smul_sub]
      abel
    | zero =>
      obtain ⟨c, hc⟩ := hne
      exact ⟨c, 1, one_pos, fun s _ => by simpa using hc⟩
    | add w w' _ _ ih ih' =>
      obtain ⟨b, ρ, hρ, h2⟩ := ih
      obtain ⟨b', ρ', hρ', h3⟩ := ih'
      refine ⟨(1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b', min ρ ρ' / 2, by positivity, fun s hs => ?_⟩
      have h4 : |2 * s| ≤ min ρ ρ' := by rw [abs_mul, abs_two]; linarith
      convert hhalf (h2 (2 * s) (h4.trans (min_le_left _ _))) (h3 (2 * s) (h4.trans (min_le_right _ _)))
        using 1
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
      ring_nf
      abel
    | smul a w _ ih =>
      obtain ⟨b, ρ, hρ, h2⟩ := ih
      refine ⟨b, ρ / (|a| + 1), by positivity, fun s hs => ?_⟩
      rw [smul_smul]
      refine h2 _ ?_
      rw [abs_mul]
      calc |s| * |a| ≤ ρ / (|a| + 1) * (|a| + 1) :=
            mul_le_mul hs (by linarith) (abs_nonneg _) (by positivity)
        _ = ρ := div_mul_cancel₀ _ (by positivity)
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, 1, one_pos, fun _ _ => by simpa using hc⟩
  | insert i I hi ih =>
    obtain ⟨b, ρ, hρ, h2⟩ := ih fun j hj => hv j (mem_insert_of_mem hj)
    obtain ⟨b', ρ', hρ', h3⟩ := h1 (v i) (hv i (mem_insert_self i I))
    refine ⟨(1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b', min ρ ρ' / 2, by positivity, fun s hs => ?_⟩
    have h4 : ∀ j ∈ insert i I, |2 * s j| ≤ min ρ ρ' := fun j hj => by
      rw [abs_mul, abs_two]; linarith [hs j hj]
    convert hhalf (h2 (fun j => 2 * s j) fun j hj =>
      (h4 j (mem_insert_of_mem hj)).trans (min_le_left _ _))
      (h3 (2 * s i) ((h4 i (mem_insert_self i I)).trans (min_le_right _ _))) using 1
    rw [sum_insert hi, smul_add, smul_add, smul_sum]
    simp only [smul_smul]
    ring_nf
    abel

/-- Steps 1, 2 and 4 for one level: a grid of `Q` intervals with points `x j ∈ A` is refined to a
grid of `Q * R` intervals. -/
lemma exists_level (hne : C.Nonempty) (hcv : Convex ℝ C) (hAZ : A ⊆ closure (dspan C : Set X))
    (hδ : 0 < δ) (hA : ∀ x ∈ A, x ∈ closure (convexHull ℝ (A \ Metric.closedBall x (4 * δ))))
    {Q : ℕ} (hQ : 0 < Q) (x : ℕ → X) (hx : ∀ j, x j ∈ A) {η : ℝ} (hη : 0 < η)
    (hηδ : 3 * η ≤ 2 * δ) {c : ℝ} (hc : 0 < c) :
    ∃ (R : ℕ) (y u : ℕ → X) (b : X), 2 ≤ R ∧ (∀ p, y p ∈ A) ∧
      (∀ p, 2 * δ ≤ ‖u p‖ ∧ ‖x (p / R) + u p - y p‖ ≤ 3 * η) ∧
      (∀ j ≤ Q, ∑ p ∈ range (j * R), u p = 0) ∧
      ∀ s : ℝ, b + c • ((Q * R : ℕ) : ℝ)⁻¹ • stp (Q * R) u s ∈ C := by
  choose N y u hN h1 h2 using fun j => exists_steps hAZ hA (hx j) hη hηδ
  -- a common period
  let P := ∏ j ∈ range Q, N j
  have hP : 0 < P := prod_pos fun j _ => hN j
  have hPj : ∀ j < Q, ∑ i ∈ range P, u j i = 0 := fun j hj => by
    obtain ⟨m, hm⟩ := dvd_prod_of_mem N (mem_range.mpr hj)
    have h3 : P = m * N j := by rw [mul_comm]; exact hm
    rw [h3]
    exact h2 j m
  obtain ⟨b, ρ, hρ, hroom⟩ := exists_room hne hcv (range Q ×ˢ range P) (fun q => u q.1 q.2)
    fun q _ => (h1 q.1 q.2).2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (c / ρ))
  have hn2 : 2 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hnρ : c / n ≤ ρ := by
    have h3 : c / ρ < n := (le_max_right _ _).trans_lt hn
    rw [div_lt_iff₀ hρ] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  let U : ℕ → X := fun p => u (p / (n * P)) (p % P)
  -- the blocks of length `P`
  have hblock : ∀ β i, i < P → U (β * P + i) = u (β / n) i := fun β i hi => by
    have h3 : (β * P + i) / (n * P) = β / n := by
      rw [mul_comm n P, ← Nat.div_div_eq_div_mul, mul_comm β P, Nat.mul_add_div hP,
        Nat.div_eq_of_lt hi, add_zero]
    simp only [U]
    rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  have hR : 2 ≤ n * P := (Nat.le_of_lt hn2).trans (Nat.le_mul_of_pos_right n hP)
  refine ⟨n * P, fun p => y (p / (n * P)) (p % P), U, b, hR, fun p => (h1 _ _).1,
    fun p => ⟨(h1 _ _).2.2.1, (h1 _ _).2.2.2⟩, fun j hj => ?_, fun s => ?_⟩
  · rw [← mul_assoc, sum_mul_block]
    refine sum_eq_zero fun β hβ => ?_
    rw [sum_congr rfl fun i hi => hblock β i (mem_range.mp hi)]
    refine hPj _ ?_
    have h3 : β < j * n := mem_range.mp hβ
    exact (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h3)).trans_le hj
  · -- only one block contributes
    have h3 : stp (Q * (n * P)) U s =
        ∑ β ∈ range (Q * n), ∑ i ∈ range P, cl (s - (β * P + i : ℕ)) • u (β / n) i := by
      rw [stp, ← mul_assoc, sum_mul_block]
      exact sum_congr rfl fun β _ => sum_congr rfl fun i hi => by rw [hblock β i (mem_range.mp hi)]
    have hzero : ∀ β < Q * n, ¬ (((β * P : ℕ) : ℝ) < s ∧ s < ((β * P + P : ℕ) : ℝ)) →
        ∑ i ∈ range P, cl (s - (β * P + i : ℕ)) • u (β / n) i = 0 := by
      intro β hβ hcon
      by_cases h4 : ((β * P : ℕ) : ℝ) < s
      · have h5 : ((β * P + P : ℕ) : ℝ) ≤ s := not_lt.mp fun h => hcon ⟨h4, h⟩
        have h6 : ∀ i ∈ range P, cl (s - (β * P + i : ℕ)) • u (β / n) i = u (β / n) i := by
          intro i hi
          have h7 : ((β * P + i : ℕ) : ℝ) + 1 ≤ ((β * P + P : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_lt_add_left (mem_range.mp hi) _
          rw [cl_of_one_le (by linarith), one_smul]
        rw [sum_congr rfl h6]
        exact hPj _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hβ))
      · refine sum_eq_zero fun i _ => ?_
        have h7 : ((β * P : ℕ) : ℝ) ≤ ((β * P + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
        rw [cl_of_nonpos (by linarith [not_lt.mp h4]), zero_smul]
    have hb : b ∈ C := by simpa using hroom 0 fun _ _ => by simpa using hρ.le
    by_cases hex : ∃ β < Q * n, ((β * P : ℕ) : ℝ) < s ∧ s < ((β * P + P : ℕ) : ℝ)
    · obtain ⟨β, hβ, h4, h5⟩ := hex
      have h6 : stp (Q * (n * P)) U s =
          ∑ i ∈ range P, cl (s - (β * P + i : ℕ)) • u (β / n) i := by
        rw [h3]
        refine sum_eq_single β (fun β' hβ' hne' => hzero β' (mem_range.mp hβ') ?_)
          fun h => absurd (mem_range.mpr hβ) h
        rintro ⟨h7, h8⟩
        have h9 : β' * P < β * P + P := by exact_mod_cast h7.trans h5
        have h10 : β * P < β' * P + P := by exact_mod_cast h4.trans h8
        rw [← Nat.succ_mul] at h9 h10
        have h11 := Nat.lt_of_mul_lt_mul_right h9
        have h12 := Nat.lt_of_mul_lt_mul_right h10
        lia
      let j := β / n
      have hj : j < Q := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hβ)
      have hQR : (0 : ℝ) < ((Q * (n * P) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hQ (Nat.mul_pos (by lia) hP)
      have h7 := hroom (fun q => if q.1 = j then
          c * ((Q * (n * P) : ℕ) : ℝ)⁻¹ * cl (s - (β * P + q.2 : ℕ)) else 0) (by
        intro q _
        split_ifs
        · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hQR.le)) (cl_nonneg _))]
          calc _ ≤ c * ((Q * (n * P) : ℕ) : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (cl_le_one _)
                (mul_nonneg hc.le (inv_nonneg.mpr hQR.le))
            _ ≤ c / n := by
                rw [mul_one, ← div_eq_mul_inv]
                refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
                have h8 : n ≤ Q * (n * P) := (Nat.le_mul_of_pos_right n hP).trans
                  (Nat.le_mul_of_pos_left _ hQ)
                exact_mod_cast h8
            _ ≤ ρ := hnρ
        · simpa using hρ.le)
      convert h7 using 2
      rw [h6, sum_product, sum_eq_single j (fun j' _ hne' => by simp [hne'])
        fun h => absurd (mem_range.mpr hj) h, smul_sum, smul_sum]
      exact sum_congr rfl fun i _ => by simp [j, smul_smul, mul_assoc]
    · have h4 : stp (Q * (n * P)) U s = 0 := by
        rw [h3]
        exact sum_eq_zero fun β hβ => hzero β (mem_range.mp hβ) fun h => hex ⟨β, mem_range.mp hβ, h⟩
      rw [h4, smul_zero, smul_zero, add_zero]
      exact hb

/-! ### All levels -/

/-- A grid of `Q` intervals with points `x j ∈ A` and slopes `M j` that are close to `x j - x₀`. -/
structure Level (A : Set X) (x₀ : X) (δ : ℝ) (k : ℕ) where
  Q : ℕ
  x : ℕ → X
  M : ℕ → X
  Q_ge : 2 ^ k ≤ Q
  x_mem : ∀ j, x j ∈ A
  close : ∀ j < Q, ‖M j - (x j - x₀)‖ ≤ δ * (1 - (1 / 2) ^ k)

/-- The next level, its centre, its refinement number and its steps. -/
structure Next (C : Set X) {x₀ : X} {k : ℕ} (l : Level A x₀ δ k) (l' : Level A x₀ δ (k + 1))
    (R : ℕ) (u : ℕ → X) (b : X) : Prop where
  R_ge : 2 ≤ R
  Q_eq : l'.Q = l.Q * R
  M_eq : ∀ p < l'.Q, l'.M p = l.M (p / R) + u p
  step : ∀ p, 2 * δ ≤ ‖u p‖
  sum_zero : ∀ j ≤ l.Q, ∑ p ∈ range (j * R), u p = 0
  mem : ∀ s : ℝ, b + (2 : ℝ) ^ (k + 1) • (l'.Q : ℝ)⁻¹ • stp l'.Q u s ∈ C

lemma exists_next (hne : C.Nonempty) (hcv : Convex ℝ C) (hAZ : A ⊆ closure (dspan C : Set X))
    (hδ : 0 < δ) (hA : ∀ x ∈ A, x ∈ closure (convexHull ℝ (A \ Metric.closedBall x (4 * δ))))
    {x₀ : X} {k : ℕ} (l : Level A x₀ δ k) :
    ∃ (l' : Level A x₀ δ (k + 1)) (R : ℕ) (u : ℕ → X) (b : X), Next C l l' R u b := by
  have hQ : 0 < l.Q := (pow_pos two_pos k).trans_le l.Q_ge
  have hη : 0 < δ * (1 / 2) ^ (k + 1) / 3 := by positivity
  have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨R, y, u, b, h1, h2, h3, h4, h5⟩ := exists_level hne hcv hAZ hδ hA hQ l.x l.x_mem hη
    (by nlinarith) (c := (2 : ℝ) ^ (k + 1)) (by positivity)
  refine ⟨⟨l.Q * R, y, fun p => l.M (p / R) + u p, ?_, h2, fun p hp' => ?_⟩, R, u, b,
    ⟨h1, rfl, fun _ _ => rfl, fun p => (h3 p).1, h4, h5⟩⟩
  · rw [pow_succ]; exact Nat.mul_le_mul l.Q_ge h1
  · have h6 := l.close (p / R) (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hp'))
    have h7 := (h3 p).2
    have h8 : l.M (p / R) + u p - (y p - x₀) =
        (l.M (p / R) - (l.x (p / R) - x₀)) + (l.x (p / R) + u p - y p) := by abel
    rw [h8]
    refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_))
    ring

/-- An infinite convex combination with the weights `2⁻ᵏ⁻¹` stays in a closed convex set. -/
lemma tsum_mem {C : Set X} (hcl : IsClosed C) (hcv : Convex ℝ C) {z : ℕ → X}
    (hz : ∀ k, z k ∈ C) {S : X} (hS : HasSum (fun k => (1 / 2 : ℝ) ^ (k + 1) • z k) S) : S ∈ C := by
  have h1 : ∀ n (z : ℕ → X), (∀ k, z k ∈ C) → ∀ c ∈ C,
      ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) • z k + (1 / 2 : ℝ) ^ n • c ∈ C := by
    intro n
    induction n with
    | zero => intro z _ c hc; simpa using hc
    | succ n ih =>
      intro z hz c hc
      have h2 := hcv (ih (fun k => z (k + 1)) (fun k => hz _) c hc) (hz 0)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      convert h2 using 1
      rw [sum_range_succ', smul_add, smul_sum, smul_smul, ← pow_succ', zero_add, pow_one]
      simp only [smul_smul, ← pow_succ']
      abel
  have h2 : Tendsto (fun n => ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) • z k + (1 / 2 : ℝ) ^ n • z 0)
      atTop (𝓝 (S + (0 : ℝ) • z 0)) :=
    hS.tendsto_sum_nat.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).smul_const _)
  rw [zero_smul, add_zero] at h2
  exact hcl.mem_of_tendsto h2 (Eventually.of_forall fun n => h1 n z hz _ (hz 0))

end Nowhere

open Nowhere

/-- Let `C` be a nonempty bounded closed convex subset of a Banach space, let `Z₀` be the closed
linear span of the differences `c - c'` (`c, c' ∈ C`), and let `A ⊆ Z₀` be a nonempty bounded set
such that every `x ∈ A` lies in the closed convex hull of the points of `A` at distance more than
`4δ` from `x`. Then some Lipschitz curve in `C` is norm-differentiable at no point of `[0,1)`. -/
theorem exists_nowhere_differentiable_curve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (C : Set X) (hne : C.Nonempty) (hb : Bornology.IsBounded C)
    (hcl : IsClosed C) (hcv : Convex ℝ C) (A : Set X) (hAne : A.Nonempty)
    (hAb : Bornology.IsBounded A)
    (hAZ : A ⊆ closure (Submodule.span ℝ {z | ∃ c ∈ C, ∃ c' ∈ C, z = c - c'} : Set X))
    (δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ x ∈ A, x ∈ closure (convexHull ℝ (A \ Metric.closedBall x (4 * δ)))) :
    ∃ γ : ℝ → X, (∃ L, LipschitzOnWith L γ (Set.Icc 0 1)) ∧ MapsTo γ (Set.Icc 0 1) C ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t := by
  obtain ⟨x₀, hx₀⟩ := hAne
  obtain ⟨B₀, hB₀⟩ := hb.exists_norm_le
  obtain ⟨B₁, hB₁⟩ := hAb.exists_norm_le
  -- the levels
  let l₀ : Level A x₀ δ 0 := ⟨1, fun _ => x₀, fun _ => 0, by simp, fun _ => hx₀, by simp⟩
  choose next R u b hnext using fun k (l : Level A x₀ δ k) => exists_next hne hcv hAZ hδ hA l
  let l : ∀ k, Level A x₀ δ k := fun k => Nat.rec l₀ (fun k l => next k l) k
  have hl : ∀ k, Next C (l k) (l (k + 1)) (R k (l k)) (u k (l k)) (b k (l k)) := fun k => hnext k _
  let Q : ℕ → ℕ := fun k => (l k).Q
  let M : ℕ → ℕ → X := fun k => (l k).M
  let r : ℕ → ℕ := fun k => R k (l k)
  let v : ℕ → ℕ → X := fun k => u k (l k)
  have hQpos : ∀ k, 0 < Q k := fun k => (pow_pos two_pos k).trans_le (l k).Q_ge
  have hQpos' : ∀ k, (0 : ℝ) < Q k := fun k => by exact_mod_cast hQpos k
  have hrpos : ∀ k, 0 < r k := fun k => two_pos.trans_le (hl k).R_ge
  have hQsucc : ∀ k, Q (k + 1) = Q k * r k := fun k => (hl k).Q_eq
  -- the curves of the levels
  let D : ℕ → ℝ → X := fun k t => (Q (k + 1) : ℝ)⁻¹ • stp (Q (k + 1)) (v k) (Q (k + 1) * t)
  let z : ℕ → ℝ → X := fun k t => b k (l k) + (2 : ℝ) ^ (k + 1) • D k t
  have hz : ∀ k t, z k t ∈ C := fun k t => (hl k).mem _
  have hsum : ∀ t, Summable fun k => (1 / 2 : ℝ) ^ (k + 1) • z k t := fun t => by
    refine Summable.of_norm_bounded (g := fun k => (1 / 2 : ℝ) ^ (k + 1) * B₀) ?_ fun k => ?_
    · exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num)
        (by norm_num))).mul_right _
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB₀ _ (hz k t)) (by positivity)
  let γ : ℝ → X := fun t => ∑' k, (1 / 2 : ℝ) ^ (k + 1) • z k t
  have hγC : ∀ t, γ t ∈ C := fun t => tsum_mem hcl hcv (fun k => hz k t) (hsum t).hasSum
  have hdiff : ∀ s t, HasSum (fun k => D k t - D k s) (γ t - γ s) := fun s t => by
    have h0 : (fun k => (1 / 2 : ℝ) ^ (k + 1) • z k t - (1 / 2 : ℝ) ^ (k + 1) • z k s) =
        fun k => D k t - D k s := funext fun k => by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      show (1 / 2 : ℝ) ^ (k + 1) • (b k (l k) + (2 : ℝ) ^ (k + 1) • D k t) -
        (1 / 2 : ℝ) ^ (k + 1) • (b k (l k) + (2 : ℝ) ^ (k + 1) • D k s) = D k t - D k s
      rw [← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul, h1, one_smul]
    rw [← h0]
    exact (hsum t).hasSum.sub (hsum s).hasSum
  have hpartial : ∀ n t, ∑ k ∈ range n, D k t = (Q n : ℝ)⁻¹ • stp (Q n) (M n) (Q n * t) := by
    intro n t
    induction n with
    | zero => simp [stp, M, l, l₀]
    | succ n ih =>
      have h1 : stp (Q (n + 1)) (M (n + 1)) (Q (n + 1) * t) =
          (r n : ℝ) • stp (Q n) (M n) (Q n * t) + stp (Q (n + 1)) (v n) (Q (n + 1) * t) := by
        rw [stp_congr (M' := fun p => M n (p / r n) + v n p) (hl n).M_eq, stp_add]
        have h0 : (Q (n + 1) : ℝ) * t = Q n * t * r n := by rw [hQsucc n]; push_cast; ring
        congr 1
        rw [h0, ← stp_refine (Q n) (hrpos n)]
        exact congrArg (fun q => stp q (fun p => M n (p / r n)) (Q n * t * r n)) (hQsucc n)
      have h2 : (Q (n + 1) : ℝ)⁻¹ * r n = (Q n : ℝ)⁻¹ := by
        have h3 : (r n : ℝ) ≠ 0 := by exact_mod_cast (hrpos n).ne'
        rw [hQsucc n]; push_cast
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ h3, mul_one]
      rw [sum_range_succ, ih, h1, smul_add, smul_smul, h2]
  -- the slopes are bounded
  let B := δ + (B₁ + B₁)
  have hMB : ∀ n, ∀ p < Q n, ‖M n p‖ ≤ B := by
    intro n p hp
    have h1 := (l n).close p hp
    have h2 : M n p = ((l n).M p - ((l n).x p - x₀)) + ((l n).x p - x₀) := by
      show (l n).M p = _
      abel
    have h3 : δ * (1 - (1 / 2) ^ n) ≤ δ := by
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      nlinarith
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add (h1.trans h3) ((norm_sub_le _ _).trans
      (add_le_add (hB₁ _ ((l n).x_mem p)) (hB₁ _ hx₀))))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hMB 0 0 (hQpos 0))
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ‖γ t - γ s‖ ≤ B * (t - s) := by
    intro s hs t ht hst
    refine le_of_tendsto (hdiff s t).tendsto_sum_nat.norm (Eventually.of_forall fun n => ?_)
    rw [sum_sub_distrib, hpartial, hpartial, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg (hQpos' n).le, inv_mul_le_iff₀ (hQpos' n)]
    refine (stp_lip (hMB n) (mul_nonneg (hQpos' n).le hs.1)
      (mul_le_mul_of_nonneg_left hst (hQpos' n).le) ?_).trans (le_of_eq (by ring))
    exact mul_le_of_le_one_right (hQpos' n).le ht.2
  -- the later curves vanish on the grid
  have hdvd : ∀ n k, n ≤ k → Q n ∣ Q k := fun n k h => by
    induction h with
    | refl => exact dvd_rfl
    | step _ ih => exact ih.trans ⟨_, hQsucc _⟩
  have hvanish : ∀ n k, n ≤ k → ∀ i ≤ Q n, D k (i / Q n) = 0 := by
    intro n k hnk i hi
    obtain ⟨m, hm⟩ := hdvd n k hnk
    have hQn := (hQpos' n).ne'
    have h1 : (Q (k + 1) : ℝ) * (i / Q n) = ((i * m * r k : ℕ) : ℝ) := by
      rw [hQsucc k, hm]; push_cast; field_simp
    have h2 : i * m ≤ Q k := by rw [hm]; exact Nat.mul_le_mul_right m hi
    show (Q (k + 1) : ℝ)⁻¹ • stp (Q (k + 1)) (v k) (Q (k + 1) * (i / Q n)) = 0
    rw [h1, stp_nat (by rw [hQsucc k]; exact Nat.mul_le_mul_right _ h2),
      (hl k).sum_zero _ h2, smul_zero]
  have hsecant : ∀ n, ∀ j < Q n, γ ((j + 1 : ℕ) / Q n) - γ (j / Q n) = (Q n : ℝ)⁻¹ • M n j := by
    intro n j hj
    have h1 : HasSum (fun k => D k ((j + 1 : ℕ) / Q n) - D k (j / Q n))
        (∑ k ∈ range n, (D k ((j + 1 : ℕ) / Q n) - D k (j / Q n))) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        have h2 : n ≤ k := not_lt.mp fun h => hk (mem_range.mpr h)
        rw [hvanish n k h2 _ hj, hvanish n k h2 _ hj.le, sub_zero]
    rw [(hdiff _ _).unique h1, sum_sub_distrib, hpartial, hpartial, ← smul_sub]
    have hQn := (hQpos' n).ne'
    rw [mul_div_cancel₀ _ hQn, mul_div_cancel₀ _ hQn, stp_nat hj, stp_nat hj.le, sum_range_succ,
      add_sub_cancel_left]
  refine ⟨γ, ⟨⟨B, hB0⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩, fun t _ => hγC t,
    fun t ht hd => ?_⟩
  · rw [dist_eq_norm, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlip s hs t ht h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlip t ht s hs h
  · -- no derivative
    obtain ⟨γ', hγ'⟩ : ∃ γ', HasDerivWithinAt γ γ' (Set.Icc 0 1) t := ⟨_, hd.hasDerivWithinAt⟩
    let j : ℕ → ℕ := fun n => ⌊(Q n : ℝ) * t⌋₊
    have hj1 : ∀ n, (j n : ℝ) ≤ Q n * t := fun n => Nat.floor_le (mul_nonneg (hQpos' n).le ht.1)
    have hj2 : ∀ n, (Q n : ℝ) * t < j n + 1 := fun n => Nat.lt_floor_add_one _
    have hjQ : ∀ n, j n < Q n := fun n => by
      have h1 : (j n : ℝ) < Q n := (hj1 n).trans_lt (mul_lt_of_lt_one_right (hQpos' n) ht.2)
      exact_mod_cast h1
    have hinv : Tendsto (fun n => (Q n : ℝ)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (inv_pos.mpr (hQpos' n)).le) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rw [one_div, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (l n).Q_ge
    have hla : ∀ n, (j n : ℝ) / Q n ≤ t := fun n => (div_le_iff₀ (hQpos' n)).mpr (by linarith [hj1 n])
    have hrb : ∀ n, t < ((j n + 1 : ℕ) : ℝ) / Q n := fun n => (lt_div_iff₀ (hQpos' n)).mpr (by
      push_cast; linarith [hj2 n])
    have hgap : ∀ n, ((j n + 1 : ℕ) : ℝ) / Q n = (j n : ℝ) / Q n + (Q n : ℝ)⁻¹ := fun n => by
      push_cast; rw [add_div, one_div]
    have hlI : ∀ n, (j n : ℝ) / Q n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, (hla n).trans ht.2.le⟩
    have hrI : ∀ n, ((j n + 1 : ℕ) : ℝ) / Q n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, (div_le_one (hQpos' n)).mpr (by exact_mod_cast hjQ n)⟩
    have hlt : Tendsto (fun n => (j n : ℝ) / Q n) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - (Q n : ℝ)⁻¹)
        (h := fun _ => t) (by simpa using hinv.const_sub t) tendsto_const_nhds (fun n => ?_) hla
      show t - (Q n : ℝ)⁻¹ ≤ _
      linarith [hrb n, hgap n]
    have hrt : Tendsto (fun n => ((j n + 1 : ℕ) : ℝ) / Q n) atTop (𝓝 t) := by
      simp only [hgap]
      simpa using hlt.add hinv
    have hslope : ∀ᶠ n in atTop, ‖M n (j n) - γ'‖ ≤ δ / 2 := by
      have h1 := (hasDerivWithinAt_iff_isLittleO.mp hγ').def (half_pos hδ)
      have h2 := (tendsto_nhdsWithin_iff.mpr ⟨hlt, Eventually.of_forall hlI⟩).eventually h1
      have h3 := (tendsto_nhdsWithin_iff.mpr ⟨hrt, Eventually.of_forall hrI⟩).eventually h1
      filter_upwards [h2, h3] with n h4 h5
      have h6 := hsecant n (j n) (hjQ n)
      set a := (j n : ℝ) / Q n
      set c := ((j n + 1 : ℕ) : ℝ) / Q n
      have h7 : (Q n : ℝ)⁻¹ • (M n (j n) - γ') =
          (γ c - γ t - (c - t) • γ') - (γ a - γ t - (a - t) • γ') := by
        rw [smul_sub, ← h6, show (Q n : ℝ)⁻¹ = (c - t) - (a - t) by linarith [hgap n], sub_smul]
        abel
      rw [Real.norm_of_nonpos (by linarith [hla n])] at h4
      rw [Real.norm_of_nonneg (by linarith [hrb n])] at h5
      have h8 : ‖(Q n : ℝ)⁻¹ • (M n (j n) - γ')‖ ≤ δ / 2 * (Q n : ℝ)⁻¹ := by
        rw [h7]
        refine (norm_sub_le _ _).trans ((add_le_add h5 h4).trans (le_of_eq ?_))
        rw [show (Q n : ℝ)⁻¹ = (c - t) - (a - t) by linarith [hgap n]]
        ring
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hQpos' n).le, mul_comm] at h8
      exact le_of_mul_le_mul_right h8 (inv_pos.mpr (hQpos' n))
    obtain ⟨n, h1, h2⟩ := (hslope.and ((tendsto_add_atTop_nat 1).eventually hslope)).exists
    have h3 : j (n + 1) / r n = j n := by
      show ⌊(Q (n + 1) : ℝ) * t⌋₊ / r n = ⌊(Q n : ℝ) * t⌋₊
      rw [← Nat.floor_div_natCast, hQsucc n]
      congr 1
      have h4 : (r n : ℝ) ≠ 0 := by exact_mod_cast (hrpos n).ne'
      push_cast
      field_simp
    have h4 := (hl n).M_eq (j (n + 1)) (hjQ (n + 1))
    have h5 : v n (j (n + 1)) = (M (n + 1) (j (n + 1)) - γ') - (M n (j n) - γ') := by
      have h6 : M (n + 1) (j (n + 1)) = M n (j (n + 1) / r n) + v n (j (n + 1)) := h4
      rw [h6, h3]; abel
    have h6 : 2 * δ ≤ ‖v n (j (n + 1))‖ := (hl n).step _
    rw [h5] at h6
    have h7 := norm_sub_le (M (n + 1) (j (n + 1)) - γ') (M n (j n) - γ')
    linarith

end BruckLeftReversible
