-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The right shift on the simplex of `ℓ¹(ℕ)`

Theorem 1.5(2), the shift clauses: the positive probability simplex of `ℓ¹(ℕ)` is nonempty,
closed, bounded and convex, and the right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` is a linear
isometry of `ℓ¹(ℕ)` that maps the simplex into itself without a fixed point there.
-/

open Set

namespace BruckLeftReversible

/-- `ℓ¹(ℕ)` over the reals. -/
local notation "L1" => lp (fun _ : ℕ => ℝ) 1

/-- The coordinates of a point of `ℓ¹(ℕ)` are absolutely summable. -/
private theorem l1_summable_norm (x : L1) : Summable fun n => ‖x n‖ := by
  simpa using (lp.memℓp x).summable (by norm_num)

private theorem l1_summable (x : L1) : Summable fun n => x n :=
  (l1_summable_norm x).of_norm

/-- The `ℓ¹` norm is the sum of the absolute values of the coordinates. -/
private theorem l1_norm_eq (x : L1) : ‖x‖ = ∑' n, ‖x n‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) x]
  simp

/-- A point of the simplex has norm `1`. -/
private theorem norm_of_mem_l1Simplex {x : L1} (hx : x ∈ l1Simplex) : ‖x‖ = 1 := by
  rw [l1_norm_eq, ← hx.2]
  exact tsum_congr fun n => Real.norm_of_nonneg (hx.1 n)

/-- The sum of the coordinates is `1`-Lipschitz on `ℓ¹(ℕ)`. -/
private theorem lipschitz_l1_tsum : LipschitzWith 1 (fun x : L1 => ∑' n, x n) := by
  refine LipschitzWith.mk_one fun x y => ?_
  have h := norm_tsum_le_tsum_norm (l1_summable_norm (x - y))
  rw [← l1_norm_eq] at h
  rw [Real.dist_eq, ← (l1_summable x).tsum_sub (l1_summable y), dist_eq_norm]
  simpa [Real.norm_eq_abs] using h

private theorem l1Simplex_nonempty : l1Simplex.Nonempty := by
  refine ⟨lp.single 1 0 1, fun k => ?_, ?_⟩
  · by_cases hk : k = 0
    · subst k
      simp
    · simp [Pi.single_eq_of_ne hk]
  · rw [tsum_eq_single 0]
    · exact lp.single_apply_self _ _ _
    · intro k hk
      exact lp.single_apply_ne _ _ _ hk

private theorem l1Simplex_isClosed : IsClosed l1Simplex := by
  have hcoord : IsClosed {x : L1 | ∀ n, 0 ≤ x n} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_le continuous_const (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).continuous
  exact hcoord.inter (isClosed_eq lipschitz_l1_tsum.continuous continuous_const)

private theorem l1Simplex_isBounded : Bornology.IsBounded l1Simplex :=
  (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨1, fun x hx => by simp [norm_of_mem_l1Simplex hx]⟩

private theorem l1Simplex_convex : Convex ℝ l1Simplex := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun n => ?_, ?_⟩
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 n)) (mul_nonneg hb (hy.1 n))
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [((l1_summable x).mul_left a).tsum_add ((l1_summable y).mul_left b), tsum_mul_left,
      tsum_mul_left, hx.2, hy.2, mul_one, mul_one, hab]

/-- The right shift of a sequence: `0` first, then the sequence. -/
private def shiftSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

private theorem memℓp_shiftSeq (x : L1) : Memℓp (shiftSeq x) 1 := by
  refine memℓp_gen ?_
  rw [← summable_nat_add_iff 1]
  simpa [shiftSeq] using l1_summable_norm x

/-- The right shift on `ℓ¹(ℕ)`, as a real-linear map. -/
private noncomputable def shiftL : L1 →ₗ[ℝ] L1 where
  toFun x := ⟨shiftSeq x, memℓp_shiftSeq x⟩
  map_add' x y := by
    refine lp.ext (funext fun n => ?_)
    change shiftSeq (⇑(x + y)) n = shiftSeq x n + shiftSeq y n
    cases n with
    | zero => simp [shiftSeq]
    | succ n => exact congrFun (lp.coeFn_add x y) n
  map_smul' c x := by
    refine lp.ext (funext fun n => ?_)
    change shiftSeq (⇑(c • x)) n = c * shiftSeq x n
    cases n with
    | zero => simp [shiftSeq]
    | succ n => exact congrFun (lp.coeFn_smul c x) n

private theorem shiftL_apply (x : L1) (n : ℕ) : shiftL x n = shiftSeq x n := rfl

private theorem norm_shiftL (x : L1) : ‖shiftL x‖ = ‖x‖ := by
  rw [l1_norm_eq, l1_norm_eq, (l1_summable_norm (shiftL x)).tsum_eq_zero_add]
  simp [shiftL_apply, shiftSeq]

private theorem shiftL_mapsTo : MapsTo shiftL l1Simplex l1Simplex := by
  intro x hx
  refine ⟨fun n => ?_, ?_⟩
  · cases n with
    | zero => simp [shiftL_apply, shiftSeq]
    | succ n => exact hx.1 n
  · rw [(l1_summable (shiftL x)).tsum_eq_zero_add]
    simpa [shiftL_apply, shiftSeq] using hx.2

/-- A fixed point of the shift vanishes at every coordinate, so it has mass `0`, not `1`. -/
private theorem shiftL_ne (x : L1) (hx : x ∈ l1Simplex) : shiftL x ≠ x := by
  intro h
  have hz : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero => rw [← h, shiftL_apply]; rfl
    | succ n ih => rw [← h, shiftL_apply]; exact ih
  have hsum := hx.2
  simp [hz] at hsum

public theorem thm_1_5_2_shift_proof :
    l1Simplex.Nonempty ∧ IsClosed l1Simplex ∧ Bornology.IsBounded l1Simplex ∧
      Convex ℝ l1Simplex ∧
      ∃ T : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1,
        (∀ x, T x 0 = 0) ∧ (∀ x n, T x (n + 1) = x n) ∧ Set.MapsTo T l1Simplex l1Simplex ∧
          Isometry T ∧ ∀ x ∈ l1Simplex, T x ≠ x :=
  ⟨l1Simplex_nonempty, l1Simplex_isClosed, l1Simplex_isBounded, l1Simplex_convex, shiftL,
    fun _ => rfl, fun _ _ => rfl, shiftL_mapsTo,
    AddMonoidHomClass.isometry_of_norm shiftL norm_shiftL, shiftL_ne⟩

end BruckLeftReversible
