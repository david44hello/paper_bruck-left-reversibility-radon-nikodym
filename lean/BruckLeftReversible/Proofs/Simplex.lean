-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Failure of weak compactness of the positive probability simplex

A weak cluster point of the standard unit vectors would vanish at every coordinate.
-/

public section
open Set Filter
namespace BruckLeftReversible

/-- A weakly compact simplex would contain a point of mass both zero and one. -/
theorem thm_1_5_2_not_weakly_compact_proof :
    ¬ IsCompact (toWeakSpace ℝ (lp (fun _ : ℕ => ℝ) 1) '' l1Simplex) := by
  intro h
  let E := lp (fun _ : ℕ => ℝ) 1
  let e : ℕ → E := fun n => lp.single 1 n 1
  have he : ∀ n, e n ∈ l1Simplex := by
    intro n
    constructor
    · intro k
      by_cases hk : k = n
      · subst k
        simp [e]
      · simp [e, Pi.single_eq_of_ne hk]
    · rw [tsum_eq_single n]
      · exact lp.single_apply_self _ _ _
      · intro k hk
        exact lp.single_apply_ne _ _ _ hk
  let u : ℕ → WeakSpace ℝ E := fun n => toWeakSpace ℝ E (e n)
  obtain ⟨_, ⟨x, hx, rfl⟩, hc⟩ := h.exists_mapClusterPt (f := atTop) (u := u)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => ⟨_, he n, rfl⟩)))
  have hz : ∀ i, x i = 0 := by
    intro i
    let f : E →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i
    have hf : Continuous (fun y : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm y)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ E).flip f
    have hs := isClosed_eq hf (continuous_const (y := (0 : ℝ)))
    apply hs.mem_of_mapClusterPt hc
    filter_upwards [eventually_gt_atTop i] with n hn
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n 1 hn.ne
  have hm := hx.2
  simp [hz] at hm

end BruckLeftReversible
