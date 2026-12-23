-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
public import Mathlib.Analysis.Normed.Module.Bases
import BruckLeftReversible.Proofs.Scalars
import Mathlib.Tactic

/-!
# Spaces with an unconditional basis and without a copy of `c₀`

Appendix A.2 of the paper: such a space is linearly homeomorphic to a separable dual space, the
dual of the span of its coordinate functionals. If the basis is not boundedly complete, blocks over
disjoint finite sets of indices span a copy of `c₀`.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set Filter Topology

section Basis

universe u v w

variable {𝕜 : Type v} {X : Type u} {β : Type w} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis β 𝕜 X)

private theorem proj_tendsto (x : X) : Tendsto (fun A : Finset β => b.proj A x) atTop (𝓝 x) := by
  have h := GeneralSchauderBasis.tendsto_proj b x
  rwa [SummationFilter.unconditional_filter] at h

include b in
/-- A space with a countable unconditional basis is separable. -/
private theorem separable_of_basis [Countable β] : TopologicalSpace.SeparableSpace X := by
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (range b)
  have hS : TopologicalSpace.IsSeparable (closure (S : Set X)) :=
    ((countable_range b).isSeparable.span (R := 𝕜)).closure
  refine TopologicalSpace.isSeparable_univ_iff.mp (hS.mono fun x _ => ?_)
  refine isClosed_closure.mem_of_tendsto (proj_tendsto b x)
    (Eventually.of_forall fun A => subset_closure ?_)
  rw [b.proj_apply]
  exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem coord_sum (a : β → 𝕜) (A : Finset β) (j : β) [Decidable (j ∈ A)] :
    b.coord j (∑ i ∈ A, a i • b i) = if j ∈ A then a j else 0 := by
  classical
  simp [map_sum, b.ortho, Pi.single_apply]

private theorem proj_sum_self (a : β → 𝕜) (A : Finset β) :
    b.proj A (∑ i ∈ A, a i • b i) = ∑ i ∈ A, a i • b i := by
  classical
  rw [b.proj_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [coord_sum, ite_eq_left hi]

private theorem proj_sum_disjoint (a : β → 𝕜) {A B : Finset β} (h : Disjoint A B) :
    b.proj A (∑ i ∈ B, a i • b i) = 0 := by
  classical
  rw [b.proj_apply]
  exact Finset.sum_eq_zero fun i hi => by
    rw [coord_sum, ite_eq_right (Finset.disjoint_left.mp h hi), zero_smul]

variable {C : ℝ} (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C)
include hC

private theorem proj_le (A : Finset β) (x : X) : ‖b.proj A x‖ ≤ C * ‖x‖ :=
  (b.proj A).le_of_opNorm_le (hC A) x

/-- One of the two real parts of the terms of an expansion: their absolute values have a sum of at
most `2 C ‖x‖`, for a functional of norm at most one. -/
private theorem sum_abs_part_le (r : 𝕜 →+ ℝ) (hr : ∀ z, |r z| ≤ ‖z‖) (f : StrongDual 𝕜 X)
    (hf : ‖f‖ ≤ 1) (A : Finset β) (x : X) :
    ∑ i ∈ A, |r (f (b.coord i x • b i))| ≤ 2 * C * ‖x‖ := by
  classical
  have h (B : Finset β) : |∑ i ∈ B, r (f (b.coord i x • b i))| ≤ C * ‖x‖ := by
    rw [← map_sum, ← map_sum, ← b.proj_apply]
    refine (hr _).trans ((f.le_of_opNorm_le hf _).trans ?_)
    rw [one_mul]
    exact proj_le b hC B x
  rw [← Finset.sum_filter_add_sum_filter_not A fun i => 0 ≤ r (f (b.coord i x • b i))]
  have h1 : ∑ i ∈ A with 0 ≤ r (f (b.coord i x • b i)), |r (f (b.coord i x • b i))| =
      ∑ i ∈ A with 0 ≤ r (f (b.coord i x • b i)), r (f (b.coord i x • b i)) :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
  have h2 : ∑ i ∈ A with ¬ 0 ≤ r (f (b.coord i x • b i)), |r (f (b.coord i x • b i))| =
      -∑ i ∈ A with ¬ 0 ≤ r (f (b.coord i x • b i)), r (f (b.coord i x • b i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)
  rw [h1, h2]
  have h3 := (le_abs_self _).trans (h {i ∈ A | 0 ≤ r (f (b.coord i x • b i))})
  have h4 := (neg_le_abs _).trans (h {i ∈ A | ¬ 0 ≤ r (f (b.coord i x • b i))})
  linarith

private theorem sum_norm_le (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (A : Finset β) (x : X) :
    ∑ i ∈ A, ‖f (b.coord i x • b i)‖ ≤ 4 * C * ‖x‖ := by
  have h1 := sum_abs_part_le b hC RCLike.re RCLike.abs_re_le_norm f hf A x
  have h2 := sum_abs_part_le b hC RCLike.im RCLike.abs_im_le_norm f hf A x
  refine (Finset.sum_le_sum fun i _ => norm_le_abs_re_add_abs_im _).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- The same for finite sums `∑ a i • b i`. -/
private theorem sum_norm_coeff_le (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (a : β → 𝕜) (A : Finset β) :
    ∑ i ∈ A, ‖f (a i • b i)‖ ≤ 4 * C * ‖∑ i ∈ A, a i • b i‖ := by
  classical
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (sum_norm_le b hC f hf A (∑ i ∈ A, a i • b i))
  rw [coord_sum, ite_eq_left hi]

variable {a : β → 𝕜} {M : ℝ} (hM : ∀ A : Finset β, ‖∑ i ∈ A, a i • b i‖ ≤ M)
include hM

/-- Blocks `u k = ∑ i ∈ t k, a i • b i` over disjoint finite sets satisfy an upper `c₀` estimate. -/
private theorem blocks_upper (hC0 : 0 ≤ C) {t : ℕ → Finset β}
    (ht : Pairwise (Function.onFun Disjoint t)) (c : ℕ → 𝕜) {m : ℝ} (hm : 0 ≤ m) (s : Finset ℕ)
    (hc : ∀ k ∈ s, ‖c k‖ ≤ m) :
    ‖∑ k ∈ s, c k • ∑ i ∈ t k, a i • b i‖ ≤ 4 * C * M * m := by
  classical
  obtain ⟨f, hf, hfy⟩ := exists_dual_vector'' 𝕜 (∑ k ∈ s, c k • ∑ i ∈ t k, a i • b i)
  have h1 : ‖∑ k ∈ s, c k • ∑ i ∈ t k, a i • b i‖ =
      ‖f (∑ k ∈ s, c k • ∑ i ∈ t k, a i • b i)‖ := by
    rw [hfy, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [h1, map_sum]
  calc ‖∑ k ∈ s, f (c k • ∑ i ∈ t k, a i • b i)‖
      ≤ ∑ k ∈ s, m * ∑ i ∈ t k, ‖f (a i • b i)‖ := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        rw [map_smul, smul_eq_mul, norm_mul, map_sum]
        exact mul_le_mul (hc k hk) (norm_sum_le _ _) (norm_nonneg _) hm
    _ = m * ∑ i ∈ s.biUnion t, ‖f (a i • b i)‖ := by
        rw [← Finset.mul_sum, Finset.sum_biUnion fun j _ k _ hjk => ht hjk]
    _ ≤ m * (4 * C * M) := by
        refine mul_le_mul_of_nonneg_left ((sum_norm_coeff_le b hC f hf a _).trans ?_) hm
        exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    _ = 4 * C * M * m := by ring

/-- Blocks that are bounded below span a copy of `c₀`. -/
private theorem containsC0_of_blocks [CompleteSpace X] (hC1 : 1 ≤ C) {t : ℕ → Finset β}
    (ht : Pairwise (Function.onFun Disjoint t)) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ k, δ ≤ ‖∑ i ∈ t k, a i • b i‖) : ContainsC0 𝕜 X := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hM0 : 0 ≤ M := by simpa using hM ∅
  let u : ℕ → X := fun k => ∑ i ∈ t k, a i • b i
  let K : ℝ := 4 * C * M
  have hK : 0 ≤ K := by positivity
  have hup (c : ℕ → 𝕜) {m : ℝ} (hm : 0 ≤ m) (s : Finset ℕ) (hc : ∀ k ∈ s, ‖c k‖ ≤ m) :
      ‖∑ k ∈ s, c k • u k‖ ≤ K * m := blocks_upper b hC hM hC0 ht c hm s hc
  have hle (c : ZeroAtInftyContinuousMap ℕ 𝕜) (k : ℕ) : ‖c k‖ ≤ ‖c‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact c.toBCF.norm_coe_le_norm k
  have hsum (c : ZeroAtInftyContinuousMap ℕ 𝕜) : Summable fun k => c k • u k := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    have hη : 0 < ε / (K + 1) := by positivity
    have h := c.zero_at_infty'
    rw [cocompact_eq_cofinite] at h
    have h1 : ∀ᶠ k in cofinite, ‖c k‖ < ε / (K + 1) := by
      filter_upwards [h (Metric.ball_mem_nhds _ hη)] with k hk
      exact mem_ball_zero_iff.mp hk
    refine ⟨(eventually_cofinite.mp h1).toFinset, fun s hs => ?_⟩
    refine (hup c hη.le s fun k hk => ?_).trans_lt ?_
    · by_contra hlt
      refine Finset.disjoint_left.mp hs hk ?_
      rw [Finite.mem_toFinset]
      exact fun h2 => hlt h2.le
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  let J : ZeroAtInftyContinuousMap ℕ 𝕜 →ₗ[𝕜] X :=
    { toFun := fun c => ∑' k, c k • u k
      map_add' := fun c d => by
        rw [← (hsum c).tsum_add (hsum d)]
        exact tsum_congr fun k => add_smul _ _ _
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← (hsum c).tsum_const_smul r]
        exact tsum_congr fun k => mul_smul _ _ _ }
  have hJ (c : ZeroAtInftyContinuousMap ℕ 𝕜) : HasSum (fun k => c k • u k) (J c) := (hsum c).hasSum
  have hJup (c : ZeroAtInftyContinuousMap ℕ 𝕜) : ‖J c‖ ≤ K * ‖c‖ :=
    le_of_tendsto' (hJ c).norm fun s => hup c (norm_nonneg _) s fun k _ => hle c k
  have hJlow (c : ZeroAtInftyContinuousMap ℕ 𝕜) (j : ℕ) : δ * ‖c j‖ ≤ C * ‖J c‖ := by
    have h1 : HasSum (fun k => b.proj (t j) (c k • u k)) (b.proj (t j) (J c)) :=
      (hJ c).mapL (b.proj (t j))
    have h2 : HasSum (fun k => b.proj (t j) (c k • u k)) (c j • u j) := by
      have h3 := hasSum_single (f := fun k => b.proj (t j) (c k • u k)) j fun k hk => by
        rw [map_smul]
        change c k • b.proj (t j) (∑ i ∈ t k, a i • b i) = 0
        rw [proj_sum_disjoint b a (ht hk.symm), smul_zero]
      have h4 : b.proj (t j) (c j • u j) = c j • u j := by
        rw [map_smul]
        change c j • b.proj (t j) (∑ i ∈ t j, a i • b i) = _
        rw [proj_sum_self]
      rwa [h4] at h3
    have h5 := proj_le b hC (t j) (J c)
    rw [h1.unique h2, norm_smul] at h5
    refine le_trans ?_ h5
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlow j) (norm_nonneg _)
  refine ⟨J.mkContinuous K hJup, δ / C, by positivity, fun c => ?_⟩
  change δ / C * ‖c‖ ≤ ‖J c‖
  have h1 : ‖c‖ ≤ C * ‖J c‖ / δ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j => ?_
    rw [le_div_iff₀ hδ, mul_comm]
    exact hJlow c j
  rw [le_div_iff₀ hδ] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Without a copy of `c₀` the basis is boundedly complete. -/
private theorem summable_of_bounded [CompleteSpace X] (hC1 : 1 ≤ C) (hc : ¬ ContainsC0 𝕜 X) :
    Summable fun i => a i • b i := by
  classical
  by_contra hsum
  rw [summable_iff_vanishing_norm] at hsum
  push Not at hsum
  obtain ⟨δ, hδ, h⟩ := hsum
  choose T hTd hT using h
  let S : ℕ → Finset β := fun k => Nat.rec ∅ (fun _ s => s ∪ T s) k
  have hS (k : ℕ) : S (k + 1) = S k ∪ T (S k) := rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun k => by
    rw [hS]
    exact Finset.subset_union_left
  have hlt {j k : ℕ} (hjk : j < k) : Disjoint (T (S j)) (T (S k)) := by
    have h1 : T (S j) ⊆ S k := by
      refine Finset.Subset.trans ?_ (hmono (Nat.succ_le_of_lt hjk))
      rw [Nat.succ_eq_add_one, hS]
      exact Finset.subset_union_right
    exact ((hTd (S k)).mono_right h1).symm
  refine hc (containsC0_of_blocks b hC hM hC1 (t := fun k => T (S k)) (fun j k hjk => ?_) hδ
    fun k => hT (S k))
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt h
  · exact (hlt h).symm

omit hM in
/-- The duality: let `V` be a normed space of functionals, embedded by `ι`, that contains the
coordinate functionals `ι (e i)` and in which they are total. Then evaluation is a linear
homeomorphism of `X` onto the dual of `V`. -/
private theorem equiv_dual_of_coordinates [CompleteSpace X] (hC1 : 1 ≤ C)
    (hc : ¬ ContainsC0 𝕜 X) {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ι : V →ₗᵢ[𝕜] StrongDual 𝕜 X) (e : β → V) (he : ∀ i, ι (e i) = b.coord i)
    (htotal : ∀ L L' : StrongDual 𝕜 V, (∀ i, L (e i) = L' (e i)) → L = L') :
    Nonempty (X ≃L[𝕜] StrongDual 𝕜 V) := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  -- the functionals `f ∘ proj A` lie in `V`
  let g : StrongDual 𝕜 X → Finset β → V := fun f A => ∑ i ∈ A, f (b i) • e i
  have hg (f : StrongDual 𝕜 X) (A : Finset β) : ι (g f A) = f.comp (b.proj A) := by
    ext x
    simp only [g, map_sum, map_smul, he, ContinuousLinearMap.comp_apply, b.proj_apply, sum_apply,
      smul_apply, smul_eq_mul, mul_comm]
  have hgn (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (A : Finset β) : ‖g f A‖ ≤ C := by
    rw [← ι.norm_map, hg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hf (hC A) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  let J : X →L[𝕜] StrongDual 𝕜 V := ι.toContinuousLinearMap.flip
  have hJ (x : X) (f : V) : J x f = ι f x := rfl
  have hlow (x : X) : ‖x‖ ≤ C * ‖J x‖ := by
    refine le_of_tendsto' (proj_tendsto b x).norm fun A => ?_
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 (b.proj A x)
    have h1 : ‖b.proj A x‖ = ‖J x (g f A)‖ := by
      rw [hJ, hg, ContinuousLinearMap.comp_apply, hfx, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    rw [h1, mul_comm]
    exact ((J x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hgn f hf A) (norm_nonneg _))
  have hinj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun x hx => by
    have h := hlow x
    rw [hx, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hsurj : Function.Surjective J := fun L => by
    have hM (A : Finset β) : ‖∑ i ∈ A, L (e i) • b i‖ ≤ ‖L‖ * C := by
      obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 (∑ i ∈ A, L (e i) • b i)
      have h1 : f (∑ i ∈ A, L (e i) • b i) = L (g f A) := by
        simp only [g, map_sum, map_smul, smul_eq_mul, mul_comm]
      have h2 : ‖∑ i ∈ A, L (e i) • b i‖ = ‖L (g f A)‖ := by
        rw [← h1, hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      rw [h2]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hgn f hf A) (norm_nonneg _))
    have hsum := (summable_of_bounded b hC hM hC1 hc).hasSum
    refine ⟨∑' i, L (e i) • b i, htotal _ _ fun j => ?_⟩
    rw [hJ, he]
    have h1 := hsum.mapL (b.coord j)
    have h2 : (fun i => b.coord j (L (e i) • b i)) = fun i => if i = j then L (e j) else 0 := by
      funext i
      rw [map_smul, b.ortho, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h2] at h1
    exact h1.unique (hasSum_ite_eq j _)
  exact ⟨ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)⟩

end Basis

/-- A Banach space with a countable unconditional Schauder basis that contains no isomorphic copy
of `c₀` is separable and linearly homeomorphic to the dual of a normed space. -/
theorem exists_equiv_dual_of_unconditional.{u, v, w} {𝕜 : Type v} {X : Type u} {β : Type w}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Countable β]
    (b : UnconditionalSchauderBasis β 𝕜 X) (hc : ¬ ContainsC0 𝕜 X) :
    TopologicalSpace.SeparableSpace X ∧
      ∃ (V : Type (max u v)) (_ : NormedAddCommGroup V) (_ : NormedSpace 𝕜 V),
        Nonempty (X ≃L[𝕜] StrongDual 𝕜 V) := by
  refine ⟨separable_of_basis b, ?_⟩
  obtain ⟨C₀, hC₀⟩ := b.exists_norm_proj_le
  let V : Submodule 𝕜 (StrongDual 𝕜 X) := Submodule.span 𝕜 (range b.coord)
  refine ⟨V, inferInstance, inferInstance, equiv_dual_of_coordinates b (C := max C₀ 1)
    (fun A => (hC₀ A).trans (le_max_left _ _)) (le_max_right _ _) hc V.subtypeₗᵢ
    (fun i => ⟨b.coord i, Submodule.subset_span ⟨i, rfl⟩⟩) (fun _ => rfl) fun L L' h => ?_⟩
  ext ⟨f, hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    exact h j
  | zero => exact (map_zero L).trans (map_zero L').symm
  | add f f' hf hf' h h' =>
    exact (map_add L ⟨f, hf⟩ ⟨f', hf'⟩).trans
      ((congrArg₂ (· + ·) h h').trans (map_add L' ⟨f, hf⟩ ⟨f', hf'⟩).symm)
  | smul r f hf h =>
    exact (map_smul L r ⟨f, hf⟩).trans
      ((congrArg (r • ·) h).trans (map_smul L' r ⟨f, hf⟩).symm)

end BruckLeftReversible
