-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Spaces
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Tactic

/-!
# Averaging over a right invariant mean

Appendix C.7 of the paper: the map `B` with `φ (B x) = m (s ↦ φ (T s x))` for all functionals `φ`.
-/

public section

namespace BruckLeftReversible

open MeasureTheory Set

private theorem avg_lp_ext {S : Type*}
    {f g : lp (fun _ : S => ℝ) ⊤} (h : ∀ s, f s = g s) : f = g :=
  Subtype.ext (funext h)

private theorem avg_mean_mono {S : Type*}
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ} (hm : IsMean m)
    {f g : lp (fun _ : S => ℝ) ⊤} (hfg : ∀ s, f s ≤ g s) :
    m f ≤ m g := by
  have hnonneg : 0 ≤ m (g - f) := hm.1 (g - f) (by
    intro s
    change 0 ≤ g s - f s
    exact sub_nonneg.mpr (hfg s))
  rw [map_sub] at hnonneg
  exact sub_nonneg.mp hnonneg

private theorem avg_mean_const {S : Type*}
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ} (hm : IsMean m)
    (f : lp (fun _ : S => ℝ) ⊤) (c : ℝ) (hf : ∀ s, f s = c) :
    m f = c := by
  by_cases hc : c = 0
  · have hf0 : f = 0 := avg_lp_ext (fun s => by
      change f s = 0
      exact (hf s).trans hc)
    simp only [hf0, map_zero, hc]
  · have hn : ∀ s, (c⁻¹ • f) s = 1 := by
      intro s
      change c⁻¹ * f s = 1
      rw [hf s, inv_mul_cancel₀ hc]
    have hmn : m (c⁻¹ • f) = 1 := hm.2 _ hn
    calc
      m f = m (c • (c⁻¹ • f)) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c * m (c⁻¹ • f) := by
        simp only [map_smul, smul_eq_mul]
      _ = c := by rw [hmn, mul_one]

private theorem avg_const_memℓp (S : Type*) (c : ℝ) :
    Memℓp (fun _ : S => c) ⊤ := by
  apply memℓp_infty
  refine ⟨‖c‖, ?_⟩
  rintro r ⟨s, rfl⟩
  exact le_rfl

private theorem avg_mean_le_const {S : Type*}
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ} (hm : IsMean m)
    (f : lp (fun _ : S => ℝ) ⊤) (c : ℝ) (hf : ∀ s, f s ≤ c) :
    m f ≤ c := by
  let g : lp (fun _ : S => ℝ) ⊤ :=
    ⟨fun _ => c, avg_const_memℓp S c⟩
  calc
    m f ≤ m g := avg_mean_mono hm (fun s => hf s)
    _ = c := avg_mean_const hm g c (fun _ => rfl)

private def avg_eval (S : Type*) (s : S) :
    lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ where
  toFun f := f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite linear combination of scalar means obeys every pointwise upper bound
on the corresponding linear combination of functions. -/
private theorem avg_mean_finite_le {S I : Type*}
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ} (hm : IsMean m)
    (t : Finset I) (c : I → ℝ) (f : I → lp (fun _ : S => ℝ) ⊤)
    (u : ℝ) (h : ∀ s, t.sum (fun i => c i * f i s) ≤ u) :
    t.sum (fun i => c i * m (f i)) ≤ u := by
  have hsum :
      m (t.sum (fun i => c i • f i)) =
        t.sum (fun i => c i * m (f i)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  have he (s : S) :
      (t.sum (fun i => c i • f i)) s =
        t.sum (fun i => c i * f i s) := by
    change (avg_eval S s) (t.sum (fun i => c i • f i)) =
      t.sum (fun i => (avg_eval S s) (c i • f i))
    exact map_sum (avg_eval S s) _ _
  calc
    t.sum (fun i => c i * m (f i)) =
        m (t.sum (fun i => c i • f i)) := hsum.symm
    _ ≤ u := by
      apply avg_mean_le_const hm
      intro s
      rw [he s]
      exact h s

private theorem avg_norming {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (z : X) :
    ∃ φ : StrongDual ℝ X, ‖φ‖ ≤ 1 ∧ φ z = ‖z‖ := by
  simpa using (exists_dual_vector'' ℝ z)

private theorem avg_dual_ext {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X}
    (h : ∀ φ : StrongDual ℝ X, φ x = φ y) : x = y := by
  obtain ⟨φ, _, hφ⟩ := avg_norming (x - y)
  have hnorm : ‖x - y‖ = 0 := by
    rw [← hφ, map_sub, h φ, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The scalar mean identities, including boundedness of every scalar orbit. -/
private def MeanBarycentre {S X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ)
    (T : S → X → X) (x b : X) : Prop :=
  ∀ φ : StrongDual ℝ X,
    ∃ f : lp (fun _ : S => ℝ) ⊤,
      (∀ s, f s = φ (T s x)) ∧ φ b = m f

private theorem avg_barycentre_sub {S X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ}
    {T : S → X → X} {x y b c : X}
    (hb : MeanBarycentre m T x b) (hc : MeanBarycentre m T y c)
    (φ : StrongDual ℝ X) :
    ∃ f : lp (fun _ : S => ℝ) ⊤,
      (∀ s, f s = φ (T s x - T s y)) ∧ φ (b - c) = m f := by
  obtain ⟨f, hf, hbf⟩ := hb φ
  obtain ⟨g, hg, hcg⟩ := hc φ
  refine ⟨f - g, ?_, ?_⟩
  · intro s
    change f s - g s = φ (T s x - T s y)
    rw [hf s, hg s, map_sub]
  · rw [map_sub, hbf, hcg, map_sub]

private theorem avg_barycentre_dist_le {S X : Type*} [Semigroup S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ} (hm : IsMean m)
    {C : Set X} {T : S → X → X} (hT : IsNonexpRep C T)
    {x y b c : X} (hx : x ∈ C) (hy : y ∈ C)
    (hb : MeanBarycentre m T x b) (hc : MeanBarycentre m T y c) :
    dist b c ≤ dist x y := by
  simp only [dist_eq_norm]
  obtain ⟨φ, hφ, hφbc⟩ := avg_norming (b - c)
  obtain ⟨f, hf, he⟩ := avg_barycentre_sub hb hc φ
  calc
    ‖b - c‖ = φ (b - c) := hφbc.symm
    _ = m f := he
    _ ≤ ‖x - y‖ := by
      apply avg_mean_le_const hm f ‖x - y‖
      intro s
      rw [hf s]
      calc
        φ (T s x - T s y) ≤ ‖φ (T s x - T s y)‖ :=
          le_abs_self _
        _ ≤ ‖φ‖ * ‖T s x - T s y‖ := φ.le_opNorm _
        _ ≤ 1 * ‖T s x - T s y‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ = ‖T s x - T s y‖ := one_mul _
        _ ≤ ‖x - y‖ := by
          simpa only [dist_eq_norm] using (hT.1 s).2 x hx y hy

private theorem avg_barycentre_fixed {S X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ}
    (hm : IsMean m) {C : Set X} {T : S → X → X} {x b : X}
    (hx : x ∈ FixSet C T) (hb : MeanBarycentre m T x b) :
    b = x := by
  apply avg_dual_ext
  intro φ
  obtain ⟨f, hf, he⟩ := hb φ
  calc
    φ b = m f := he
    _ = φ x := avg_mean_const hm f (φ x) (fun s =>
      (hf s).trans (congrArg φ (hx.2 s)))

private theorem avg_barycentre_translate {S X : Type*} [Semigroup S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ}
    (hm : IsRightInvariantMean S m) {C : Set X} {T : S → X → X}
    (hT : IsNonexpRep C T) {x b c : X} (hx : x ∈ C) (t : S)
    (hb : MeanBarycentre m T x b)
    (hc : MeanBarycentre m T (T t x) c) :
    c = b := by
  apply avg_dual_ext
  intro φ
  obtain ⟨f, hf, hbf⟩ := hb φ
  obtain ⟨g, hg, hcg⟩ := hc φ
  have hshift : ∀ s, g s = f (s * t) := by
    intro s
    calc
      g s = φ (T s (T t x)) := hg s
      _ = φ (T (s * t) x) := congrArg φ (hT.2 s t x hx).symm
      _ = f (s * t) := (hf (s * t)).symm
  calc
    φ c = m g := hcg
    _ = m f := hm.2 t f g hshift
    _ = φ b := hbf.symm

private theorem avg_orbit_hull_subset {S X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {M : Set X} {T : S → X → X}
    (hclosed : IsClosed M) (hconv : Convex ℝ M)
    (hinv : IsInvariant M T) {x : X} (hx : x ∈ M) :
    closure (convexHull ℝ (range (fun s : S => T s x))) ⊆ M := by
  refine closure_minimal (convexHull_min ?_ hconv) hclosed
  rintro z ⟨s, rfl⟩
  exact hinv s hx

/-- A continuous functional remains continuous for the weak topology. -/
private noncomputable def avg_weak_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) :
    StrongDual ℝ (WeakSpace ℝ X) :=
  { toLinearMap :=
      (φ : X →ₗ[ℝ] ℝ).comp
        ((toWeakSpace ℝ X).symm : WeakSpace ℝ X →ₗ[ℝ] X)
    cont := WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ }

private theorem avg_weak_dual_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) (x : X) :
    avg_weak_dual φ (toWeakSpace ℝ X x) = φ x := by
  change φ ((toWeakSpace ℝ X).symm (toWeakSpace ℝ X x)) = φ x
  rw [LinearEquiv.symm_apply_apply]

/-- Weak compactness implies norm closedness, by continuity into the weak space. -/
private theorem avg_weaklyCompact_isClosed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set X} (hw : IsWeaklyCompact ℝ C) :
    IsClosed C := by
  have hw' : IsCompact (toWeakSpace ℝ X '' C) := hw
  have hc : IsClosed (toWeakSpace ℝ X '' C) := hw'.isClosed
  have he :
      (toWeakSpace ℝ X) ⁻¹' (toWeakSpace ℝ X '' C) = C := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact (toWeakSpace ℝ X).injective hzy ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hp :
      IsClosed ((toWeakSpace ℝ X) ⁻¹' (toWeakSpace ℝ X '' C)) :=
    hc.preimage (toWeakSpaceCLM ℝ X).continuous
  rw [he] at hp
  exact hp

/-- Scalar functions with values obtained from a weakly compact set are bounded. -/
private theorem avg_weaklyCompact_scalar_memℓp {S X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hw : IsWeaklyCompact ℝ C)
    (a : S → X) (ha : ∀ s, a s ∈ C) (φ : StrongDual ℝ X) :
    Memℓp (fun s => φ (a s)) ⊤ := by
  have hw' : IsCompact (toWeakSpace ℝ X '' C) := hw
  have hc :
      IsCompact
        ((fun w : WeakSpace ℝ X => ‖avg_weak_dual φ w‖) ''
          (toWeakSpace ℝ X '' C)) :=
    hw'.image ((avg_weak_dual φ).continuous.norm)
  obtain ⟨R, hR⟩ := hc.bddAbove
  apply memℓp_infty
  refine ⟨R, ?_⟩
  rintro r ⟨s, rfl⟩
  apply hR
  refine ⟨toWeakSpace ℝ X (a s), ⟨a s, ha s, rfl⟩, ?_⟩
  change ‖avg_weak_dual φ (toWeakSpace ℝ X (a s))‖ = ‖φ (a s)‖
  rw [avg_weak_dual_apply]

/-- A linear functional on a finite real product is a coordinate sum. -/
private theorem avg_linear_form_sum {I : Type*} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →ₗ[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i, L (fun j => if j = i then 1 else 0) * v i := by
  let e : I → I → ℝ := fun i j => if j = i then 1 else 0
  have hv : (∑ i : I, v i • e i) = v := by
    funext j
    simp [e, Finset.sum_apply, smul_eq_mul, mul_ite]
  calc
    L v = L (∑ i : I, v i • e i) := congrArg L hv.symm
    _ = ∑ i : I, v i * L (e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, L (fun j => if j = i then 1 else 0) * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _

/-- Finitely many prescribed scalar means are attained simultaneously. -/
private theorem avg_finite_moments {S X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsMean m)
    (Q : Set X) (hw : IsWeaklyCompact ℝ Q) (hcv : Convex ℝ Q)
    (a : S → X) (ha : ∀ s, a s ∈ Q)
    (φ : I → StrongDual ℝ X) (f : I → lp (fun _ : S => ℝ) ⊤)
    (hf : ∀ i s, f i s = φ i (a s)) :
    ∃ b : X, b ∈ Q ∧ ∀ i, φ i b = m (f i) := by
  classical
  let Φ : X →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun b i => φ i b
      map_add' := by
        intro b c
        funext i
        exact map_add (φ i) b c
      map_smul' := by
        intro c b
        funext i
        exact map_smul (φ i) c b }
  let F : WeakSpace ℝ X → (I → ℝ) :=
    fun w i => avg_weak_dual (φ i) w
  have hF : Continuous F := by
    exact continuous_pi fun i => (avg_weak_dual (φ i)).continuous
  have himage : F '' (toWeakSpace ℝ X '' Q) = Φ '' Q := by
    rw [Set.image_image]
    have hcomp : (F ∘ toWeakSpace ℝ X) = (Φ : X → (I → ℝ)) := by
      funext z i
      exact avg_weak_dual_apply (φ i) z
    exact congrArg (fun g : X → (I → ℝ) => g '' Q) hcomp
  have hcompact : IsCompact (Φ '' Q) := by
    have hw' : IsCompact (toWeakSpace ℝ X '' Q) := hw
    rw [← himage]
    exact hw'.image hF
  let p : I → ℝ := fun i => m (f i)
  have hp : p ∈ Φ '' Q := by
    by_contra hp
    obtain ⟨L, u, hsep, hup⟩ :=
      geometric_hahn_banach_closed_point
        (hcv.linear_image Φ) hcompact.isClosed hp
    let c : I → ℝ := fun i => L (fun j => if j = i then 1 else 0)
    have hL (v : I → ℝ) : L v = ∑ i, c i * v i :=
      avg_linear_form_sum L.toLinearMap v
    have hmean : (∑ i, c i * m (f i)) ≤ u := by
      apply avg_mean_finite_le hm Finset.univ c f u
      intro s
      have hev : (fun i => f i s) = Φ (a s) := by
        funext i
        exact hf i s
      calc
        (∑ i, c i * f i s) = L (fun i => f i s) := (hL _).symm
        _ = L (Φ (a s)) := congrArg L hev
        _ ≤ u := (hsep _ ⟨a s, ha s, rfl⟩).le
    have hLp : L p ≤ u := by
      rw [hL p]
      exact hmean
    exact (not_le_of_gt hup) hLp
  rcases hp with ⟨b, hb, hbp⟩
  refine ⟨b, hb, ?_⟩
  intro i
  exact congrFun hbp i

/-- The compactness and separation step in the barycentre construction. -/
private theorem avg_exists_barycentre {S X : Type*} [Semigroup S] [Nonempty S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : lp (fun _ : S => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsMean m)
    (C : Set X) (hw : IsWeaklyCompact ℝ C) (hcv : Convex ℝ C)
    (T : S → X → X) (hT : IsNonexpRep C T) (x : X) (hx : x ∈ C) :
    ∃ b : X, b ∈ C ∧
      b ∈ closure (convexHull ℝ (range (fun s : S => T s x))) ∧
      MeanBarycentre m T x b := by
  classical
  let Q : Set X := closure (convexHull ℝ (range (fun s : S => T s x)))
  have hCclosed : IsClosed C := avg_weaklyCompact_isClosed hw
  have hQsub : Q ⊆ C :=
    avg_orbit_hull_subset hCclosed hcv (fun s => (hT.1 s).1) hx
  have hQconv : Convex ℝ Q :=
    (convex_convexHull ℝ (range (fun s : S => T s x))).closure
  have hQclosed : IsClosed Q := isClosed_closure
  have hQweakclosed : IsClosed (toWeakSpace ℝ X '' Q) := by
    have he := hQconv.toWeakSpace_closure ℝ
    rw [hQclosed.closure_eq] at he
    rw [he]
    exact isClosed_closure
  have hCcompact : IsCompact (toWeakSpace ℝ X '' C) := hw
  have hQcompact : IsCompact (toWeakSpace ℝ X '' Q) :=
    hCcompact.of_isClosed_subset hQweakclosed (Set.image_mono hQsub)
  have horbit (s : S) : T s x ∈ Q := by
    exact subset_closure (subset_convexHull ℝ _ ⟨s, rfl⟩)
  let f : StrongDual ℝ X → lp (fun _ : S => ℝ) ⊤ :=
    fun φ => ⟨fun s => φ (T s x),
      avg_weaklyCompact_scalar_memℓp hw (fun s => T s x)
        (fun s => (hT.1 s).1 hx) φ⟩
  let K : StrongDual ℝ X → Set (WeakSpace ℝ X) :=
    fun φ => {w | avg_weak_dual φ w = m (f φ)}
  have hKclosed (φ : StrongDual ℝ X) : IsClosed (K φ) := by
    exact isClosed_eq (avg_weak_dual φ).continuous continuous_const
  have hfinite (u : Finset (StrongDual ℝ X)) :
      ((toWeakSpace ℝ X '' Q) ∩ ⋂ φ ∈ u, K φ).Nonempty := by
    obtain ⟨b, hb, hval⟩ :=
      avg_finite_moments (I := ↥u) m hm Q hQcompact hQconv
        (fun s => T s x) horbit
        (fun φ : u => (φ : StrongDual ℝ X))
        (fun φ : u => f (φ : StrongDual ℝ X))
        (by intro φ s; rfl)
    refine ⟨toWeakSpace ℝ X b, ⟨b, hb, rfl⟩, ?_⟩
    apply Set.mem_iInter.mpr
    intro φ
    apply Set.mem_iInter.mpr
    intro hφ
    change avg_weak_dual φ (toWeakSpace ℝ X b) = m (f φ)
    rw [avg_weak_dual_apply]
    exact hval ⟨φ, hφ⟩
  obtain ⟨w, hwQ, hwK⟩ :=
    hQcompact.inter_iInter_nonempty K hKclosed hfinite
  rcases hwQ with ⟨b, hb, rfl⟩
  refine ⟨b, hQsub hb, hb, ?_⟩
  intro φ
  refine ⟨f φ, ?_, ?_⟩
  · intro s
    rfl
  · have hk : avg_weak_dual φ (toWeakSpace ℝ X b) = m (f φ) :=
      Set.mem_iInter.mp hwK φ
    simpa only [avg_weak_dual_apply] using hk

/-- The averaging map of a right invariant mean: a nonexpansive map `B` of `C` that fixes the
common fixed points, maps every closed convex invariant subset into itself and satisfies
`B ∘ T s = B`. -/
theorem exists_averaging_map {S X : Type*} [Semigroup S] [Nonempty S] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hm : ∃ m, IsRightInvariantMean S m) (C : Set X)
    (hw : IsWeaklyCompact ℝ C) (hcv : Convex ℝ C) (T : S → X → X) (hT : IsNonexpRep C T) :
    ∃ B : X → X, NonexpansiveOn C B ∧ (∀ x ∈ FixSet C T, B x = x) ∧
      (∀ s, ∀ x ∈ C, B (T s x) = B x) ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → IsInvariant M T → MapsTo B M M := by
  classical
  rcases hm with ⟨m, hm⟩
  have hav : ∀ x : C, ∃ b : X, b ∈ C ∧
      b ∈ closure (convexHull ℝ (range (fun s : S => T s (x : X)))) ∧
      MeanBarycentre m T (x : X) b := by
    intro x
    exact avg_exists_barycentre m hm.1 C hw hcv T hT x x.property
  let b : C → X := fun x => Classical.choose (hav x)
  have hb (x : C) : b x ∈ C ∧
      b x ∈ closure (convexHull ℝ (range (fun s : S => T s (x : X)))) ∧
      MeanBarycentre m T (x : X) (b x) :=
    Classical.choose_spec (hav x)
  let B : X → X := fun x => if hx : x ∈ C then b ⟨x, hx⟩ else x
  have hBon (x : X) (hx : x ∈ C) : B x = b ⟨x, hx⟩ := by
    simp [B, hx]
  have hBC : MapsTo B C C := by
    intro x hx
    rw [hBon x hx]
    exact (hb ⟨x, hx⟩).1
  have hBQ (x : X) (hx : x ∈ C) :
      B x ∈ closure (convexHull ℝ (range (fun s : S => T s x))) := by
    rw [hBon x hx]
    exact (hb ⟨x, hx⟩).2.1
  have hBmean (x : X) (hx : x ∈ C) : MeanBarycentre m T x (B x) := by
    rw [hBon x hx]
    exact (hb ⟨x, hx⟩).2.2
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · refine ⟨hBC, ?_⟩
    intro x hx y hy
    exact avg_barycentre_dist_le hm.1 hT hx hy (hBmean x hx) (hBmean y hy)
  · intro x hx
    exact avg_barycentre_fixed hm.1 hx (hBmean x hx.1)
  · intro t x hx
    exact avg_barycentre_translate hm hT hx t (hBmean x hx)
      (hBmean (T t x) ((hT.1 t).1 hx))
  · intro M hMC hclosed hconv hinv x hx
    exact avg_orbit_hull_subset hclosed hconv hinv hx (hBQ x (hMC hx))

end BruckLeftReversible
