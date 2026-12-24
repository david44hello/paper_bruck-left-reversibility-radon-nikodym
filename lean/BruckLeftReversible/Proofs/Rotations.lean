-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BruckLeftReversible.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Separating the two reversibility conditions

The two reductions modulo five send both test lines to the line indexed by their
own letter, without annihilating either. Density follows from an idempotent in
the compact closure of a principal right ideal.
-/

public section
noncomputable section
namespace BruckLeftReversible
open Matrix Set

namespace Rotations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonempty multiplicatively closed set of orthogonal matrices accumulates at the identity. -/
theorem one_mem_closure_of_orthogonal
    (I : Set (Matrix n n ℝ)) (hne : I.Nonempty)
    (hmul : ∀ A ∈ I, ∀ B ∈ I, A * B ∈ I)
    (horth : ∀ A ∈ I, A * Aᵀ = 1) : (1 : Matrix n n ℝ) ∈ closure I := by
  have hc : IsClosed {A : Matrix n n ℝ | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have ho : closure I ⊆ {A : Matrix n n ℝ | A * Aᵀ = 1} :=
    closure_minimal (fun A ha => horth A ha) hc
  have hk : IsCompact (closure I) := by
    apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset isClosed_closure
    intro A ha i j
    have hid : A * Aᵀ = 1 := ho ha
    have he := congrArg (fun M : Matrix n n ℝ => M i i) hid
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
    have hb : A i j * A i j ≤ ∑ k, A i k * A i k :=
      Finset.single_le_sum (f := fun k => A i k * A i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [he] at hb
    constructor <;> nlinarith
  let S : Subsemigroup (Matrix n n ℝ) := ⟨I, fun {A B} ha hb => hmul A ha B hb⟩
  obtain ⟨A, ha, hAA⟩ := exists_idempotent_in_compact_subsemigroup
    (fun A => continuous_id.mul continuous_const) (closure I) hne.closure hk
    (fun _ ha _ hb => S.topologicalClosure.mul_mem ha hb)
  have hid : A * Aᵀ = 1 := ho ha
  have h := congrArg (fun M => M * Aᵀ) hAA
  change A * A * Aᵀ = A * Aᵀ at h
  rw [mul_assoc, hid, mul_one] at h
  exact h ▸ ha

/-- Every principal right ideal of a semigroup of orthogonal matrices is dense. -/
theorem dense_right_ideal (S : Set (Matrix n n ℝ))
    (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (horth : ∀ A ∈ S, A * Aᵀ = 1) (A : Matrix n n ℝ) (ha : A ∈ S) :
    S ⊆ closure ((A * ·) '' S) := by
  let I := (A * ·) '' S
  have hsub : I ⊆ S := by
    rintro _ ⟨B, hb, rfl⟩
    exact hmul A ha B hb
  have hright : ∀ B ∈ I, ∀ C ∈ S, B * C ∈ I := by
    rintro _ ⟨B, hb, rfl⟩ C hc
    exact ⟨B * C, hmul B hb C hc, (mul_assoc _ _ _).symm⟩
  have hone := one_mem_closure_of_orthogonal I ⟨_, A, ha, rfl⟩
    (fun B hb C hc => hright B hb C (hsub hc)) (fun B hb => horth B (hsub hb))
  intro B hb
  have maps : MapsTo (· * B) I I := fun C hc => hright C hc B hb
  simpa only [one_mul] using maps.closure (continuous_id.mul continuous_const) hone


private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private abbrev words : Subsemigroup Mat := Subsemigroup.closure {rotA, rotB}

private abbrev Integral := Matrix (Fin 3) (Fin 3) ℤ

private abbrev Residue := Matrix (Fin 3) (Fin 3) (ZMod 5)

private abbrev realM : Integral →+* Mat := (Int.castRingHom ℝ).mapMatrix

private abbrev modM : Integral →+* Residue := (Int.castRingHom (ZMod 5)).mapMatrix

private def column : Bool → Fin 3 → ZMod 5
  | false => ![3, 4, 0]
  | true => ![0, 3, 4]

/-- The reduced matrix sends both test directions to a nonzero vector on the chosen line. -/
private def selects (M : Integral) (i : Bool) : Prop :=
  ∀ j, ∃ k : ZMod 5, k ≠ 0 ∧ modM M *ᵥ column j = k • column i

private lemma selects_mul {M N : Integral} {i j : Bool}
    (hm : selects M i) (hn : selects N j) : selects (M * N) i := by
  intro b
  obtain ⟨u, hu, heu⟩ := hn b
  obtain ⟨v, hv, hev⟩ := hm j
  refine ⟨u * v, ?_, ?_⟩
  · have : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
    exact this u v hu hv
  · rw [map_mul, ← mulVec_mulVec, heu, mulVec_smul, hev, mul_smul]

private lemma selects_ne_zero {M : Integral} {i : Bool}
    (h : selects M i) : modM M ≠ 0 := by
  obtain ⟨k, hk, he⟩ := h false
  have hn : ∀ (b : Bool) (u : ZMod 5), u ≠ 0 → u • column b ≠ 0 := by
    decide +kernel
  intro hz
  rw [hz, zero_mulVec] at he
  exact hn i k hk he.symm

private lemma selects_unique {M : Integral} {i j : Bool}
    (h : selects M i) (h' : selects M j) : i = j := by
  obtain ⟨k, hk, he⟩ := h false
  obtain ⟨k', hk', he'⟩ := h' false
  have hd : ∀ (b c : Bool) (u v : ZMod 5), u ≠ 0 → v ≠ 0 →
      u • column b = v • column c → b = c := by decide +kernel
  exact hd i j k k' hk hk' (he.symm.trans he')

/-- Clearing denominators records the leading letter by its image line modulo five. -/
private def starts (A : Mat) (i : Bool) : Prop :=
  ∃ (n : ℕ) (M : Integral), realM M = (5 : ℝ) ^ n • A ∧ selects M i

private lemma starts_mul {A B : Mat} {i j : Bool} (ha : starts A i)
    (hb : starts B j) : starts (A * B) i := by
  obtain ⟨m, M, hm, hu⟩ := ha
  obtain ⟨n, N, hn, hv⟩ := hb
  refine ⟨m + n, M * N, ?_, selects_mul hu hv⟩
  rw [map_mul, hm, hn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

private lemma realM_inj : Function.Injective realM := by
  exact Matrix.map_injective (Int.cast_injective (α := ℝ))

private lemma exponent_le {A : Mat} {m n : ℕ} {M N : Integral} {i : Bool}
    (hm : realM M = (5 : ℝ) ^ m • A) (hn : realM N = (5 : ℝ) ^ n • A)
    (hs : selects M i) : m ≤ n := by
  by_contra! h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have he : M = (5 : ℤ) ^ (k+1) • N := by
    apply realM_inj
    have eq : realM ((5 : ℤ) ^ (k+1) • N) = (5 : ℝ) ^ (k+1) • realM N := by
      ext a b
      simp only [realM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, map_mul, map_pow, map_ofNat]
    rw [eq, hn, hm, smul_smul, ← pow_add, show k + 1 + n = n.succ + k by omega]
  apply selects_ne_zero hs
  rw [he]
  ext a b
  have hz : (5 : ZMod 5) = 0 := by decide
  simp only [modM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, map_pow, map_ofNat, hz, zero_pow (Nat.succ_ne_zero k),
    zero_mul, Matrix.zero_apply]

private lemma starts_unique {A : Mat} {i j : Bool} (ha : starts A i) (hb : starts A j) :
    i = j := by
  obtain ⟨m, M, hm, hu⟩ := ha
  obtain ⟨n, N, hn, hv⟩ := hb
  have hmn := le_antisymm (exponent_le hm hn hu) (exponent_le hn hm hv)
  subst n
  have h := realM_inj (hm.trans hn.symm)
  subst N
  exact selects_unique hu hv

private lemma firstA : starts rotA false := by
  refine ⟨1, !![3, -4, 0; 4, 3, 0; 0, 0, 5], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotA, realM, Matrix.smul_apply]
  · intro j
    cases j <;> exact ⟨1, by decide, by decide +kernel⟩

private lemma firstB : starts rotB true := by
  refine ⟨1, !![5, 0, 0; 0, 3, -4; 0, 4, 3], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotB, realM, Matrix.smul_apply]
  · rintro (_|_)
    · exact ⟨4, by decide, by decide +kernel⟩
    · exact ⟨1, by decide, by decide +kernel⟩

private lemma has_start {M : Mat} (hm : M ∈ words) : ∃ i, starts M i := by
  induction hm using Subsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨_, firstA⟩
    · exact ⟨_, firstB⟩
  | mul A B _ _ ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact ⟨i, starts_mul hi hj⟩

private theorem distinct_ideals (M N : Mat) (hm : M ∈ words) (hn : N ∈ words) :
    rotA * M ≠ rotB * N := by
  obtain ⟨_, hi⟩ := has_start hm
  obtain ⟨_, hj⟩ := has_start hn
  intro h
  exact Bool.false_ne_true (starts_unique (h ▸ starts_mul firstA hi) (starts_mul firstB hj))

private theorem first_letter : ∃ f : words → Bool, Function.Surjective f ∧
    ∀ A B : words, f (A * B) = f A := by
  choose f hf using fun A : words => has_start A.property
  refine ⟨f, ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨⟨rotA, Subsemigroup.subset_closure (by simp)⟩, starts_unique (hf _) firstA⟩
    · exact ⟨⟨rotB, Subsemigroup.subset_closure (by simp)⟩, starts_unique (hf _) firstB⟩
  · intro A B
    exact starts_unique (hf (A * B)) (starts_mul (hf A) (hf B))

theorem in_SO : rotA ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    rotB ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  constructor <;> rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] <;> constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · norm_num [rotA, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · norm_num [rotB, Matrix.det_fin_three]

private lemma orthogonal (A : Mat) (h : A ∈ words) : A * Aᵀ = 1 := by
  apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mp
  have incl : words ≤ (Matrix.orthogonalGroup (Fin 3) ℝ).toSubsemigroup := by
    apply Subsemigroup.closure_le.mpr
    rintro _ (rfl | rfl)
    · exact in_SO.1.1
    · exact in_SO.2.1
  exact incl h

private lemma dense (A : Mat) (ha : A ∈ words) :
    (words : Set Mat) ⊆ closure ((A * ·) '' (words : Set Mat)) :=
  dense_right_ideal _ (fun _ hx _ hy => words.mul_mem hx hy) orthogonal A ha

end Rotations
open Rotations

/-- The two rational rotations separate algebraic from topological left reversibility. -/
theorem thm_1_5_4_proof :
    rotA ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ rotB ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Disjoint ((fun t => rotA * t) '' (Subsemigroup.closure {rotA, rotB} : Set _))
        ((fun t => rotB * t) '' (Subsemigroup.closure {rotA, rotB} : Set _)) ∧
      (∀ s ∈ Subsemigroup.closure {rotA, rotB},
        (Subsemigroup.closure {rotA, rotB} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆
          closure ((fun t => s * t) '' (Subsemigroup.closure {rotA, rotB} : Set _))) ∧
      (∀ I : Set (Matrix (Fin 3) (Fin 3) ℝ), I ⊆ Subsemigroup.closure {rotA, rotB} → I.Nonempty →
        (∀ i ∈ I, ∀ t ∈ Subsemigroup.closure {rotA, rotB}, i * t ∈ I) →
        (Subsemigroup.closure {rotA, rotB} : Set _) ∩ closure I ⊆ I →
        I = Subsemigroup.closure {rotA, rotB}) ∧
      ∃ T : Subsemigroup.closure ({rotA, rotB} : Set (Matrix (Fin 3) (Fin 3) ℝ)) → ℝ → ℝ,
        IsNonexpRep (Set.Icc 0 1) T ∧ (∀ s, ∃ f : ℝ →ᵃ[ℝ] ℝ, ⇑f = T s) ∧
          FixSet (Set.Icc 0 1) T = ∅ := by
  refine ⟨in_SO.1, in_SO.2, ?_, Rotations.dense, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨M, hm, rfl⟩ ⟨N, hn, he⟩
    exact distinct_ideals M N hm hn he.symm
  · rintro I hi ⟨A, ha⟩ hm hc
    have hsub : (A * ·) '' (words : Set Mat) ⊆ I := by
      rintro _ ⟨B, hb, rfl⟩
      exact hm _ ha _ hb
    exact Subset.antisymm hi fun x hx => hc ⟨hx, closure_mono hsub (Rotations.dense A (hi ha) hx)⟩
  · obtain ⟨f, hsurj, hmul⟩ := first_letter
    let t : words → ℝ := fun s => if f s then 1 else 0
    refine ⟨fun s _ => t s, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro s
      refine ⟨fun {_} _ => ?_, fun x _ y _ => by simp⟩
      dsimp [t]
      split <;> simp
    · intro p u x _
      simp [t, hmul]
    · exact fun s => ⟨AffineMap.const ℝ ℝ (t s), rfl⟩
    · obtain ⟨A, hA⟩ := hsurj false
      obtain ⟨B, hB⟩ := hsurj true
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_, hx⟩
      have he : t A = t B := (hx A).trans (hx B).symm
      simp [t, hA, hB] at he

end BruckLeftReversible
