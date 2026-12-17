/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted and modified for the noisy recovery project from
https://github.com/anthropics/formal-math/tree/main/lattices
(PaperDetails/Common, proof/QLStatement/Base, proof/QL/{LinAlg,Comb,Lattice/Reduce}).
Only the elementary algebra and LLL lemmas are retained, without QL's tactics,
statement infrastructure or machine. See LLLGram.lean for license and notice.
-/
import NoisyRecovery
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp

/-! Schur elimination, Gram minors, LDL decomposition and the LLL potential. -/

namespace Finset

variable {ι : Type*} {s : Finset ι}
/-- A relation that holds of the units and is kept by products holds of finite products. -/
theorem prod_rel {M N : Type*} {f : ι → M} {g : ι → N} [CommMonoid M] [CommMonoid N]
    (r : M → N → Prop) (one : r 1 1)
    (mul : ∀ {a b c d}, r a b → r c d → r (a * c) (b * d)) (h : ∀ i ∈ s, r (f i) (g i)) :
    r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  simpa only [Prod.fst_prod, Prod.snd_prod] using
    s.prod_induction (fun i => (f i, g i)) (fun p => r p.1 p.2) (fun _ _ => mul) one h

end Finset

namespace Matrix

open Finset

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R}
variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A positive determinant of a matrix with integer entries is at least one. -/
theorem one_le_det_of_int (int : ∀ i j, ∃ z : ℤ, A i j = z) (pos : 0 < A.det) : 1 ≤ A.det := by
  choose Z hZ using int
  obtain rfl : A = (of Z).map (↑) := ext hZ
  rw [← Int.cast_det] at pos ⊢
  exact_mod_cast pos

theorem map_det_le_prod_sum {F S : Type*} [CommRing S] [FunLike F S R] [RingSeminormClass F S R] (f : F)
    (one : f 1 ≤ 1) (A : Matrix ι ι S) : f A.det ≤ ∏ i, ∑ j, f (A i j) := by
  have sub_prod (a : ι → S) : f (∏ i, a i) ≤ ∏ i, f (a i) := prod_rel (f · ≤ ·) one
    (fun h h' => (map_mul_le_mul ..).trans (mul_le_mul h h' (apply_nonneg ..) ((apply_nonneg ..).trans h)))
    fun _ _ => le_rfl
  rw [← det_transpose, det_apply, prod_univ_sum]
  refine (le_sum_of_subadditive f (map_zero f).le (map_add_le_add f) ..).trans (sum_le_sum_of_injOn
    (fun σ : Equiv.Perm ι => (σ : ι → ι)) DFunLike.coe_injective.injOn (fun _ _ => by simp) (fun σ _ => ?_)
    fun _ _ _ => prod_nonneg fun _ _ => apply_nonneg ..)
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e] using sub_prod _

theorem abs_det_le_prod_sum_abs (A : Matrix ι ι R) : |A.det| ≤ ∏ i, ∑ j, |A i j| :=
  map_det_le_prod_sum AbsoluteValue.abs abs_one.le A

theorem abs_det_le_prod {b : ι → R} (h : ∀ i, ∑ j, |A i j| ≤ b i) : |A.det| ≤ ∏ i, b i :=
  A.abs_det_le_prod_sum_abs.trans (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i)
theorem abs_det_le_pow {x : R} (h : ∀ i j, |A i j| ≤ x) : |A.det| ≤ (Fintype.card ι * x) ^ Fintype.card ι :=
  (abs_det_le_prod (b := fun _ => Fintype.card ι * x) fun i =>
    (sum_le_sum fun j _ => h i j).trans_eq (by simp)).trans_eq (by simp)

theorem abs_adjugate_le_pow {x : R} (h1 : 1 ≤ x) (h : ∀ i j, |A i j| ≤ x) (i j) :
    |A.adjugate i j| ≤ (Fintype.card ι * x) ^ Fintype.card ι := by
  refine adjugate_apply A i j ▸ abs_det_le_pow fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa, by simpa using zero_le_one.trans h1, h k l]

end Matrix

namespace Matrix
variable {ι κ R : Type*} {A : Matrix ι ι R}

theorem PosDef.isUnit_det [Fintype ι] [DecidableEq ι] [Field R] [PartialOrder R] [StarRing R] (h : A.PosDef) :
    IsUnit A.det := (isUnit_iff_isUnit_det A).1 h.isUnit

variable [Ring R] [PartialOrder R] [StarRing R]
variable [TrivialStar R]
theorem PosSemidef.isSymm (h : A.PosSemidef) : A.IsSymm := h.1.isSymm

theorem PosDef.isSymm (h : A.PosDef) : A.IsSymm := h.1.isSymm

variable [Fintype ι] [Fintype κ]
theorem PosDef.conj (h : A.PosDef) {E : Matrix κ ι R} (hE : Function.Injective fun v => v ᵥ* E) :
    (E * A * Eᵀ).PosDef := conjTranspose_eq_transpose_of_trivial E ▸ h.mul_mul_conjTranspose_same hE

end Matrix

namespace Matrix
variable {R ι κ : Type*} [CommRing R] [Fintype ι]

theorem IsSymm.conj {A : Matrix ι ι R} (h : A.IsSymm) (E : Matrix κ ι R) : (E * A * Eᵀ).IsSymm := by
  simp [IsSymm, h.eq, Matrix.mul_assoc]

end Matrix

namespace Matrix

variable {R ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- `L` is lower triangular with ones on the diagonal. -/
structure IsLowerUnitriangular [Zero R] [One R] (L : Matrix ι ι R) : Prop where
  lower : L.IsLowerTriangular
  diag : ∀ i, L i i = 1

theorem IsLowerTriangular.submatrix [Zero R] {L : Matrix ι ι R} (h : L.IsLowerTriangular) {e : κ → ι}
    (he : StrictMono e) : (L.submatrix e e).IsLowerTriangular := fun _ _ lt => h (he lt)

variable [CommRing R] {L : Matrix ι ι R}

namespace IsLowerUnitriangular

variable (h : L.IsLowerUnitriangular)
include h
variable [Fintype ι]
theorem det : L.det = 1 := by simp [det_of_isLowerTriangular L h.lower, h.diag]

end IsLowerUnitriangular

end Matrix

namespace NRLLL

open Matrix

/-- The first `a` and the last `m` indices. -/
def finSplit (a m : ℕ) : Fin a ⊕ Fin m ≃ Fin (m + a) := finSumFinEquiv.trans (finCongr (add_comm a m))

/-- A matrix from its corner, its first column and the rest; the first row is zero otherwise. -/
def lowerCons {n : ℕ} {R : Type*} [CommRing R] (h : R) (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  reindex (finSplit 1 n) (finSplit 1 n) (fromBlocks (diagonal fun _ => h) 0 (replicateCol _ c) M)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The shear `S_X : (y₁, y₂) ↦ (y₁, y₂ + Xᵀ y₁)`. -/
def shear {R : Type*} [CommRing R] (X : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks 1 0 Xᵀ 1

/-- The Schur complement at the block of the coordinates `e j`: `((Ω⁻¹)_ii)⁻¹`. -/
noncomputable def sch [Fintype ι] [Fintype κ] {R : Type*} [Field R] (e : κ → ι) (Ω : Matrix ι ι R) : Matrix κ κ R :=
  (Ω⁻¹.submatrix e e)⁻¹

end NRLLL

namespace NRLLL

open Matrix

variable {R : Type*} [CommRing R]

theorem finSplit_inl {a m : ℕ} (i : Fin a) : finSplit a m (.inl i) = i.castLE (Nat.le_add_left a m) := rfl

theorem finSplit_inr {a m : ℕ} (i : Fin m) : finSplit a m (.inr i) = i.addNat a := Fin.ext (add_comm ..)

section
variable {n : ℕ} (s : R) (c : Fin n → R) (B : Matrix (Fin n) (Fin n) R)

private theorem symm_zero : (finSplit 1 n).symm 0 = .inl 0 := (finSplit 1 n).symm_apply_apply (.inl 0)

private theorem symm_succ (i : Fin n) : (finSplit 1 n).symm i.succ = .inr i :=
  (Equiv.symm_apply_eq _).2 (finSplit_inr i).symm

@[simp] theorem lowerCons_zero_zero : lowerCons s c B 0 0 = s := by simp [lowerCons, symm_zero]

@[simp] theorem lowerCons_zero_succ (l : Fin n) : lowerCons s c B 0 l.succ = 0 := by
  simp [lowerCons, symm_zero, symm_succ]

@[simp] theorem lowerCons_succ_zero (i : Fin n) : lowerCons s c B i.succ 0 = c i := by
  simp [lowerCons, symm_zero, symm_succ]

@[simp] theorem lowerCons_succ_succ (i l : Fin n) : lowerCons s c B i.succ l.succ = B i l := by
  simp [lowerCons, symm_succ]

theorem lowerCons_smul_one : lowerCons s 0 (s • (1 : Matrix (Fin n) (Fin n) R)) = s • 1 := by
  simp [lowerCons, smul_one_eq_diagonal]

end

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (X X' : Matrix ι κ R)

theorem shear_mul_shear : shear X * shear X' = shear (X + X') := by simp [shear, fromBlocks_multiply, add_comm]

theorem shear_mul_neg : shear X * shear (-X) = 1 := by rw [shear_mul_shear]; simp [shear]

@[simp] theorem det_shear : (shear X).det = 1 := by simp [shear]

theorem shear_conj (A : Matrix ι ι R) (D : Matrix κ κ R) :
    shear X * fromBlocks A 0 0 D * (shear X)ᵀ = fromBlocks A (A * X) (Xᵀ * A) (D + Xᵀ * A * X) := by
  simp [shear, fromBlocks_multiply, fromBlocks_transpose, add_comm]

/-- The blocks of `Ω⁻¹ = S_(-X)ᵀ (A⁻¹ ⊕ D⁻¹) S_(-X)` for `Ω = S_X (A ⊕ D) S_Xᵀ`. -/
theorem inv_shear_conj {A : Matrix ι ι R} {D : Matrix κ κ R} (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (shear X * fromBlocks A 0 0 D * (shear X)ᵀ)⁻¹ =
      fromBlocks (A⁻¹ + X * D⁻¹ * Xᵀ) (-(X * D⁻¹)) (-(D⁻¹ * Xᵀ)) D⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, inv_eq_right_inv (shear_mul_neg X),
    inv_eq_right_inv (A := fromBlocks A 0 0 D) (B := fromBlocks A⁻¹ 0 0 D⁻¹)
      (by simp [fromBlocks_multiply, mul_nonsing_inv _ hA, mul_nonsing_inv _ hD])]
  simp [shear, fromBlocks_multiply, fromBlocks_transpose, Matrix.mul_assoc]

end NRLLL

namespace NRLLL

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The matrix `X = Ω₁₁⁻¹ Ω₁₂` of regression coefficients. -/
noncomputable def regr (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix ι κ K := Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

/-- The Schur complement `Ω♭ = Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂` of the first block. -/
noncomputable def schurComplement (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix κ κ K :=
  Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

end NRLLL

namespace NRLLL

open Matrix Submodule

variable {ι κ κ' ρ : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

section
variable {K : Type*} [Field K] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K}

theorem eq_shear_conj (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det) :
    Ω = shear (regr Ω) * fromBlocks Ω.toBlocks₁₁ 0 0 (schurComplement Ω) * (shear (regr Ω))ᵀ := by
  have corner : Ω.toBlocks₁₁ᵀ = Ω.toBlocks₁₁ := symm.submatrix Sum.inl
  have side : Ω.toBlocks₁₂ᵀ = Ω.toBlocks₂₁ := by ext i j; exact symm.apply _ _
  rw [shear_conj, regr, schurComplement, transpose_mul, transpose_nonsing_inv, corner, side,
    mul_nonsing_inv_cancel_left _ _ unit, nonsing_inv_mul_cancel_right _ _ unit, ← Matrix.mul_assoc, sub_add_cancel,
    fromBlocks_toBlocks]

theorem inv_schurComplement (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det)
    (unit' : IsUnit (schurComplement Ω).det) : (schurComplement Ω)⁻¹ = Ω⁻¹.submatrix Sum.inr Sum.inr := by
  rw [congrArg (·⁻¹) (eq_shear_conj symm unit), inv_shear_conj _ unit unit']
  rfl

theorem det_eq_mul_det_schurComplement (unit : IsUnit Ω.toBlocks₁₁.det) :
    Ω.det = Ω.toBlocks₁₁.det * (schurComplement Ω).det := by
  let := Ω.toBlocks₁₁.invertibleOfIsUnitDet unit
  rw [schurComplement, ← invOf_eq_nonsing_inv, ← det_fromBlocks₁₁, fromBlocks_toBlocks]

theorem sch_inr_eq_schurComplement (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det) (unit' : IsUnit Ω.det) :
    sch Sum.inr Ω = schurComplement Ω := by
  have rest := isUnit_of_mul_isUnit_right (det_eq_mul_det_schurComplement unit ▸ unit')
  rw [sch, ← inv_schurComplement symm unit rest, nonsing_inv_nonsing_inv _ rest]

omit [Fintype κ] [DecidableEq κ] in
theorem isSymm_schurComplement (symm : Ω.IsSymm) : (schurComplement Ω).IsSymm := by
  have side : Ω.toBlocks₁₂ = Ω.toBlocks₂₁ᵀ := by ext i j; exact symm.apply _ _
  rw [schurComplement, side]
  exact (symm.submatrix Sum.inr).sub ((symm.submatrix Sum.inl).inv.conj _)

omit [DecidableEq κ] [Fintype κ'] in
/-- A change of basis that keeps the span of the first block. -/
theorem schurComplement_conj (unit : IsUnit Ω.toBlocks₁₁.det) {P : Matrix ι ι K} (hP : IsUnit P.det) (Y : Matrix κ' ι K)
    (M : Matrix κ' κ K) : schurComplement (fromBlocks P 0 Y M * Ω * (fromBlocks P 0 Y M)ᵀ) =
      M * schurComplement Ω * Mᵀ := by
  rw [← fromBlocks_toBlocks Ω]
  simp [schurComplement, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_inv_rev, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hP,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_transpose P hP), nonsing_inv_mul_cancel_left _ _ unit,
    mul_nonsing_inv_cancel_left _ _ unit]

end

variable {F : Type*} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) F}
omit [TrivialStar F] in
theorem posDef_sch {e : κ → ι} {Ω : Matrix ι ι F} (he : e.Injective) (hΩ : Ω.PosDef) : (sch e Ω).PosDef :=
  (hΩ.inv.submatrix he).inv

theorem posDef_schurComplement (hΩ : Ω.PosDef) : (schurComplement Ω).PosDef :=
  sch_inr_eq_schurComplement hΩ.isSymm (hΩ.submatrix Sum.inl_injective).isUnit_det hΩ.isUnit_det ▸
    posDef_sch Sum.inr_injective hΩ

end NRLLL

namespace NRLLL
open Matrix
section
variable {ι κ μ : Type*} [Fintype ι] {K : Type*} [Field K]

def rowsGram (G : Matrix ι ι K) (B : Matrix κ ι ℤ) :=
  B.map (Int.castRingHom K) * G * (B.map (Int.castRingHom K))ᵀ

theorem rowsGram_eq (G : Matrix ι ι K) (B : Matrix κ ι ℤ) :
    rowsGram G B = B.map (Int.castRingHom K) * G * (B.map (Int.castRingHom K))ᵀ := rfl

theorem rowsGram_mul [Fintype κ] (G : Matrix ι ι K) (N : Matrix μ κ ℤ) (B : Matrix κ ι ℤ) :
    rowsGram G (N * B) = rowsGram (rowsGram G B) N := by

  simp only [rowsGram, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]

/-- The Gram matrix of integer vectors for an integral form is integral. -/
theorem rowsGram_intCast (G : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) :
    rowsGram (G.map (Int.castRingHom K)) B = (B * G * Bᵀ).map (Int.castRingHom K) := by
  simp only [rowsGram_eq, Matrix.map_mul, transpose_map]

theorem det_rowsGram [DecidableEq ι] {G : Matrix ι ι K} {N : Matrix ι ι ℤ} (h : IsUnit N.det) :
    (rowsGram G N).det = G.det := by
  have hdet : (N.map (Int.castRingHom K)).det = (N.det : K) := (Int.cast_det _).symm
  rw [rowsGram_eq, det_mul, det_mul, det_transpose, hdet, mul_right_comm,
    ← pow_two, ← Int.cast_pow, Int.isUnit_sq h, Int.cast_one, one_mul]

variable {n : ℕ}
/-- The Gram matrix of the lattice projected orthogonally to the first basis vector. -/
def schur (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0

/-- `‖β̃ᵢ‖²`, the squared norms of the Gram-Schmidt vectors. -/
def gsSq : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → K
  | 0, _, i => i.elim0
  | _ + 1, G, i => Fin.cases (G 0 0) (gsSq (schur G)) i

/-- `μⱼᵢ = ⟨βⱼ, β̃ᵢ⟩ / ‖β̃ᵢ‖²` for `i < j`, and 0 otherwise. -/
def gsMu : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → Fin n → K
  | 0, _, j, _ => j.elim0
  | _ + 1, G, j, i =>
    Fin.cases (Fin.cases 0 (fun j' => G j'.succ 0 / G 0 0) j)
      (fun i' => Fin.cases 0 (fun j' => gsMu (schur G) j' i') j) i

/-- The upper unitriangular matrix `U` of the Gram-Schmidt coefficients. -/
def ldlU (G : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if i = j then 1 else gsMu G j i
/-- The leading `k × k` block. -/
def lead {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k ≤ n) : Matrix (Fin k) (Fin k) R :=
  Γ.submatrix (Fin.castLE h) (Fin.castLE h)

end
end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

@[simp] theorem gsSq_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : gsSq G 0 = G 0 0 := rfl

@[simp] theorem gsSq_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) :
    gsSq G i.succ = gsSq (schur G) i := rfl

@[simp] theorem gsMu_succ_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin n) :
    gsMu G j.succ 0 = G j.succ 0 / G 0 0 := rfl

@[simp] theorem gsMu_succ_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j i : Fin n) :
    gsMu G j.succ i.succ = gsMu (schur G) j i := rfl

@[simp] theorem gsMu_zero_left (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    gsMu G 0 i = 0 := by
  cases i using Fin.cases <;> rfl

theorem gsMu_eq_zero : ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) K) {i j : Fin n}, j ≤ i → gsMu G j i = 0
  | 0, _, i, _, _ => i.elim0
  | _ + 1, G, i, j, h => by
    induction j using Fin.cases with
    | zero => exact gsMu_zero_left G i
    | succ j =>
      induction i using Fin.cases with
      | zero => exact absurd h (Fin.not_le.mpr (Fin.succ_pos j))
      | succ i => exact gsMu_eq_zero (schur G) (Fin.succ_le_succ_iff.mp h)

/-! ## `schur` is the Schur complement of the first coordinate -/

section
variable (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K)

theorem schur_eq_schurComplement : schur G = schurComplement (G.submatrix (finSplit 1 n) (finSplit 1 n)) := by
  ext i j
  simp [schur, schurComplement, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    mul_apply, inv_subsingleton, finSplit_inl, finSplit_inr, div_eq_mul_inv, mul_right_comm]

theorem det_corner : (G.submatrix (finSplit 1 n) (finSplit 1 n)).toBlocks₁₁.det = G 0 0 := det_fin_one _

theorem det_eq_mul_det_schur (h0 : G 0 0 ≠ 0) : G.det = G 0 0 * (schur G).det := by
  rw [← det_submatrix_equiv_self (finSplit 1 n), det_eq_mul_det_schurComplement (det_corner G ▸ h0.isUnit),
    det_corner, schur_eq_schurComplement]

theorem isSymm_schur {G : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hG : G.IsSymm) : (schur G).IsSymm :=
  schur_eq_schurComplement G ▸ isSymm_schurComplement (hG.submatrix _)

end

theorem det_eq_prod_gsSq : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) K}, (∀ i, gsSq G i ≠ 0) → G.det = ∏ i, gsSq G i
  | 0, _, _ => by simp
  | _ + 1, G, h0 => by
    simp [det_eq_mul_det_schur G (h0 0), det_eq_prod_gsSq fun i => h0 i.succ, Fin.prod_univ_succ]

/-! ## Positive definite Gram matrices -/

variable {F : Type*} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F]

theorem posDef_schur {G : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hG : G.PosDef) : (schur G).PosDef :=
  schur_eq_schurComplement G ▸ posDef_schurComplement (hG.submatrix (finSplit 1 n).injective)

theorem gsSq_pos : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) F}, G.PosDef → ∀ i, 0 < gsSq G i
  | 0, _, _, i => i.elim0
  | _ + 1, _, hG, i => by
    induction i using Fin.cases with
    | zero => exact hG.diag_pos
    | succ i => exact gsSq_pos (posDef_schur hG) i

theorem gsSq_ne_zero {G : Matrix (Fin n) (Fin n) F} (hG : G.PosDef) (i) : gsSq G i ≠ 0 := (gsSq_pos hG i).ne'

end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

/-- The row operations of Gaussian elimination at the pivot `k`; column `k` is kept, since it holds the multipliers. -/
def pivotOn (M : Matrix (Fin n) (Fin n) K) (k : Fin n) : Matrix (Fin n) (Fin n) K :=
  of fun a b => if k < a ∧ k < b then M a b - M a k * M k b / M k k else M a b

/-- The vector `z` after the row operations of the first `m` pivots. -/
def eliminated : {n : ℕ} → Matrix (Fin n) (Fin n) K → ℕ → (Fin n → K) → Fin n → K
  | 0, _, _, z => z
  | _ + 1, _, 0, z => z
  | _ + 1, Γ, m + 1, z => Fin.cons (z 0) (eliminated (schur Γ) m fun j => z j.succ - gsMu Γ j.succ 0 * z 0)

/-- The matrix after the first `m` pivots; a column is kept from its own pivot on. -/
def pivoted (Γ : Matrix (Fin n) (Fin n) K) (m : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun a b => eliminated Γ (min m b) (Γ.col b) a

@[simp] theorem eliminated_zero (Γ : Matrix (Fin n) (Fin n) K) (z) : eliminated Γ 0 z = z := by cases n <;> rfl

@[simp] theorem pivoted_zero (Γ : Matrix (Fin n) (Fin n) K) : pivoted Γ 0 = Γ := by
  ext
  simp [pivoted]

section
variable (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (m : ℕ)

theorem pivoted_zero_left (b) : pivoted Γ m 0 b = Γ 0 b := by
  rw [pivoted, of_apply]
  cases min m b <;> rfl

theorem pivoted_zero_right (a) : pivoted Γ m a 0 = Γ a 0 := by simp [pivoted]

theorem pivoted_succ_succ (a b) : pivoted Γ (m + 1) a.succ b.succ = pivoted (schur Γ) m a b := by
  simp only [pivoted, of_apply, Fin.val_succ, Nat.add_min_add_right, eliminated, Fin.cons_succ]
  exact congrArg (eliminated _ _ · a) (funext fun j => by simp [schur, div_mul_eq_mul_div])

end

theorem pivotOn_pivoted : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (k : Fin n),
    pivotOn (pivoted Γ k) k = pivoted Γ (k + 1)
  | 0, _, k => k.elim0
  | n + 1, Γ, k => by
    ext a b
    induction k using Fin.cases with
    | zero =>
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [pivotOn, pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, schur]
    | succ k =>
      have ih := pivotOn_pivoted (schur Γ) k
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [pivotOn, pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, ← ih]

/-- From the pivot `a` on, the diagonal entry is the squared Gram-Schmidt norm. -/
theorem pivoted_diag : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a : Fin n}, a ≤ m → pivoted Γ m a a = gsSq Γ a
  | 0, _, _, a, _ => a.elim0
  | n + 1, Γ, m, a, le => by
    cases a using Fin.cases with
    | zero => exact pivoted_zero_left ..
    | succ a =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (a.1.succ_pos.trans_le le)
      exact (pivoted_succ_succ ..).trans (pivoted_diag (schur Γ) (Nat.le_of_succ_le_succ le))

/-- Below the diagonal stand the numbers `μⱼᵢ ‖β̃ᵢ‖²`. -/
theorem pivoted_div : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a b : Fin n}, b ≤ m → b < a →
    pivoted Γ m a b / pivoted Γ m b b = gsMu Γ a b
  | 0, _, _, a, _, _, _ => a.elim0
  | n + 1, Γ, m, a, b, le, lt => by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 lt.ne_bot
    cases b using Fin.cases with
    | zero => rw [pivoted_zero_right, pivoted_zero_right, gsMu_succ_zero]
    | succ b =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (b.1.succ_pos.trans_le le)
      rw [pivoted_succ_succ, pivoted_succ_succ]
      exact pivoted_div (schur Γ) (Nat.le_of_succ_le_succ le) (Fin.succ_lt_succ_iff.1 lt)

theorem gsMu_eq_pivoted (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a b : Fin n} (le : b ≤ m) :
    gsMu Γ a b = if b < a then pivoted Γ m a b / pivoted Γ m b b else 0 := by
  split_ifs with lt
  exacts [(pivoted_div Γ le lt).symm, gsMu_eq_zero Γ (not_lt.1 lt)]

end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

theorem lead_apply {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k ≤ n) (i j) :
    lead Γ h i j = Γ (i.castLE h) (j.castLE h) := rfl

theorem schur_lead (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {k : ℕ} (h : k + 1 ≤ n + 1) :
    schur (lead Γ h) = lead (schur Γ) (Nat.le_of_succ_le_succ h) := by
  ext a b
  simp [schur, lead]

theorem pivoted_lead : ∀ {n k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (m : ℕ),
    pivoted (lead Γ h) m = lead (pivoted Γ m) h
  | _, _, _, _, 0 => by simp
  | _, 0, _, _, _ + 1 => Subsingleton.elim ..
  | 0, _ + 1, _, h, _ + 1 => absurd h (by omega)
  | n + 1, k + 1, Γ, h, m + 1 => by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, schur_lead, pivoted_lead, lead_apply]

/-- The Gram-Schmidt norms of a leading block are those of the whole matrix. -/
theorem gsSq_lead {k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (i : Fin k) :
    gsSq (lead Γ h) i = gsSq Γ (Fin.castLE h i) := by
  rw [← pivoted_diag _ le_rfl, pivoted_lead, lead_apply, pivoted_diag _ (by simp)]

/-- So are the Gram-Schmidt coefficients. -/
theorem gsMu_lead {k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (j i : Fin k) :
    gsMu (lead Γ h) j i = gsMu Γ (Fin.castLE h j) (Fin.castLE h i) := by
  simp [gsMu_eq_pivoted _ le_rfl, pivoted_lead, lead_apply]

/-- The leading minors are the partial products of the squared Gram-Schmidt norms. -/
theorem det_lead {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k ≤ n) :
    (lead Γ h).det = ∏ i : Fin k, gsSq Γ (Fin.castLE h i) := by
  rw [det_eq_prod_gsSq fun i => by rw [gsSq_lead]; exact h0 _]
  exact Finset.prod_congr rfl fun i _ => gsSq_lead Γ h i

theorem det_lead_ne_zero {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k ≤ n) :
    (lead Γ h).det ≠ 0 := det_lead h0 h ▸ Finset.prod_ne_zero_iff.2 fun _ _ => h0 _

/-- One more row and column multiply the leading minor by the next squared Gram-Schmidt norm. -/
theorem det_lead_succ {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k + 1 ≤ n) :
    (lead Γ h).det = (lead Γ (Nat.le_of_succ_le h)).det * gsSq Γ ⟨k, h⟩ := by
  rw [det_lead h0, det_lead h0, Fin.prod_univ_castSucc]
  rfl

/-! ## Definite matrices -/

section
variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]

theorem det_lead_pos {Γ : Matrix (Fin n) (Fin n) K} (hΓ : Γ.PosDef) {k : ℕ} (h : k ≤ n) : 0 < (lead Γ h).det :=
  (hΓ.submatrix (Fin.castLE_injective h)).det_pos

/-- The leading minors of a positive definite integer matrix are at least 1. -/
theorem one_le_det_lead {M : Matrix (Fin n) (Fin n) ℤ} (hM : (M.map (Int.castRingHom K)).PosDef) {k : ℕ} (h : k ≤ n) :
    1 ≤ (lead (M.map (Int.castRingHom K)) h).det :=
  one_le_det_of_int (fun _ _ => ⟨_, rfl⟩) (det_lead_pos hM h)

end

end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The rows `0, …, k - 1, j`. -/
def rowSel {k : ℕ} (h : k + 1 ≤ n) (j : Fin n) (a : Fin (k + 1)) : Fin n :=
  if a.val < k then Fin.castLE h a else j

theorem rowSel_zero {k : ℕ} (h : k + 2 ≤ n + 1) (j : Fin (n + 1)) : rowSel h j 0 = 0 := by
  simp [rowSel]

theorem rowSel_succ {k : ℕ} (h : k + 2 ≤ n + 1) (j : Fin n) (a : Fin (k + 1)) :
    rowSel h j.succ a.succ = (rowSel (Nat.le_of_succ_le_succ h) j a).succ := by
  simp only [rowSel, Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs <;> simp

/-- The leading block of size `k` bordered by row `a` and the column `z`. -/
def bordered {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k + 1 ≤ n) (a : Fin n) (z : Fin n → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  of fun i j => if j.val < k then Γ (rowSel h a i) (j.castLE h) else z (rowSel h a i)

theorem bordered_col {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k + 1 ≤ n) (a b : Fin n) :
    bordered Γ h a (Γ.col b) = Γ.submatrix (rowSel h a) (rowSel h b) :=
  Matrix.ext fun _ _ => (apply_ite (Γ _) ..).symm

/-- Each entry is a bordered leading minor over a leading minor; their size `c` is the number of pivots that changed
the entry. -/
theorem eliminated_mul_det : ∀ {n : ℕ} {Γ : Matrix (Fin n) (Fin n) K}, (∀ i, gsSq Γ i ≠ 0) →
    ∀ {m c : ℕ} {a : Fin n} (z) (h : c + 1 ≤ n), c = min m a →
      eliminated Γ m z a * (lead Γ (Nat.le_of_succ_le h)).det = (bordered Γ h a z).det
  | 0, _, _, _, _, a, _, _, _ => a.elim0
  | n + 1, Γ, h0, m, 0, a, z, h, e => by
    rw [det_isEmpty, mul_one, det_fin_one]
    cases m <;> cases a using Fin.cases <;> first | rfl | simp at e
  | n + 1, Γ, h0, m, c + 1, a, z, h, e => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega)
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 by rintro rfl; simp at e)
    have corner : lead Γ (Nat.le_of_succ_le h) 0 0 = Γ 0 0 := by simp [lead]
    have corner' : bordered Γ h a.succ z 0 0 = Γ 0 0 := by simp [bordered, rowSel_zero]
    have rest : schur (bordered Γ h a.succ z) =
        bordered (schur Γ) (Nat.le_of_succ_le_succ h) a fun j => z j.succ - gsMu Γ j.succ 0 * z 0 := by
      ext i j
      by_cases lt : j.val < c <;> simp [schur, bordered, rowSel_zero, rowSel_succ, lt, div_mul_eq_mul_div]
    rw [det_eq_mul_det_schur _ (corner ▸ h0 0), det_eq_mul_det_schur _ (corner' ▸ h0 0), corner, corner', rest,
      schur_lead, ← eliminated_mul_det (m := m) (fun i => h0 i.succ) _ _ (by simp at e; omega), mul_left_comm]
    rfl

variable {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0)
include h0

theorem pivoted_mul_det {m c : ℕ} {a b : Fin n} (h : c + 1 ≤ n) (e : c = min m (min a b)) :
    pivoted Γ m a b * (lead Γ (Nat.le_of_succ_le h)).det = (bordered Γ h a (Γ.col b)).det :=
  eliminated_mul_det h0 _ h (by omega)

/-- `μⱼᵢ` times the leading minor of size `i + 1`: the minor with row `j` for the last row. -/
theorem gsMu_mul_det {i j : Fin n} (lt : i < j) : gsMu Γ j i * (lead Γ i.2).det = (bordered Γ i.2 j (Γ.col i)).det := by
  rw [← pivoted_mul_det h0 (m := i) i.2 (by simp [lt.le]), ← pivoted_div Γ le_rfl lt, pivoted_diag Γ le_rfl,
    det_lead_succ h0, mul_comm _ (gsSq ..), ← mul_assoc, div_mul_cancel₀ _ (h0 _)]

end NRLLL

namespace NRLLL

open Matrix Finset

variable {n : ℕ} {K L : Type*} [Field K] [Field L]
theorem ldlU_eq (G : Matrix (Fin n) (Fin n) K) : ldlU G = 1 + (of (gsMu G))ᵀ := by
  ext i j
  rcases eq_or_ne i j with rfl | ne
  · simp [ldlU, gsMu_eq_zero G le_rfl]
  · simp [ldlU, ne]

@[simp] theorem ldlU_apply_self (G : Matrix (Fin n) (Fin n) K) (i) : ldlU G i i = 1 := by simp [ldlU]

theorem isLowerUnitriangular_ldlU (G : Matrix (Fin n) (Fin n) K) : (ldlU G)ᵀ.IsLowerUnitriangular :=
  ⟨fun i j (lt : i < j) => by simp [ldlU, lt.ne', gsMu_eq_zero G lt.le], ldlU_apply_self G⟩

@[simp] theorem det_ldlU (G : Matrix (Fin n) (Fin n) K) : (ldlU G).det = 1 :=
  (det_transpose _).symm.trans (isLowerUnitriangular_ldlU G).det

theorem transpose_ldlU_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (ldlU G)ᵀ = lowerCons 1 (fun j => gsMu G j.succ 0) (ldlU (schur G))ᵀ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [ldlU, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

section
variable (N Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hN : ∀ l : Fin n, N 0 l.succ = 0)
include hN

private theorem conj_apply_zero (j) : (N * Γ * Nᵀ) j 0 = (∑ k, N j k * Γ k 0) * N 0 0 := by
  rw [mul_apply, Fin.sum_univ_succ]
  simp [hN, mul_apply]

variable (ha : N 0 0 ≠ 0) (hγ : Γ 0 0 ≠ 0)
include ha hγ

/-- The Schur complement after a change of basis that keeps the line of the first vector. -/
theorem schur_conj_lower :
    schur (N * Γ * Nᵀ) = N.submatrix Fin.succ Fin.succ * schur Γ * (N.submatrix Fin.succ Fin.succ)ᵀ := by
  let σ := finSplit 1 n
  have blocks : N.submatrix σ σ = fromBlocks (N.submatrix σ σ).toBlocks₁₁ 0 (N.submatrix σ σ).toBlocks₂₁
      (N.submatrix Fin.succ Fin.succ) := by
    ext (i | i) (j | j) <;> simp [σ, toBlocks₁₁, toBlocks₂₁, finSplit_inl, finSplit_inr,
      Subsingleton.elim _ (0 : Fin 1), hN]
  rw [schur_eq_schurComplement, schur_eq_schurComplement, ← submatrix_mul_equiv _ _ _ σ, ← submatrix_mul_equiv _ _ _ σ,
    ← transpose_submatrix, blocks, schurComplement_conj (det_corner Γ ▸ hγ.isUnit) (det_corner N ▸ ha.isUnit)]

/-- The coefficients `μⱼ₀` after such a change. -/
theorem gsMu_conj_lower_zero (j : Fin n) :
    gsMu (N * Γ * Nᵀ) j.succ 0 = (N j.succ 0 + ∑ k : Fin n, N j.succ k.succ * gsMu Γ k.succ 0) / N 0 0 := by
  simp only [gsMu_succ_zero, conj_apply_zero N Γ hN, Fin.sum_univ_succ, hN, zero_mul, Finset.sum_const_zero, add_zero,
    mul_div_assoc']
  rw [← Finset.sum_div]
  field

end

private theorem conj_lower : ∀ {n : ℕ} {N Γ : Matrix (Fin n) (Fin n) K}, N.IsLowerTriangular → (∀ i, N i i ≠ 0) →
    (∀ i, gsSq Γ i ≠ 0) → (∀ i, gsSq (N * Γ * Nᵀ) i = N i i ^ 2 * gsSq Γ i) ∧
      ∀ i j, i < j → gsMu (N * Γ * Nᵀ) j i = (N * (ldlU Γ)ᵀ) j i / N i i
  | 0, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, N, Γ, lower, diag, ne => by
    have first (l : Fin n) : N 0 l.succ = 0 := lower l.succ_pos
    have rest := schur_conj_lower N Γ first (diag 0) (ne 0)
    obtain ⟨sq, mu⟩ := conj_lower (lower.submatrix Fin.strictMono_succ) (fun _ => diag _) fun i => ne i.succ
    have corner : gsSq (N * Γ * Nᵀ) 0 = N 0 0 ^ 2 * gsSq Γ 0 := by
      simp [conj_apply_zero N Γ first, Fin.sum_univ_succ, first, pow_two, mul_right_comm]
    refine ⟨Fin.cases corner fun i => (congrArg (gsSq · i) rest).trans (sq i), fun i j lt => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 lt.ne_bot
    rw [transpose_ldlU_succ, mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simpa using gsMu_conj_lower_zero N Γ first (diag 0) (ne 0) j
    | succ i => simpa [rest, mul_apply] using mu i j (Fin.succ_lt_succ_iff.1 lt)

section
variable {N Γ : Matrix (Fin n) (Fin n) K} (lower : N.IsLowerTriangular) (diag : ∀ i, N i i ≠ 0)
  (ne : ∀ i, gsSq Γ i ≠ 0)
include lower diag ne

theorem gsSq_conj_lower (i) : gsSq (N * Γ * Nᵀ) i = N i i ^ 2 * gsSq Γ i := (conj_lower lower diag ne).1 i

theorem gsMu_conj_lower {i j} (lt : i < j) : gsMu (N * Γ * Nᵀ) j i = (N * (ldlU Γ)ᵀ) j i / N i i :=
  (conj_lower lower diag ne).2 i j lt

end

/-! ## Diagonal matrices and the matrices `L D Lᵀ` -/

theorem schur_diagonal (d : Fin (n + 1) → K) : schur (diagonal d) = diagonal (Fin.tail d) := by
  ext i j
  simp [schur, diagonal_apply, Fin.tail]

theorem gsSq_diagonal : ∀ {n : ℕ} (d : Fin n → K), gsSq (diagonal d) = d
  | 0, _ => Subsingleton.elim ..
  | _ + 1, d => funext (Fin.cases (by simp) fun i => by rw [gsSq_succ, schur_diagonal, gsSq_diagonal, Fin.tail])

theorem ldlU_diagonal : ∀ {n : ℕ} (d : Fin n → K), ldlU (diagonal d) = 1
  | 0, _ => Subsingleton.elim ..
  | _ + 1, d => by
    rw [← transpose_eq_one, transpose_ldlU_succ, schur_diagonal, ldlU_diagonal, transpose_one]
    simpa using! lowerCons_smul_one (1 : K)

variable {L : Matrix (Fin n) (Fin n) K} {d : Fin n → K} (hL : L.IsLowerUnitriangular) (ne : ∀ i, d i ≠ 0)
include hL ne

theorem gsSq_ldl : gsSq (L * diagonal d * Lᵀ) = d := funext fun i => by
  simp [gsSq_conj_lower hL.lower (by simp [hL.diag]) (gsSq_diagonal d ▸ ne :), hL.diag, gsSq_diagonal]

theorem gsMu_ldl {i j} (lt : i < j) : gsMu (L * diagonal d * Lᵀ) j i = L j i := by
  simp [gsMu_conj_lower hL.lower (by simp [hL.diag]) (gsSq_diagonal d ▸ ne :) lt, hL.diag, ldlU_diagonal]

end NRLLL

namespace NRLLL
open Matrix Finset

private theorem expansion : ∀ {n : ℕ} {F : Type*} [Field F] {G : Matrix (Fin n) (Fin n) F},
    G.IsSymm → (∀ i, gsSq G i ≠ 0) → ∀ i j,
    G i j = ∑ k, ldlU G k i * gsSq G k * ldlU G k j
  | 0, _, _, _, _, _, i, _ => i.elim0
  | n+1, F, _, G, sym, nz, i, j => by
    have h : G 0 0 ≠ 0 := nz 0
    have ih := expansion (isSymm_schur sym) fun k => nz k.succ
    rw [Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [ldlU, Fin.succ_ne_zero]
    · simp [ldlU, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), sym.apply]
      field_simp
    · simp [ldlU, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), h]
    · next i j =>
      have sub (a b : Fin n) : ldlU G a.succ b.succ = ldlU (schur G) a b := by simp [ldlU]
      simp only [sub, gsSq_succ, ← ih, gsSq_zero]
      have first (a : Fin n) : ldlU G 0 a.succ = G a.succ 0 / G 0 0 := by
        simp [ldlU, Ne.symm (Fin.succ_ne_zero _)]
      rw [first, first, div_mul_cancel₀ _ h, schur, of_apply, sym.apply 0 j.succ]
      ring

variable {n : ℕ} {F : Type*} [Field F] {G : Matrix (Fin n) (Fin n) F}

theorem eq_ldlU (h : G.IsSymm) (h0 : ∀ i, gsSq G i ≠ 0) : G = (ldlU G)ᵀ * diagonal (gsSq G) * ldlU G := by
  ext i j
  rw [mul_apply]
  simpa only [mul_diagonal, transpose_apply] using expansion h h0 i j

variable [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]

theorem component_le (h : G.PosDef) (i j) : ldlU G i j ^ 2 * gsSq G i ≤ G j j := by
  conv_rhs => rw [expansion h.isSymm (gsSq_ne_zero h) j j]
  simp only [sq, mul_right_comm _ (gsSq _ _)]
  exact single_le_sum (fun k _ => mul_nonneg (mul_self_nonneg (ldlU G k j)) (gsSq_pos h k).le) (mem_univ i)

theorem gsSq_le_diag (h : G.PosDef) (i) : gsSq G i ≤ G i i := by simpa using component_le h i i

theorem gsMu_sq_mul_gsSq_le (h : G.PosDef) {i j} (lt : i < j) : gsMu G j i ^ 2 * gsSq G i ≤ G j j := by
  simpa [ldlU, lt.ne] using component_le h i j

end NRLLL
namespace NRLLL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The exchange of the indices `i` and `i + 1`. -/
def nbSwap (i : Fin n) : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

theorem nbSwap_succ_zero (i : Fin n) : nbSwap i.succ 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

theorem nbSwap_succ_succ (i : Fin n) (k : Fin (n + 1)) : nbSwap i.succ k.succ = (nbSwap i k).succ :=
  (Fin.succ_injective _).swap_apply i.castSucc i.succ k

/-- The Schur complement commutes with an exchange among the later vectors. -/
theorem schur_submatrix_nbSwap (Γ : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i : Fin n) :
    schur (Γ.submatrix (nbSwap i.succ) (nbSwap i.succ)) = (schur Γ).submatrix (nbSwap i) (nbSwap i) := by
  ext a b
  simp [schur, nbSwap_succ_zero, nbSwap_succ_succ]

/-- After the exchange at `i`: `‖β̃ᵢ‖²` becomes `‖β̃ᵢ₊₁‖² + μ² ‖β̃ᵢ‖²`. -/
theorem gsSq_nbSwap : ∀ {n : ℕ} {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K}, Γ.IsSymm → (∀ i, gsSq Γ i ≠ 0) →
    ∀ i : Fin n, gsSq (Γ.submatrix (nbSwap i) (nbSwap i)) i.castSucc =
      gsSq Γ i.succ + gsMu Γ i.succ i.castSucc ^ 2 * gsSq Γ i.castSucc
  | 0, _, _, _, i => i.elim0
  | n + 1, Γ, symm, ne, i => by
    induction i using Fin.cases with
    | zero =>
      have first : Γ 0 0 ≠ 0 := ne 0
      change Γ 1 1 = Γ 1 1 - Γ 1 0 * Γ 0 1 / Γ 0 0 + (Γ 1 0 / Γ 0 0) ^ 2 * Γ 0 0
      rw [symm.apply 1 0]
      field
    | succ i =>
      rw [← Fin.succ_castSucc, gsSq_succ, gsSq_succ, gsSq_succ, gsMu_succ_succ, schur_submatrix_nbSwap]
      exact gsSq_nbSwap (isSymm_schur symm) (fun j => ne j.succ) i

/-- An exchange at `i` moves no index of a block of size at most `i`. -/
private theorem nbSwap_castLE_of_le (i : Fin n) {k : ℕ} (h : k ≤ n + 1) (hk : k ≤ i.val) (a : Fin k) :
    nbSwap i (Fin.castLE h a) = Fin.castLE h a :=
  Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_castSucc]; grind)
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_succ]; grind)

/-- The exchange at `i` changes no leading minor except the one of size `i + 1`. -/
theorem det_lead_nbSwap {R : Type*} [CommRing R] (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) {k : ℕ}
    (h : k ≤ n + 1) (hk : k ≠ i.val + 1) :
    (lead (Γ.submatrix (nbSwap i) (nbSwap i)) h).det = (lead Γ h).det := by
  rcases Nat.lt_or_ge k (i.val + 1) with place | place
  · congr 1
    ext a b
    simp [lead, nbSwap_castLE_of_le i h (Nat.le_of_lt_succ place)]
  · let a : Fin k := ⟨i, by omega⟩
    let b : Fin k := ⟨i + 1, by omega⟩
    have inside (x) : nbSwap i (Fin.castLE h x) = Fin.castLE h (Equiv.swap a b x) :=
      (Fin.castLE_injective h).swap_apply a b x
    rw [← det_submatrix_equiv_self (Equiv.swap a b) (lead Γ h)]
    congr 1
    ext a b
    simp [lead, inside]

end NRLLL

namespace NRLLL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The product of the leading minors of sizes 1 to `n`. -/
def pot (Γ : Matrix (Fin n) (Fin n) K) : K := ∏ k : Fin n, (lead Γ (Nat.succ_le_of_lt k.isLt)).det

/-- The potential depends on the Gram-Schmidt norms only. -/
theorem pot_congr {Γ Γ' : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) (h : ∀ i, gsSq Γ' i = gsSq Γ i) :
    pot Γ' = pot Γ :=
  Finset.prod_congr rfl fun k _ => by
    rw [det_lead h0, det_lead fun i => by rw [h]; exact h0 i]
    exact Finset.prod_congr rfl fun i _ => h _

variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]

/-- Lovász's condition fails for the basis vectors `i` and `i + 1`. -/
def ViolatesLovasz (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) : Prop :=
  gsSq Γ i.succ < (3 / 4 - gsMu Γ i.succ i.castSucc ^ 2) * gsSq Γ i.castSucc

/-- [LLL82, (1.23)]: an exchange where Lovász's condition fails reduces `d_(k-1)` by a factor `< 3/4` and leaves the
other `d_i` unchanged. -/
theorem pot_nbSwap_lt {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {i : Fin n} (hΓ : Γ.PosDef) (hv : ViolatesLovasz Γ i) :
    pot (Γ.submatrix (nbSwap i) (nbSwap i)) < 3 / 4 * pot Γ := by
  have hi : i.val + 1 ≤ n + 1 := by omega
  have after := det_lead_succ (gsSq_ne_zero (hΓ.submatrix (nbSwap i).injective)) hi
  have before := det_lead_succ (gsSq_ne_zero hΓ) hi
  rw [det_lead_nbSwap Γ i (Nat.le_of_succ_le hi) (Nat.lt_succ_self _).ne,
    show (⟨i.val, hi⟩ : Fin (n + 1)) = i.castSucc from rfl, gsSq_nbSwap hΓ.isHermitian.isSymm
      (gsSq_ne_zero hΓ)] at after
  rw [show (⟨i.val, hi⟩ : Fin (n + 1)) = i.castSucc from rfl] at before
  have reduced : (lead (Γ.submatrix (nbSwap i) (nbSwap i)) hi).det < 3 / 4 * (lead Γ hi).det := by
    rw [after, before, mul_left_comm]
    exact mul_lt_mul_of_pos_left (by unfold ViolatesLovasz at hv; linarith) (det_lead_pos hΓ (Nat.le_of_succ_le hi))
  have unchanged : ∏ k ∈ Finset.univ.erase i.castSucc,
      (lead (Γ.submatrix (nbSwap i) (nbSwap i)) (Nat.succ_le_of_lt k.isLt)).det =
      ∏ k ∈ Finset.univ.erase i.castSucc, (lead Γ (Nat.succ_le_of_lt k.isLt)).det :=
    Finset.prod_congr rfl fun k hk => det_lead_nbSwap Γ i _ fun h =>
      (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
  rw [pot, pot, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc), ← mul_assoc, unchanged]
  exact mul_lt_mul_of_pos_right reduced (Finset.prod_pos fun k _ => det_lead_pos hΓ _)

omit [TrivialStar K] in
theorem one_le_pot {M : Matrix (Fin n) (Fin n) ℤ} (hM : (M.map (Int.cast : ℤ → K)).PosDef) :
    1 ≤ pot (M.map (Int.cast : ℤ → K)) :=
  Finset.one_le_prod₀ fun k _ => one_le_det_lead hM (Nat.succ_le_of_lt k.isLt)

end NRLLL

/-
lattices: a Lean 4 formalization of four papers on lattice problems and lattice-based cryptography
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

The comments of the Lean files and the documents of this product quote statements and sentences of the papers named
in README.md, which lie in the folder papers/. The papers are included under the Apache License, Version 2.0.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set, fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 mhuisi). None of these dependencies is included in this product.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
