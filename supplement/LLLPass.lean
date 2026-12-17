/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted and modified for the noisy recovery project from
https://github.com/anthropics/formal-math/tree/main/lattices
(PaperDetails/Common, proof/QLStatement/Base, proof/QL/{LinAlg,Comb,Lattice/Reduce}).
Only the elementary algebra and LLL lemmas are retained, without QL's tactics,
statement infrastructure or machine. See LLLGram.lean for license and notice.
-/
import LLLGram

/-! LLL row updates, reducedness, swap potential, pass count and coefficient invariants. -/

namespace NRLLL

open Matrix

section
variable {n : ℕ} {K : Type*} [Field K]

variable [LinearOrder K]

/-- A basis is size-reduced (paper 1, A.1) if all `|μⱼᵢ| ≤ 1/2`. -/
def IsSizeReduced {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) : Prop := ∀ j i, |gsMu Γ j i| ≤ 1 / 2

/-- [LLL82, (1.4) and (1.5)]: size-reduced, and `‖ẽⱼ + μⱼᵢ ẽᵢ‖² ≥ (3/4) ‖ẽᵢ‖²` for neighbors `j = i + 1`. -/
structure IsLLL (Γ : Matrix (Fin n) (Fin n) K) : Prop where
  size : IsSizeReduced Γ
  lovasz : ∀ i j : Fin n, (j : ℕ) = i + 1 → (3 / 4 - gsMu Γ j i ^ 2) * gsSq Γ i ≤ gsSq Γ j

end
/-- The subscripts below `m`, the largest first; they are counted from zero. -/
def LLL.below (d m : ℕ) : List (Fin d) := ((List.finRange d).take m).reverse

namespace LLL

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K]

/-- What the algorithm keeps: the vectors `b_i` (rows, in the coordinates of the given basis), the numbers `μ_ij` (with
`μ_ii = 1` and `μ_ij = 0` for `j > i`) and `B_i = ‖b_i^*‖²`. -/
structure Data (d : ℕ) (K : Type) where
  b : Matrix (Fin d) (Fin d) ℤ
  μ : Matrix (Fin d) (Fin d) K
  B : Fin d → K

namespace Data

variable (s : Data d K)

/-- Step (*) of Fig. 1. -/
def reduce (k l : Fin d) : Data d K :=
  if 1 / 2 < |s.μ k l| then
    let r := round (s.μ k l)
    ⟨s.b.updateRow k (s.b k - r • s.b l), s.μ.updateRow k (s.μ k - (r : K) • s.μ l), s.B⟩
  else s

/-- The test (1.19), for `p = k - 1`. -/
def Short (p k : Fin d) : Prop := s.B k < (3 / 4 - s.μ k p ^ 2) * s.B p

instance (p k : Fin d) : Decidable (s.Short p k) := inferInstanceAs (Decidable (_ < _))

/-- Step (2) of Fig. 1, the formulas (1.22), for `p = k - 1`. -/
def exchange (p k : Fin d) : Data d K :=
  let μ := s.μ k p
  let B := s.B k + μ ^ 2 * s.B p
  let ν := μ * s.B p / B
  let A := s.μ.submatrix (Equiv.swap p k) id
  ⟨s.b.submatrix (Equiv.swap p k) id,
    of fun i j => if j = p then A i k + ν * (A i p - μ * A i k) else if j = k then A i p - μ * A i k else A i j,
    fun j => if j = p then B else if j = k then s.B p * s.B k / B else s.B j⟩

end Data

end LLL
end NRLLL

namespace NRLLL

open Finset

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a g : Fin n → K} {k : Fin n} {r : K}

/-- Siegel's condition along a chain of indices. -/
theorem le_two_pow_mul_of_succ (h : ∀ i j : Fin n, j.1 = i.1 + 1 → g i ≤ 2 * g j) {j i : Fin n} (hji : j ≤ i) :
    g j ≤ 2 ^ ((i : ℕ) - j) * g i := by
  obtain ⟨i, hi⟩ := i
  induction i, (show (j : ℕ) ≤ i from hji) using Nat.le_induction with
  | base => simp
  | succ i hle ih =>
    refine (ih (by omega) hle).trans ?_
    rw [Nat.sub_add_comm hle, pow_succ, mul_assoc]
    gcongr
    exact h _ _ rfl

theorem prod_le_two_pow_mul (h0 : ∀ i, 0 ≤ a i) (le : ∀ i, a i ≤ 2 ^ (i : ℕ) * g i) :
    ∏ i, a i ≤ 2 ^ (n * (n - 1) / 2) * ∏ i, g i := by
  rw [← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => h0 i) fun i _ => le i

end NRLLL

namespace NRLLL

open Finset Matrix

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Γ G : Matrix (Fin n) (Fin n) K}

/-- `‖ẽᵢ‖² ≤ 2 ‖ẽᵢ₊₁‖²` (proof of [LLL82, (1.7)]). -/
theorem IsLLL.gsSq_le_two_mul (h : IsLLL Γ) (h0 : ∀ i, 0 < gsSq Γ i) {i j : Fin n} (e : j.1 = i.1 + 1) :
    gsSq Γ i ≤ 2 * gsSq Γ j := by
  have size := abs_le.1 (h.size j i)
  linarith [h.lovasz i j e, mul_le_mul_of_nonneg_right (sq_le_sq' size.1 size.2) (h0 i).le]

variable [StarRing K] [TrivialStar K]

/-- `‖ẽⱼ‖² ≤ 2^(i-j) ‖ẽᵢ‖²` for `j ≤ i`. -/
theorem IsLLL.gsSq_le (h : IsLLL Γ) (hΓ : Γ.PosDef) {j i : Fin n} (hji : j ≤ i) :
    gsSq Γ j ≤ 2 ^ ((i : ℕ) - j) * gsSq Γ i :=
  le_two_pow_mul_of_succ (fun _ _ => h.gsSq_le_two_mul (gsSq_pos hΓ)) hji

variable {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K}

/-- [LLL82, (1.7)] for the first vector: `‖e₁‖² ≤ 2^(i-1) ‖ẽᵢ‖²`. -/
theorem IsLLL.first_le (h : IsLLL Γ) (hΓ : Γ.PosDef) (i : Fin (n + 1)) : Γ 0 0 ≤ 2 ^ (i : ℕ) * gsSq Γ i := by
  simpa using h.gsSq_le hΓ (Fin.zero_le i)

/-- [LLL82, (1.9)]: `‖e₁‖ ≤ 2^((d-1)/4) covol^(1/d)`, raised to the power `2d`, for `d = n + 1`. -/
theorem IsLLL.first_pow_le (h : IsLLL Γ) (hΓ : Γ.PosDef) :
    Γ 0 0 ^ (n + 1) ≤ 2 ^ ((n + 1) * n / 2) * Γ.det := by
  simpa [det_eq_prod_gsSq (gsSq_ne_zero hΓ)] using prod_le_two_pow_mul (fun _ => hΓ.diag_pos.le) (h.first_le hΓ)

end NRLLL

namespace NRLLL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K} {p k l : Fin d}

private theorem updateRow_add {R : Type} [CommRing R] (M : Matrix (Fin d) (Fin d) R) (c : R) :
    M.updateRow k (M k + c • M l) = transvection k l c * M := by
  ext i j
  rcases eq_or_ne i k with rfl | ne
  · simp
  · simp [updateRow_ne ne, transvection_mul_apply_of_ne _ _ _ _ ne]

private theorem sum_split (ne : p ≠ k) (f : Fin d → K) : ∑ l, f l = f p + f k + ∑ l ∈ (univ.erase p).erase k, f l := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨ne.symm, mem_univ _⟩), add_sum_erase _ _ (mem_univ _)]

theorem rowsGram_exchange :
    rowsGram Γ (s.exchange p k).b = (rowsGram Γ s.b).submatrix (Equiv.swap p k) (Equiv.swap p k) := by
  rfl

variable [LinearOrder K]

/-- The `b_i` are a basis, and (1.2), (1.3) hold: `b_i = ∑_j μ_ij b_j^*` with orthogonal `b_j^*` of squared norms
`B_j`. -/
structure Valid (Γ : Matrix (Fin d) (Fin d) K) (s : Data d K) : Prop where
  unit : IsUnit s.b.det
  upper : ∀ i j, i < j → s.μ i j = 0
  diag : ∀ i, s.μ i i = 1
  pos : ∀ i, 0 < s.B i
  gram : rowsGram Γ s.b = s.μ * diagonal s.B * s.μᵀ

namespace Valid

theorem gram_apply (h : Valid Γ s) (i j) : rowsGram Γ s.b i j = ∑ l, s.μ i l * s.B l * s.μ j l := by
  rw [h.gram, mul_apply]
  simp only [mul_diagonal, transpose_apply]

theorem gsSq_eq (h : Valid Γ s) (i) : gsSq (rowsGram Γ s.b) i = s.B i :=
  h.gram ▸ congrFun (gsSq_ldl ⟨h.upper, h.diag⟩ fun i => (h.pos i).ne') i

theorem gsSq_pos (h : Valid Γ s) (i) : 0 < gsSq (rowsGram Γ s.b) i := h.gsSq_eq i ▸ h.pos i

theorem gsMu_eq (h : Valid Γ s) {i j} (lt : j < i) : gsMu (rowsGram Γ s.b) i j = s.μ i j :=
  h.gram ▸ gsMu_ldl ⟨h.upper, h.diag⟩ (fun i => (h.pos i).ne') lt

theorem posDef [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] (h : Valid Γ s) : (rowsGram Γ s.b).PosDef := by
  have hd : (diagonal s.B).PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [star_trivial, dotProduct]
    simp only [Pi.zero_apply, mulVec_diagonal, mul_left_comm _ (s.B _), ← sq] at *
    exact sum_pos' (fun j _ => mul_nonneg (h.pos j).le (sq_nonneg (x j)))
      ⟨i, mem_univ _, mul_pos (h.pos i) (sq_pos_of_ne_zero hi)⟩
  rw [h.gram]
  have hμ : s.μ.IsLowerUnitriangular := ⟨h.upper, h.diag⟩
  exact hd.conj (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (by rw [hμ.det]; exact isUnit_one)))

end Valid

variable (Γ) in
/-- The data after the initialization. -/
def start : Data d K := ⟨1, 1 + of (gsMu Γ), gsSq Γ⟩

theorem valid_start [StarRing K] [TrivialStar K] (hΓ : Γ.PosDef) : Valid Γ (start Γ) where
  unit := by simp [start]
  upper i j lt := by simp [start, lt.ne, gsMu_eq_zero Γ lt.le]
  diag i := by simp [start, gsMu_eq_zero Γ le_rfl]
  pos := gsSq_pos hΓ
  gram := by simpa [start, rowsGram_eq, ldlU_eq] using! eq_ldlU hΓ.isHermitian.isSymm (gsSq_ne_zero hΓ)

theorem Valid.short_iff {n : ℕ} {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {s} (h : Valid Γ s) {i : Fin n} :
    s.Short i.castSucc i.succ ↔ ViolatesLovasz (rowsGram Γ s.b) i := by
  rw [ViolatesLovasz, h.gsSq_eq, h.gsSq_eq, h.gsMu_eq i.castSucc_lt_succ, Data.Short]

/-- `D` only changes if some `b_i^*` is changed. -/
theorem Valid.pot_congr {t} (h : Valid Γ s) (h' : Valid Γ t) (e : t.B = s.B) :
    pot (rowsGram Γ t.b) = pot (rowsGram Γ s.b) :=
  NRLLL.pot_congr (fun i => (h.gsSq_pos i).ne') fun i => by rw [h.gsSq_eq, h'.gsSq_eq, e]

variable [IsStrictOrderedRing K] in
/-- (1.22) -/
theorem Valid.exchange (h : Valid Γ s) (next : (k : ℕ) = p + 1) : Valid Γ (s.exchange p k) := by
  have lt : p < k := Fin.lt_def.2 (by omega)
  have hp := h.pos p
  have hk := h.pos k
  have new_pos : 0 < s.B k + s.μ k p ^ 2 * s.B p := by positivity
  refine ⟨?_, fun i j ij => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · simpa [Data.exchange, det_permute] using h.unit
  · have upper := h.upper
    have diag := h.diag
    simp only [Data.exchange, of_apply, submatrix_apply, id, Equiv.swap_apply_def]
    grind
  · have upper := h.upper
    have diag := h.diag
    simp only [Data.exchange, of_apply, submatrix_apply, id, Equiv.swap_apply_def]
    grind
  · have := h.pos k
    simp only [Data.exchange]
    split_ifs
    exacts [new_pos, by positivity, h.pos i]
  · ext i j
    rw [rowsGram_exchange, submatrix_apply, h.gram_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    rw [sum_split lt.ne, sum_split lt.ne]
    congr 1
    · simp only [Data.exchange, of_apply, submatrix_apply, id, lt.ne', ite_true, ite_false]
      have ne := new_pos.ne'
      generalize e : s.B k + s.μ k p ^ 2 * s.B p = B at ne ⊢
      field_simp
      rw [← e]
      ring
    · refine sum_congr rfl fun l hl => ?_
      simp only [mem_erase] at hl
      simp [Data.exchange, hl.1, hl.2.1]

variable [FloorRing K]

@[simp] theorem Data.reduce_B : (s.reduce k l).B = s.B := by
  unfold Data.reduce
  split <;> rfl

theorem Data.reduce_b_of_ne {i} (h : i ≠ k) : (s.reduce k l).b i = s.b i := by
  unfold Data.reduce
  split <;> simp [updateRow_ne h]

theorem Data.reduce_μ_of_ne {i} (h : i ≠ k) : (s.reduce k l).μ i = s.μ i := by
  unfold Data.reduce
  split <;> simp [updateRow_ne h]

omit [LinearOrder K] [FloorRing K] in
private theorem map_transvection (r : ℤ) :
    (transvection k l r).map (Int.cast : ℤ → K) = transvection k l (r : K) := by
  ext i j
  simp [transvection, one_apply, single_apply, apply_ite (Int.cast : ℤ → K)]

/-- Step (*) multiplies the vectors `b_i` and the rows of `μ` by the same integral matrix. -/
theorem Data.reduce_eq (s : Data d K) (k l) :
    ∃ r : ℤ, s.reduce k l = ⟨transvection k l r * s.b, (transvection k l r).map (↑) * s.μ, s.B⟩ := by
  unfold Data.reduce
  split_ifs
  · exact ⟨-round (s.μ k l), by simp only [← updateRow_add, map_transvection, Int.cast_neg, neg_smul, sub_eq_add_neg]⟩
  · exact ⟨0, by simp⟩

omit [FloorRing K] in
/-- An integer multiple of `b_l` is added to a later `b_k`, and the same multiple of row `l` of `μ` to row `k`. -/
theorem Valid.addRow (h : Valid Γ s) (lt : l < k) (r : ℤ) :
    Valid Γ ⟨s.b.updateRow k (s.b k + r • s.b l), s.μ.updateRow k (s.μ k + (r : K) • s.μ l), s.B⟩ := by
  refine ⟨?_, fun i j ij => ?_, fun i => ?_, h.pos, ?_⟩
  · simpa only [updateRow_add, det_mul, det_transvection_of_ne _ _ lt.ne', one_mul] using h.unit
  · rcases eq_or_ne i k with rfl | ne
    · simp [h.upper _ _ ij, h.upper _ _ (lt.trans ij)]
    · simp [updateRow_ne ne, h.upper _ _ ij]
  · rcases eq_or_ne i k with rfl | ne
    · simp [h.diag, h.upper _ _ lt]
    · simp [updateRow_ne ne, h.diag]
  · simp only [updateRow_add]
    rw [rowsGram_mul, h.gram]
    simp only [rowsGram_eq, Int.coe_castRingHom, map_transvection, transpose_mul, Matrix.mul_assoc]

theorem Valid.reduce (h : Valid Γ s) (lt : l < k) : Valid Γ (s.reduce k l) := by
  unfold Data.reduce
  split_ifs
  · simpa only [Int.cast_neg, neg_smul, ← sub_eq_add_neg] using h.addRow lt (-round (s.μ k l))
  · exact h

theorem Valid.reduce_μ_of_lt (h : Valid Γ s) {j} (lt : l < j) : (s.reduce k l).μ k j = s.μ k j := by
  unfold Data.reduce
  split_ifs <;> simp [h.upper _ _ lt]

/-- Step (*) for the members `l` of a list in turn. -/
abbrev Data.sweep (s : Data d K) (k : Fin d) (v : List (Fin d)) : Data d K := v.foldl (·.reduce k) s

theorem below_succ {m : ℕ} (h : m < d) : below d (m + 1) = ⟨m, h⟩ :: below d m := by
  simp [below, List.take_succ_eq_append_getElem (show m < (List.finRange d).length by simpa)]

theorem lt_of_mem_below {m : ℕ} (h : l ∈ below d m) : (l : ℕ) < m := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 h)
  simp only [List.length_take, lt_min_iff] at hi
  simpa using hi.1

theorem length_below_le {m : ℕ} : (below d m).length ≤ m := by simp [below]

theorem Data.sweep_B (v) : (s.sweep k v).B = s.B := by induction v generalizing s <;> simp [*]

theorem Data.sweep_of_ne {i} (h : i ≠ k) (v) : (s.sweep k v).b i = s.b i ∧ (s.sweep k v).μ i = s.μ i := by
  induction v generalizing s <;> simp [Data.reduce_b_of_ne h, Data.reduce_μ_of_ne h, *]

theorem Valid.sweep (h : Valid Γ s) {v} (hv : ∀ l ∈ v, l < k) : Valid Γ (s.sweep k v) := by
  induction v generalizing s with
  | nil => exact h
  | cons l v ih => exact ih (h.reduce (hv _ (.head _))) fun _ m => hv _ (.tail _ m)

end NRLLL.LLL

namespace NRLLL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K}
  {p k l : Fin d} {C : K}

/-! ## The data that occur in a run -/

/-- The data at any point of the algorithm. -/
inductive Occurs (Γ : Matrix (Fin d) (Fin d) K) : Data d K → Prop
  | start : Occurs Γ (start Γ)
  | reduce {s : Data d K} {k l : Fin d} : Occurs Γ s → l < k → Occurs Γ (s.reduce k l)
  | exchange {s : Data d K} {p k : Fin d} : Occurs Γ s → (k : ℕ) = p + 1 → s.Short p k → Occurs Γ (s.exchange p k)

theorem Occurs.sweep (h : Occurs Γ s) {v} (hv : ∀ l ∈ v, l < k) : Occurs Γ (s.sweep k v) := by
  induction v generalizing s with
  | nil => exact h
  | cons l v ih => exact ih (h.reduce (hv _ (.head _))) fun _ m => hv _ (.tail _ m)

variable [IsStrictOrderedRing K]

section
variable [StarRing K] [TrivialStar K]

theorem Occurs.valid (hΓ : Γ.PosDef) (h : Occurs Γ s) : Valid Γ s := by
  induction h with
  | start => exact valid_start hΓ
  | reduce _ lt ih => exact ih.reduce lt
  | exchange _ next _ ih => exact ih.exchange next

private theorem exists_neighbors {n : ℕ} {p k : Fin (n + 1)} (next : (k : ℕ) = p + 1) :
    ∃ i : Fin n, p = i.castSucc ∧ k = i.succ := ⟨⟨p, by omega⟩, rfl, Fin.ext next⟩

/-- `max ‖b_i^*‖²` is nonincreasing. -/
theorem Occurs.B_le (hΓ : Γ.PosDef) (h : Occurs Γ s) (hC : ∀ i, gsSq Γ i ≤ C) (i) :
    s.B i ≤ C := by
  induction h generalizing i with
  | start => exact hC i
  | reduce _ _ ih => simpa using ih i
  | @exchange s p k h _ short ih =>
    have valid := h.valid hΓ
    have hp := valid.pos p
    have hk := valid.pos k
    have component : 0 ≤ s.μ k p ^ 2 * s.B p := by positivity
    simp only [Data.exchange]
    split_ifs
    · linarith [show s.B k < _ from short, ih p, valid.pos p]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [ih p, valid.pos p, valid.pos k]
    · exact ih i

end

/-! ## Cases 1 and 2 -/

/-- (1.16) and (1.17); the subscript `k` is counted from zero. -/
structure Situation (s : Data d K) (k : ℕ) : Prop where
  size : ∀ i j : Fin d, j < i → (i : ℕ) < k → |s.μ i j| ≤ 1 / 2
  long : ∀ i j : Fin d, (j : ℕ) = i + 1 → (j : ℕ) < k → ¬s.Short i j

theorem Valid.abs_reduce_le (h : Valid Γ s) : |(s.reduce k l).μ k l| ≤ 1 / 2 := by
  unfold Data.reduce
  split_ifs with c
  · simpa [h.diag] using abs_sub_round (s.μ k l)
  · exact not_lt.1 c

/-- Step (*) for `l = m - 1, …, 0` achieves `|μ_kj| ≤ 1/2` for `j < m` and leaves the other `μ_kj` unchanged. -/
theorem Valid.sweep_below {m : ℕ} (hm : m ≤ k) (h : Valid Γ s) (j : Fin d) :
    ((j : ℕ) < m → |(s.sweep k (below d m)).μ k j| ≤ 1 / 2) ∧ (m ≤ j → (s.sweep k (below d m)).μ k j = s.μ k j) := by
  induction m generalizing s with
  | zero => simp [below]
  | succ m ih =>
    have lt : (⟨m, by omega⟩ : Fin d) < k := hm
    obtain ⟨small, same⟩ := ih (by omega) (h.reduce lt)
    rw [below_succ (by omega), Data.sweep, List.foldl_cons]
    refine ⟨fun hj => ?_, fun hj => (same (by omega)).trans (h.reduce_μ_of_lt hj)⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | c
    · exact same le_rfl ▸ h.abs_reduce_le
    · exact small c

omit [IsStrictOrderedRing K] in
theorem Situation.reduce {m} (h : Situation s m) (hk : m ≤ k) : Situation (s.reduce k l) m := by
  have row {i : Fin d} (lt : (i : ℕ) < m) : (s.reduce k l).μ i = s.μ i := Data.reduce_μ_of_ne fun e => by omega
  exact ⟨fun i j ji lt => row lt ▸ h.size i j ji lt, fun i j e lt => by
    simpa [Data.Short, row lt] using h.long i j e lt⟩

omit [FloorRing K] [IsStrictOrderedRing K] in
/-- Case 1. -/
theorem Situation.exchange (h : Situation s k) (next : (k : ℕ) = p + 1) : Situation (s.exchange p k) p := by
  have fixed {i : Fin d} (lt : (i : ℕ) < p) : i ≠ p ∧ i ≠ k := ⟨fun e => by omega, fun e => by omega⟩
  have entry {i j : Fin d} (hi : (i : ℕ) < p) (hj : (j : ℕ) < p) : (s.exchange p k).μ i j = s.μ i j := by
    simp [Data.exchange, fixed hj, Equiv.swap_apply_of_ne_of_ne (fixed hi).1 (fixed hi).2]
  have norm {i : Fin d} (hi : (i : ℕ) < p) : (s.exchange p k).B i = s.B i := by simp [Data.exchange, fixed hi]
  refine ⟨fun i j ji lt => entry lt (lt_trans ji lt) ▸ h.size i j ji (by omega), fun i j e lt => ?_⟩
  rw [Data.Short, entry lt (by omega), norm lt, norm (by omega)]
  exact h.long i j e (by omega)

/-- Case 2. -/
theorem Situation.sweep (h : Situation s k) (valid : Valid Γ s) (next : (k : ℕ) = p + 1) (size : |s.μ k p| ≤ 1 / 2)
    (long : ¬s.Short p k) : Situation (s.sweep k (below d p)) (k + 1) := by
  have last := valid.sweep_below (m := p) (k := k) (by omega)
  have same := (last p).2 le_rfl
  refine ⟨fun i j ji lt => ?_, fun i j e lt => ?_⟩
  · rcases eq_or_ne i k with rfl | ne
    · rcases eq_or_ne j p with rfl | ne
      · exact same ▸ size
      · exact (last j).1 (by omega)
    · rw [(Data.sweep_of_ne ne _).2]
      exact h.size i j ji (by omega)
  · rw [Data.Short, Data.sweep_B]
    rcases eq_or_ne j k with rfl | ne
    · obtain rfl : i = p := Fin.ext (by omega)
      exact same ▸ long
    · rw [(Data.sweep_of_ne ne _).2]
      exact h.long i j e (by omega)

omit [FloorRing K] in
/-- If `k = n + 1`, then the basis is reduced. -/
theorem Situation.isLLL {m} (h : Situation s m) (valid : Valid Γ s) (hm : d ≤ m) : IsLLL (rowsGram Γ s.b) := by
  refine ⟨fun i j => ?_, fun i j e => ?_⟩
  · rcases lt_or_ge j i with lt | le
    · exact valid.gsMu_eq lt ▸ h.size i j lt (by omega)
    · simp [gsMu_eq_zero _ le]
  · rw [valid.gsSq_eq, valid.gsSq_eq, valid.gsMu_eq (Fin.lt_def.2 (by omega))]
    exact not_lt.1 (h.long i j e (by omega))

/-- From one situation to the next. -/
inductive Pass : Data d K × ℕ → Data d K × ℕ → Prop
  | first {s : Data d K} : 0 < d → Pass (s, 0) (s, 1)
  | one {s : Data d K} {p k : Fin d} : (k : ℕ) = p + 1 → (s.reduce k p).Short p k →
      Pass (s, k) ((s.reduce k p).exchange p k, p)
  | two {s : Data d K} {p k : Fin d} : (k : ℕ) = p + 1 → ¬(s.reduce k p).Short p k →
      Pass (s, k) ((s.reduce k p).sweep k (below d p), k + 1)

variable {x y : Data d K × ℕ}

omit [IsStrictOrderedRing K] in
theorem Pass.occurs (h : Pass x y) (hx : Occurs Γ x.1) : Occurs Γ y.1 := by
  cases h with
  | first => exact hx
  | one next short => exact (hx.reduce (Fin.lt_def.2 (by omega))).exchange next short
  | two next => exact (hx.reduce (Fin.lt_def.2 (by omega))).sweep fun l hl => by have := lt_of_mem_below hl; omega

theorem Pass.situation (h : Pass x y) (valid : Valid Γ x.1) (hx : Situation x.1 x.2) : Situation y.1 y.2 := by
  cases h with
  | first => exact ⟨fun i j ji lt => by omega, fun i j e lt => by omega⟩
  | one next => exact (hx.reduce le_rfl).exchange next
  | two next long =>
    exact (hx.reduce le_rfl).sweep (valid.reduce (Fin.lt_def.2 (by omega))) next valid.abs_reduce_le long

/-! ## (1.23): the number of passes -/

/-- A bound for the number of times that case 1 can still occur, if `m` is a lower bound for `D`. -/
noncomputable def swapsLeft (Γ : Matrix (Fin d) (Fin d) K) (m : K) (s : Data d K) : ℕ :=
  sInf {c | pot (rowsGram Γ s.b) < m * (4 / 3) ^ c}

/-- A bound for the number of passes that remain: case 2 occurs at most `d - k` times more than case 1. -/
noncomputable def passesLeft (Γ : Matrix (Fin d) (Fin d) K) (m : K) (x : Data d K × ℕ) : ℕ :=
  2 * swapsLeft Γ m x.1 + (d - x.2)

variable [StarRing K] [TrivialStar K]

omit [FloorRing K] in
/-- In case 1, `D` is reduced by a factor `< 3/4`. -/
theorem Valid.pot_exchange (h : Valid Γ s) (next : (k : ℕ) = p + 1) (short : s.Short p k) :
    pot (rowsGram Γ (s.exchange p k).b) < 3 / 4 * pot (rowsGram Γ s.b) := by
  obtain _ | n := d
  · exact k.elim0
  obtain ⟨i, rfl, rfl⟩ := exists_neighbors next
  rw [rowsGram_exchange]
  exact pot_nbSwap_lt h.posDef (h.short_iff.1 short)

theorem Pass.passesLeft_lt (h : Pass x y) (valid : Valid Γ x.1) {m : K} (hm : 0 < m)
    (low : m ≤ pot (rowsGram Γ x.1.b)) : passesLeft Γ m y < passesLeft Γ m x := by
  cases h with
  | first => simp only [passesLeft]; omega
  | @one s p k next short =>
    have reduced := valid.reduce (k := k) (l := p) (Fin.lt_def.2 (by omega))
    have drop := reduced.pot_exchange next short
    rw [valid.pot_congr reduced Data.reduce_B] at drop
    obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (pot (rowsGram Γ s.b) / m) (show (1 : K) < 4 / 3 by norm_num)
    have bound : pot (rowsGram Γ s.b) < m * (4 / 3) ^ swapsLeft Γ m s :=
      Nat.sInf_mem (s := {c | pot (rowsGram Γ s.b) < m * (4 / 3) ^ c}) ⟨c, (div_lt_iff₀' hm).1 hc⟩
    obtain ⟨c, e⟩ : ∃ c, swapsLeft Γ m s = c + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun e => low.not_gt (by simpa [e] using bound)
    have fewer : swapsLeft Γ m ((s.reduce k p).exchange p k) ≤ c :=
      Nat.sInf_le (drop.trans (by rw [e, pow_succ] at bound; linarith))
    simp only [passesLeft]
    omega
  | @two s p k next =>
    have swept := (valid.reduce (k := k) (l := p) (Fin.lt_def.2 (by omega))).sweep (k := k) (v := below d p)
      fun l hl => by have := lt_of_mem_below hl; omega
    simp only [passesLeft, swapsLeft, valid.pot_congr swept (by simp [Data.sweep_B])]
    omega

/-- What holds in each situation of a run. -/
structure Reached (Γ : Matrix (Fin d) (Fin d) K) (x : Data d K × ℕ) : Prop where
  occurs : Occurs Γ x.1
  situation : Situation x.1 x.2

omit [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] in
theorem reached_start : Reached Γ (start Γ, 1) := ⟨.start, fun i j ji lt => by omega, fun i j e lt => by omega⟩

theorem Reached.pass (h : Reached Γ x) (hΓ : Γ.PosDef) (pass : Pass x y) : Reached Γ y :=
  ⟨pass.occurs h.occurs, pass.situation (h.occurs.valid hΓ) h.situation⟩

theorem Reached.run (h : Reached Γ x) (hΓ : Γ.PosDef) (run : Relation.ReflTransGen Pass x y) :
    Reached Γ y := by
  induction run with
  | refl => exact h
  | tail _ pass ih => exact ih.pass hΓ pass

end NRLLL.LLL

namespace NRLLL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] [IsStrictOrderedRing K] [StarRing K]
  [TrivialStar K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K} {p k l : Fin d} {C : K} {x y : Data d K × ℕ}

/-- The bound `n B^(n-1)` in (1.34), which also bounds the `n B^j` of (1.33); both are stated for the squares. -/
def coefBound (d : ℕ) (C : K) : K := d * C ^ (d - 1)

/-- (1.30) and (1.34). -/
structure Sized (Γ : Matrix (Fin d) (Fin d) K) (C : K) (x : Data d K × ℕ) : Prop where
  rows : ∀ i : Fin d, (i : ℕ) ≠ x.2 → rowsGram Γ x.1.b i i ≤ d * C
  coef : ∀ i j : Fin d, (i : ℕ) = x.2 → j < i → x.1.μ i j ^ 2 ≤ 4 ^ (d - 1 - x.2) * coefBound d C

/-- The hypotheses of (1.26), in the form of (1.38): the Gram matrix is integral, and `‖b_i‖² ≤ C`. -/
structure Integral (Γ : Matrix (Fin d) (Fin d) K) (C : K) : Prop where
  posDef : Γ.PosDef
  int : ∃ G : Matrix (Fin d) (Fin d) ℤ, Γ = G.map (↑)
  diag : ∀ i, Γ i i ≤ C
  one_le : 1 ≤ C

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

theorem valid (h : Occurs Γ s) : Valid Γ s := h.valid hΓ.posDef

theorem B_le (h : Occurs Γ s) (i) : s.B i ≤ C :=
  h.B_le hΓ.posDef (fun i => (gsSq_le_diag hΓ.posDef i).trans (hΓ.diag i)) i

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
theorem exists_gram (b) : ∃ M : Matrix (Fin d) (Fin d) ℤ, rowsGram Γ b = M.map (↑) :=
  have ⟨G, e⟩ := hΓ.int
  ⟨_, e ▸ rowsGram_intCast G b⟩

omit [FloorRing K] in
/-- `d_i ≥ 1` -/
theorem one_le_minor (h : Valid Γ s) {m} (hm : m ≤ d) : 1 ≤ (lead (rowsGram Γ s.b) hm).det := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  exact e ▸ one_le_det_lead (e ▸ h.posDef) hm

omit [FloorRing K] in
/-- `D ≥ 1` -/
theorem one_le_pot (h : Valid Γ s) : 1 ≤ pot (rowsGram Γ s.b) := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  exact e ▸ NRLLL.one_le_pot (e ▸ h.posDef)

/-- `d_i ≤ B^i` -/
theorem minor_le (h : Occurs Γ s) {m} (hm : m ≤ d) : (lead (rowsGram Γ s.b) hm).det ≤ C ^ m := by
  have valid := hΓ.valid h
  rw [det_lead fun i => (valid.gsSq_pos i).ne']
  calc _ ≤ ∏ _i : Fin m, C := prod_le_prod₀ (fun i _ => (valid.gsSq_pos _).le) fun i _ => valid.gsSq_eq _ ▸ hΓ.B_le h _
    _ = C ^ m := by simp

/-- (1.35) -/
theorem μ_sq_le (h : Occurs Γ s) {i j : Fin d} (lt : j < i) : s.μ i j ^ 2 ≤ C ^ (j : ℕ) * rowsGram Γ s.b i i := by
  have valid := hΓ.valid h
  have quotient := det_lead_succ (fun i => (valid.gsSq_pos i).ne') j.2
  have component := gsMu_sq_mul_gsSq_le valid.posDef lt
  rw [valid.gsMu_eq lt] at component
  calc s.μ i j ^ 2 ≤ s.μ i j ^ 2 * (lead (rowsGram Γ s.b) j.2).det :=
        le_mul_of_one_le_right (sq_nonneg _) (hΓ.one_le_minor valid _)
    _ = (lead (rowsGram Γ s.b) j.2.le).det * (s.μ i j ^ 2 * gsSq (rowsGram Γ s.b) j) := by rw [quotient]; ring
    _ ≤ C ^ (j : ℕ) * rowsGram Γ s.b i i := by
      exact mul_le_mul (hΓ.minor_le h _) component
        (mul_nonneg (sq_nonneg _) (valid.gsSq_pos _).le)
        (pow_nonneg (zero_le_one.trans hΓ.one_le) _)

/-- (1.33), with `n B^(n-1)` for `n B^j`, follows from (1.30). -/
theorem μ_sq_le_coefBound (h : Occurs Γ s) {i j : Fin d} (lt : j < i) (row : rowsGram Γ s.b i i ≤ d * C) :
    s.μ i j ^ 2 ≤ coefBound d C := by
  have := hΓ.one_le
  calc s.μ i j ^ 2 ≤ C ^ (j : ℕ) * (d * C) := (hΓ.μ_sq_le h lt).trans (by gcongr)
    _ = d * C ^ (j + 1 : ℕ) := by ring
    _ ≤ d * C ^ (d - 1) := by gcongr; omega

/-- A bound for the `μ_ij` gives a bound for `‖b_i‖²`; so (1.30) for `i < k` follows from (1.32), and (1.31) from
(1.34). -/
theorem row_le (h : Occurs Γ s) {i : Fin d} {A : K} (one : 1 ≤ A) (hA : ∀ j < i, s.μ i j ^ 2 ≤ A) :
    rowsGram Γ s.b i i ≤ d * (A * C) := by
  have valid := hΓ.valid h
  have coef (j) : s.μ i j ^ 2 ≤ A := by
    rcases lt_trichotomy j i with lt | rfl | lt
    exacts [hA j lt, by simpa [valid.diag], by simpa [valid.upper _ _ lt] using zero_le_one.trans one]
  calc rowsGram Γ s.b i i = ∑ j, s.μ i j ^ 2 * s.B j := by simp only [valid.gram_apply, sq, mul_right_comm]
    _ ≤ ∑ _j : Fin d, A * C := sum_le_sum fun j _ =>
      mul_le_mul (coef j) (hΓ.B_le h j) (valid.pos j).le (zero_le_one.trans one)
    _ = d * (A * C) := by simp

end Integral

omit [StarRing K] [TrivialStar K] in
/-- (1.36): step (*) at most doubles the maximum of the `|μ_kj|`. -/
theorem Valid.reduce_sq_le (h : Valid Γ s) (size : ∀ j < l, |s.μ l j| ≤ 1 / 2) (lt : l < k) {A : K} (one : 1 ≤ A)
    (hA : ∀ j < k, s.μ k j ^ 2 ≤ A) (j) (hj : j < k) : (s.reduce k l).μ k j ^ 2 ≤ 4 * A := by
  have old := hA j hj
  rcases lt_trichotomy j l with c | rfl | c
  · unfold Data.reduce
    split_ifs with large
    swap
    · linarith
    have round_le : |(round (s.μ k l) : K)| ≤ 2 * |s.μ k l| := by
      have := abs_sub_abs_le_abs_sub (round (s.μ k l) : K) (s.μ k l)
      linarith [abs_sub_round (s.μ k l), abs_sub_comm (s.μ k l) (round (s.μ k l))]
    have new_le : |s.μ k j - round (s.μ k l) * s.μ l j| ≤ |s.μ k j| + |s.μ k l| :=
      calc _ ≤ |s.μ k j| + |(round (s.μ k l) : K)| * |s.μ l j| := abs_mul (_ : K) _ ▸ abs_sub ..
        _ ≤ |s.μ k j| + 2 * |s.μ k l| * (1 / 2) := by gcongr; exact size j c
        _ = |s.μ k j| + |s.μ k l| := by ring
    calc _ = |s.μ k j - round (s.μ k l) * s.μ l j| ^ 2 := by simp
      _ ≤ (|s.μ k j| + |s.μ k l|) ^ 2 := by gcongr
      _ ≤ 2 * (|s.μ k j| ^ 2 + |s.μ k l| ^ 2) := add_sq_le
      _ ≤ 4 * A := by rw [sq_abs, sq_abs]; linarith [hA l lt]
  · have := abs_le.1 (h.abs_reduce_le (k := k) (l := j))
    linarith [sq_le_sq' this.1 this.2]
  · rw [h.reduce_μ_of_lt c]
    linarith

omit [StarRing K] [TrivialStar K] in
theorem Valid.sweep_sq_le (h : Valid Γ s) (situation : Situation s k) {v} (hv : ∀ l ∈ v, l < k) {A : K} (one : 1 ≤ A)
    (hA : ∀ j < k, s.μ k j ^ 2 ≤ A) (j) (hj : j < k) : (s.sweep k v).μ k j ^ 2 ≤ 4 ^ v.length * A := by
  induction v generalizing s A with
  | nil => simpa using hA j hj
  | cons l v ih =>
    have lt := hv l (.head _)
    have := ih (h.reduce lt) (situation.reduce le_rfl) (fun _ m => hv _ (.tail _ m)) (A := 4 * A) (by linarith)
      (h.reduce_sq_le (fun j jl => situation.size l j jl lt) lt one hA)
    rwa [List.length_cons, pow_succ _ v.length, mul_assoc]

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

omit [FloorRing K] [TrivialStar K] in
theorem one_le_coefBound (i : Fin d) : 1 ≤ coefBound d C :=
  one_le_mul_of_one_le_of_one_le (mod_cast i.pos) (one_le_pow₀ hΓ.one_le)

theorem sized_start : Sized Γ C (start Γ, 1) := by
  have rows (i : Fin d) : rowsGram Γ (start Γ).b i i ≤ d * C :=
    calc _ = Γ i i := by simp [start, rowsGram_eq]
      _ ≤ d * C := (hΓ.diag i).trans (le_mul_of_one_le_left (zero_le_one.trans hΓ.one_le) (mod_cast i.pos))
  exact ⟨fun i _ => rows i, fun i j _ lt => (hΓ.μ_sq_le_coefBound .start lt (rows i)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))⟩

/-- (1.30), for `i < k`, is trivial from (1.32). -/
theorem row_le_of_situation (h : Occurs Γ s) {m} (situation : Situation s m) {i : Fin d} (hi : (i : ℕ) < m) :
    rowsGram Γ s.b i i ≤ d * C := by
  refine (hΓ.row_le h le_rfl fun j lt => ?_).trans_eq (by rw [one_mul])
  have := abs_le.1 (situation.size i j lt hi)
  linarith [sq_le_sq' this.1 this.2]

omit [LinearOrder K] [FloorRing K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] hΓ in
private theorem rowsGram_self_congr {B B' : Matrix (Fin d) (Fin d) ℤ} {i} (h : B i = B' i) :
    rowsGram Γ B i i = rowsGram Γ B' i i  := by
  change (fun x : Fin d → ℤ => ((fun a => (x a : K)) ᵥ* Γ) ⬝ᵥ fun a => (x a : K)) (B i) = _
  rw [h]
  rfl

/-- At the end of case 2, the new values for `μ_kj` are the old values of `μ_(k+1)j`. -/
private theorem sized_succ {t} {m} (h : Sized Γ C (s, m)) (ht : Occurs Γ t) (situation : Situation t (m + 1))
    (same : ∀ i : Fin d, m < (i : ℕ) → t.b i = s.b i) : Sized Γ C (t, m + 1) := by
  have later (i : Fin d) (hi : m < (i : ℕ)) : rowsGram Γ t.b i i ≤ d * C := by
    rw [rowsGram_self_congr (same i hi)]
    exact h.rows i hi.ne'
  refine ⟨fun i hi => ?_, fun i j hi lt => (hΓ.μ_sq_le_coefBound ht lt (later i (by simp at hi; omega))).trans
    (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))⟩
  rcases lt_or_ge m i with c | c
  exacts [later i c, hΓ.row_le_of_situation ht situation (by omega)]

/-- After (1.18) is achieved. -/
private theorem reduce_sq_le (h : Occurs Γ s) (situation : Situation s k) (sized : Sized Γ C (s, k))
    (next : (k : ℕ) = p + 1) (j) (hj : j < k) : (s.reduce k p).μ k j ^ 2 ≤ 4 ^ (d - 1 - p) * coefBound d C := by
  have lt : p < k := Fin.lt_def.2 (by omega)
  have := (hΓ.valid h).reduce_sq_le (fun j jl => situation.size p j jl lt) lt
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hΓ.one_le_coefBound k)) (sized.coef k · rfl) j hj
  rwa [← mul_assoc, ← pow_succ', show d - 1 - k + 1 = d - 1 - p by omega] at this

/-- Every time we arrive at the situation described by (1.16) and (1.17), (1.30) and (1.34) are satisfied. -/
theorem sized (pass : Pass x y) (h : Occurs Γ x.1) (situation : Situation x.1 x.2) (sized : Sized Γ C x) :
    Sized Γ C y := by
  have occurs := pass.occurs h
  have situation' := pass.situation (hΓ.valid h) situation
  cases pass with
  | first => exact hΓ.sized_succ sized occurs situation' fun _ _ => rfl
  | two next =>
    exact hΓ.sized_succ sized occurs situation' fun i hi => by
      rw [(Data.sweep_of_ne (Fin.ne_of_gt hi) _).1, Data.reduce_b_of_ne (Fin.ne_of_gt hi)]
  | @one s p k next =>
    refine ⟨fun i hi => ?_, fun i j hi lt => ?_⟩
    · have ne : Equiv.swap p k i ≠ k := fun e => hi (congrArg _ ((Equiv.swap p k).injective (by simpa using e)))
      have := sized.rows _ (Fin.val_ne_iff.2 ne)
      rwa [rowsGram_exchange, submatrix_apply, rowsGram_self_congr (Data.reduce_b_of_ne ne)]
    · obtain rfl : i = p := Fin.ext hi
      have jk : j < k := Fin.lt_def.2 (by omega)
      simpa [Data.exchange, lt.ne, jk.ne] using hΓ.reduce_sq_le h situation sized next j jk

end Integral

/-- The bound for the `μ_ij` that holds throughout the course of the algorithm. -/
def Tame (C : K) (s : Data d K) : Prop := ∀ i j : Fin d, j < i → s.μ i j ^ 2 ≤ 4 ^ (d - 1) * coefBound d C

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

/-- The rows other than `k`, by (1.32) and (1.33). -/
private theorem tame {t : Data d K} {m} (h : Occurs Γ s) (sized : Sized Γ C (s, m))
    (same : ∀ i : Fin d, (i : ℕ) ≠ m → t.μ i = s.μ i)
    (row : ∀ i j : Fin d, (i : ℕ) = m → j < i → t.μ i j ^ 2 ≤ 4 ^ (d - 1) * coefBound d C) :
    Tame C t := fun i j lt => by
  rcases eq_or_ne (i : ℕ) m with e | ne
  · exact row i j e lt
  · exact same i ne ▸ (hΓ.μ_sq_le_coefBound h lt (sized.rows i ne)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))

theorem tame_of_sized (h : Occurs Γ x.1) (sized : Sized Γ C x) : Tame C x.1 :=
  hΓ.tame h sized (fun _ _ => rfl) fun i j e lt => (sized.coef i j e lt).trans (by
    have := hΓ.one_le_coefBound i
    gcongr ?_ * _
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))

/-- The maximum of the `|μ_kj|` is at most doubled when (1.18) is achieved, and for at most `k - 2` values of `l`. -/
theorem tame_sweep (h : Occurs Γ s) (situation : Situation s k) (sized : Sized Γ C (s, k)) (next : (k : ℕ) = p + 1)
    {v : List (Fin d)} (hv : ∀ l ∈ v, l < k) (length : v.length ≤ p) : Tame C ((s.reduce k p).sweep k v) := by
  refine hΓ.tame h sized (fun i ne => ?_) fun i j e lt => ?_
  · rw [(Data.sweep_of_ne (Fin.val_ne_iff.1 ne) _).2, Data.reduce_μ_of_ne (Fin.val_ne_iff.1 ne)]
  obtain rfl : i = k := Fin.ext e
  have one := hΓ.one_le_coefBound i
  calc _ ≤ 4 ^ v.length * (4 ^ (d - 1 - p) * coefBound d C) :=
        ((hΓ.valid h).reduce (Fin.lt_def.2 (by omega))).sweep_sq_le (situation.reduce le_rfl) hv
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) one) (hΓ.reduce_sq_le h situation sized next) j lt
    _ = 4 ^ (v.length + (d - 1 - p)) * coefBound d C := by ring
    _ ≤ 4 ^ (d - 1) * coefBound d C := by gcongr; exacts [by norm_num, by omega]

/-- `‖b_i‖² ≤ n² (4B)^n` -/
theorem row_le_of_tame (h : Occurs Γ s) (tame : Tame C s) (i) : rowsGram Γ s.b i i ≤ d ^ 2 * (4 * C) ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  calc _ ≤ (n + 1 : ℕ) * (4 ^ n * coefBound (n + 1) C * C) :=
        hΓ.row_le h (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hΓ.one_le_coefBound i)) (tame i)
    _ = (n + 1 : ℕ) ^ 2 * (4 ^ n * C ^ (n + 1)) := by rw [coefBound, Nat.add_sub_cancel]; ring
    _ ≤ (n + 1 : ℕ) ^ 2 * (4 ^ (n + 1) * C ^ (n + 1)) := by
      have := hΓ.one_le
      gcongr <;> norm_num
    _ = _ := by rw [mul_pow]

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- By (1.27), `d_(i-1) ‖b_i^*‖²` is an integer. -/
theorem exists_minor_mul_B (h : Valid Γ s) (i : Fin d) : ∃ z : ℤ, (lead (rowsGram Γ s.b) i.2.le).det * s.B i = z := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  rw [← h.gsSq_eq, ← det_lead_succ (fun i => (h.gsSq_pos i).ne') i.2, e]
  exact ⟨(lead M i.2).det, (Int.cast_det _).symm⟩

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- (1.29): `d_j μ_ij` is an integer. -/
theorem exists_minor_mul_μ (h : Valid Γ s) {i j : Fin d} (lt : j < i) :
    ∃ z : ℤ, (lead (rowsGram Γ s.b) j.2).det * s.μ i j = z := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  rw [← h.gsMu_eq lt, mul_comm, gsMu_mul_det (fun i => (h.gsSq_pos i).ne') lt, e]
  exact ⟨(M.submatrix (rowSel j.2 i) (rowSel j.2 j)).det, by rw [bordered_col, Int.cast_det]; rfl⟩

/-- In the beginning `d_i ≤ B^i`; so the number of passes is `O(n² log B)`. -/
theorem passesLeft_start {β : ℕ} (hβ : C ≤ 2 ^ β) : passesLeft Γ 1 (start Γ, 1) ≤ 2 * (3 * (β * d * d) + 1) + d := by
  have valid := hΓ.valid .start
  have one := hΓ.one_le
  have first : pot (rowsGram Γ (start Γ).b) < 1 * (4 / 3) ^ (3 * (β * d * d) + 1) :=
    calc _ ≤ ∏ _k : Fin d, C ^ d := prod_le_prod₀ (fun k _ => (det_lead_pos valid.posDef _).le) fun k _ =>
          (hΓ.minor_le .start _).trans (pow_le_pow_right₀ one k.2)
      _ = (C ^ d) ^ d := by simp
      _ ≤ ((((4 / 3) ^ 3) ^ β) ^ d) ^ d := by gcongr; exact hβ.trans (by gcongr; norm_num)
      _ = (4 / 3) ^ (3 * (β * d * d)) := by simp only [← pow_mul, mul_assoc]
      _ < 1 * (4 / 3) ^ (3 * (β * d * d) + 1) := by
        rw [one_mul]
        gcongr
        exacts [by norm_num, by omega]
  exact add_le_add (Nat.mul_le_mul_left 2 (Nat.sInf_le first)) (Nat.sub_le ..)

end Integral

end NRLLL.LLL

