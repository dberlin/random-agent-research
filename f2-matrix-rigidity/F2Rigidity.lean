module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

@[expose] public section

/-!
# Formalized Core Pillars for Explicit `𝔽₂`-Matrix Rigidity in `AC⁰₂[3]` and Circuit Lower Bounds

This module machine-checks the core algebraic, representation-theoretic, rank-theoretic,
combinatorial, and numerical pillars underlying the paper:
*Explicit `𝔽₂`-Matrix Rigidity in `AC⁰₂[3] ⊆ TC⁰ ⊆ NC¹ ⊆ P` and Exponential Lower Bounds
for `AC⁰[2] ∘ (THR ∪ MOD_m ∪ SYM)`*:

1. **Section 1 (3-Block `𝔽₄`-Reconstruction & Rank/Error Transfer, Theorem 2):**
   - `f4_three_block_reconstruction`: Exact identity `B₀ + ω B₁ + ω² B₂ = ω^r` over any
     characteristic-2 commutative ring with `ω² + ω + 1 = 0`.
   - `three_block_disjoint_and_eval`: The three blocks `((x,0),(y,0))`, `((x,1),(y,2))`,
     `((x,1),(y,1))` of `M_{n+1}` are pairwise disjoint and evaluate to
     `1[⟨x,y⟩ ≠ 0]`, `1[⟨x,y⟩ ≠ 1]`, `1[⟨x,y⟩ ≠ 2]`.
   - `three_block_error_transfer`: Error count transfer `err(L₀ + ω L₁ + ω² L₂, F_n^(3)) ≤ err(L, M_{n+1})`.
   - `three_block_rank_transfer`: Rank transfer `rank(L₀ + ω L₁ + ω² L₂) ≤ 3 * rank(L)`.

2. **Section 2 (Characteristic-2 Majority Amplification & Frobenius Rank, Theorem 1b):**
   - `char2_majority_P3`: Exact majority identity `P₃(b,b,z) = P₃(b,z,b) = P₃(z,b,b) = b`
     for `P₃(z₁,z₂,z₃) = (z₁z₂ + z₂z₃ + z₃z₁)²` and all `b` with `b³ = 1` in any `CharP R 2` ring.
   - `char2_frobenius_rank_le`: Over any field of characteristic 2, entrywise squaring
     never increases matrix rank: `rank(A^∘2) ≤ rank(A)`.
   - `hadamard_rank_le`: Hadamard product rank bound `rank(A ∘ B) ≤ rank(A) * rank(B)`.
   - `char2_P3_matrix_rank_le`: `rank(P₃(L₁,L₂,L₃)) ≤ 3 * r²` when each `rank(Lᵢ) ≤ r`.

3. **Section 3 (Exact Unitary Swap Identity `Φ^(3)(χ^(3)) = Swap_Q`, Theorem 1):**
   - `ternary_character_sum`: Orthogonality `∑ z : Fin n → ZMod 3, ω^(⟨u,z⟩) = 3^n * δ_{u,0}`.
   - `unitary_swap_identity`: Exact matrix identity
     `P₁ * (K₂* * Dχ * K₂) * (K₁ * Dχ * K₁*) * (K₂* * Dχ * K₂) = Swap_Q` on `(Fin n → ZMod 3)²`.
   - `swap_circuit_no_sqrt3`: Six factors of `3^(-n/2)` combine to `3^(-3n)` (no `√3`).

4. **Section 4 (Exact 1-Bucket Staircase Approximation Lemma, Theorem 3):**
   - `staircase_rank_le`: Any matrix factoring through `Fin K` rows has rank `≤ K` over EVERY field.
   - `one_bucket_staircase_approx`: For any `A, B : Fin Q → ℝ`, `θ : ℝ`, `K ≥ 1`, there exists
     a Boolean matrix factoring through `Fin K` (hence rank `≤ K` over every field including `𝔽₂`)
     that differs from `1[A(x) + B(y) ≥ θ]` on at most `⌈Q/K⌉` rows per column and at most
     `Q * ⌈Q/K⌉` entries in total.

5. **Section 5 (CRT Divisibility Contradiction & Exact Parameter Inequalities, Theorem 1):**
   - `crt_divisibility_contradiction`: `1 ≤ |v| ≤ 64^N` and `128^N ∣ v` is impossible for `N ≥ 1`.
   - `param_n_log2_3_gt_4120`: `n ≥ 2600 → n * log₂ 3 > 4120`.
   - `param_rank_power_40`: `(2^(√x / 120))^40 ≤ 2^(√x / 3)` for all `x : ℝ`.
-/

namespace F2Rigidity

open Finset BigOperators Matrix

/-! ## General Matrix Rank Helpers -/

/-- A matrix product `U * V` factoring through a finite type `α` has rank `≤ Fintype.card α`. -/
private lemma rank_mul_le_card_mid
    {F : Type*} [Field F] {m n α : Type*} [Fintype m] [Fintype n] [Fintype α]
    [DecidableEq m] [DecidableEq n] [DecidableEq α]
    (U : Matrix m α F) (V : Matrix α n F) :
    (U * V).rank ≤ Fintype.card α :=
  ((Matrix.rank_mul_le U V).trans (min_le_left _ _)).trans (Matrix.rank_le_card_width U)

/-- Subadditivity of matrix rank over a field: `(A + B).rank ≤ A.rank + B.rank`. -/
private lemma rank_add_le_add
    {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono : Module.finrank F (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank F (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule F _) :=
    Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

/-- Scalar multiplication does not increase matrix rank: `(c • A).rank ≤ A.rank`. -/
private lemma rank_smul_le
    {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (c : F) (A : Matrix m n F) :
    (c • A).rank ≤ A.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro y ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    simp
  exact Submodule.finrank_mono hle

/-- Extracting a submatrix does not increase matrix rank: `(A.submatrix f g).rank ≤ A.rank`. -/
private lemma rank_submatrix_le
    {F : Type*} [Field F] {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n F) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  let P : Matrix m' m F := Matrix.of fun i' i => if f i' = i then 1 else 0
  let Q : Matrix n n' F := Matrix.of fun j j' => if j = g j' then 1 else 0
  have hfac : A.submatrix f g = P * A * Q := by
    ext i' j'
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (g j')]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (f i')]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_univ (f i')) h
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ (g j')) h
  rw [hfac]
  exact ((Matrix.rank_mul_le (P * A) Q).trans (min_le_left _ _)).trans
    ((Matrix.rank_mul_le P A).trans (min_le_right _ _))

/-- Rank factorization: every matrix `A` over a field `F` factors as `A = U * V`
through `Fin A.rank`. -/
private lemma exists_rank_factorization
    {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n F) :
    ∃ (U : Matrix m (Fin A.rank) F) (V : Matrix (Fin A.rank) n F), A = U * V := by
  let S : Submodule F (m → F) := LinearMap.range A.mulVecLin
  have hdim : Module.finrank F S = A.rank := rfl
  let b : Module.Basis (Fin A.rank) F S :=
    (Module.finBasis F S).reindex (finCongr hdim)
  let U : Matrix m (Fin A.rank) F := Matrix.of fun i k => (b k).1 i
  let V : Matrix (Fin A.rank) n F := Matrix.of fun k j =>
    b.repr ⟨A.col j, ⟨Pi.single j 1, by
      ext i
      simp [Matrix.mulVec_single, Matrix.col_apply]⟩⟩ k
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [U, V, Matrix.of_apply]
  have hsum := b.sum_repr ⟨A.col j, ⟨Pi.single j 1, by
    ext i'
    simp [Matrix.mulVec_single, Matrix.col_apply]⟩⟩
  have hval := congrArg (fun v : S => v.1 i) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Case-split helper for `ZMod 3`. -/
private lemma zmod3_cases (r : ZMod 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## Section 1: 3-Block `𝔽₄`-Reconstruction & Rank/Error Transfer (Theorem 2) -/

/-- Exact 3-block `𝔽₄`-reconstruction identity: in any commutative ring `R` of characteristic 2
with `ω² + ω + 1 = 0`, for every residue `r : ZMod 3`,
`1[r ≠ 0] + ω * 1[r ≠ 1] + ω² * 1[r ≠ 2] = ω^(r.val)`. -/
theorem f4_three_block_reconstruction
    {R : Type*} [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (r : ZMod 3) :
    (if r ≠ 0 then (1 : R) else 0) +
      ω * (if r ≠ 1 then (1 : R) else 0) +
      ω ^ 2 * (if r ≠ 2 then (1 : R) else 0) = ω ^ r.val := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rcases zmod3_cases r with rfl | rfl | rfl
  · have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have hval : (0 : ZMod 3).val = 0 := by decide
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, h01, h02, not_false_eq_true,
      zero_add, mul_one, hval, pow_zero]
    linear_combination hω - h2
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have hval : (1 : ZMod 3).val = 1 := by decide
    simp only [ne_eq, h10, h12, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      mul_zero, add_zero, mul_one, hval, pow_one]
    linear_combination hω - ω * h2
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hval : (2 : ZMod 3).val = 2 := by decide
    simp only [ne_eq, h20, h21, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      mul_zero, add_zero, mul_one, hval]
    linear_combination hω - ω ^ 2 * h2

/-- Exact 2-shift trace inverse identity (zero-density-loss `M_n → F_n^(3)` transfer):
in any characteristic-2 commutative ring `R` with `ω² + ω + 1 = 0`, letting
`M(s) = 1[s ≠ 0]`, for every `s : ZMod 3`:
1. `ω² * M(s) + M(s + 1) = ω^(s.val)` (for rows with `x · b = 1`), and
2. `ω * M(s) + M(s + 2) = ω^(s.val)` (for rows with `x · b = 2`). -/
theorem f4_two_shift_trace_identity
    {R : Type*} [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (s : ZMod 3) :
    (ω ^ 2 * (if s ≠ 0 then (1 : R) else 0) + (if s + 1 ≠ 0 then (1 : R) else 0) = ω ^ s.val) ∧
    (ω * (if s ≠ 0 then (1 : R) else 0) + (if s + 2 ≠ 0 then (1 : R) else 0) = ω ^ s.val) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rcases zmod3_cases s with rfl | rfl | rfl
  · have h00 : ¬((0 : ZMod 3) ≠ 0) := by decide
    have h01 : (0 : ZMod 3) + 1 ≠ 0 := by decide
    have h02 : (0 : ZMod 3) + 2 ≠ 0 := by decide
    have hval : (0 : ZMod 3).val = 0 := by decide
    rw [hval, pow_zero, ite_eq_right h00, ite_eq_left h01, ite_eq_left h02]
    exact ⟨by ring, by ring⟩
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h11 : (1 : ZMod 3) + 1 ≠ 0 := by decide
    have h12 : ¬((1 : ZMod 3) + 2 ≠ 0) := by decide
    have hval : (1 : ZMod 3).val = 1 := by decide
    rw [hval, pow_one, ite_eq_left h10, ite_eq_left h11, ite_eq_right h12]
    exact ⟨by linear_combination hω - ω * h2, by ring⟩
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : ¬((2 : ZMod 3) + 1 ≠ 0) := by decide
    have h22 : (2 : ZMod 3) + 2 ≠ 0 := by decide
    have hval : (2 : ZMod 3).val = 2 := by decide
    rw [hval, ite_eq_left h20, ite_eq_right h21, ite_eq_left h22]
    exact ⟨by ring, by linear_combination hω - ω ^ 2 * h2⟩

/-- Append one coordinate `a : ZMod 3` to a vector `x : Fin n → ZMod 3`. -/
def snocZ3 {n : ℕ} (x : Fin n → ZMod 3) (a : ZMod 3) : Fin (n + 1) → ZMod 3 :=
  Fin.snoc x a

/-- Dot product of appended ternary vectors satisfies `⟨(x, a), (y, b)⟩ = ⟨x, y⟩ + a * b`. -/
lemma dotProduct_snocZ3 {n : ℕ} (x y : Fin n → ZMod 3) (a b : ZMod 3) :
    dotProduct (snocZ3 x a) (snocZ3 y b) = dotProduct x y + a * b := by
  simp only [dotProduct, snocZ3, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The Boolean matrix `M_{n+1}(X, Y) = 1[⟨X, Y⟩ ≠ 0 mod 3]` over any ring `R`. -/
def M_bool (R : Type*) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin (n + 1) → ZMod 3) (Fin (n + 1) → ZMod 3) R :=
  Matrix.of fun X Y => if dotProduct X Y ≠ 0 then 1 else 0

/-- The ternary Fourier matrix `F_n^(3)(x, y) = ω^(⟨x, y⟩.val)` over any ring `R`. -/
def F3_mat {R : Type*} [Monoid R] (ω : R) (n : ℕ) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) R :=
  Matrix.of fun x y => ω ^ (dotProduct x y).val

/-- The three block index pairs `(0, 0)`, `(1, 2)`, `(1, 1)` are pairwise distinct,
and the three `3^n × 3^n` blocks of `M_{n+1}` evaluate to `1[⟨x,y⟩ ≠ 0]`, `1[⟨x,y⟩ ≠ 1]`,
and `1[⟨x,y⟩ ≠ 2]`, reconstructing `F_n^(3) = B₀ + ω B₁ + ω² B₂`. -/
theorem three_block_disjoint_and_eval
    {R : Type*} [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ((0 : ZMod 3), (0 : ZMod 3)) ≠ (1, 2) ∧
    ((0 : ZMod 3), (0 : ZMod 3)) ≠ (1, 1) ∧
    ((1 : ZMod 3), (2 : ZMod 3)) ≠ (1, 1) ∧
    ∀ x y : Fin n → ZMod 3,
      M_bool R n (snocZ3 x 0) (snocZ3 y 0) +
        ω * M_bool R n (snocZ3 x 1) (snocZ3 y 2) +
        ω ^ 2 * M_bool R n (snocZ3 x 1) (snocZ3 y 1) = F3_mat ω n x y := by
  refine ⟨by decide, by decide, by decide, fun x y => ?_⟩
  simp only [M_bool, F3_mat, Matrix.of_apply, dotProduct_snocZ3]
  have hr0 : ∀ r : ZMod 3, (r + 0 * 0 ≠ 0) ↔ (r ≠ 0) := by decide
  have hr1 : ∀ r : ZMod 3, (r + 1 * 2 ≠ 0) ↔ (r ≠ 1) := by decide
  have hr2 : ∀ r : ZMod 3, (r + 1 * 1 ≠ 0) ↔ (r ≠ 2) := by decide
  simp only [hr0, hr1, hr2]
  exact f4_three_block_reconstruction ω hω (dotProduct x y)

/-- Error count transfer from `M_{n+1}` to `F_n^(3)`: if `L` disagrees with `M_{n+1}` on `E`
entries of `(ZMod 3)^(n+1) × (ZMod 3)^(n+1)`, then `L₀ + ω L₁ + ω² L₂` disagrees with `F_n^(3)`
on at most `E` entries of `(ZMod 3)^n × (ZMod 3)^n`. -/
theorem three_block_error_transfer
    {R : Type*} [CommRing R] [CharP R 2] [DecidableEq R]
    (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ)
    (L : Matrix (Fin (n + 1) → ZMod 3) (Fin (n + 1) → ZMod 3) R) :
    let L0 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) R :=
      L.submatrix (fun x => snocZ3 x 0) (fun y => snocZ3 y 0)
    let L1 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) R :=
      L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 2)
    let L2 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) R :=
      L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 1)
    let Fhat := L0 + ω • L1 + ω ^ 2 • L2
    (Finset.univ.filter fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      Fhat p.1 p.2 ≠ F3_mat ω n p.1 p.2).card ≤
    (Finset.univ.filter fun P : (Fin (n + 1) → ZMod 3) × (Fin (n + 1) → ZMod 3) =>
      L P.1 P.2 ≠ M_bool R n P.1 P.2).card := by
  dsimp only
  set S_err := Finset.univ.filter fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
    (L.submatrix (fun x => snocZ3 x 0) (fun y => snocZ3 y 0) +
      ω • L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 2) +
      ω ^ 2 • L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 1)) p.1 p.2 ≠
      F3_mat ω n p.1 p.2
  set T_err := Finset.univ.filter fun P : (Fin (n + 1) → ZMod 3) × (Fin (n + 1) → ZMod 3) =>
    L P.1 P.2 ≠ M_bool R n P.1 P.2
  let φ : (Fin n → ZMod 3) × (Fin n → ZMod 3) →
      (Fin (n + 1) → ZMod 3) × (Fin (n + 1) → ZMod 3) := fun p =>
    if L (snocZ3 p.1 0) (snocZ3 p.2 0) ≠ M_bool R n (snocZ3 p.1 0) (snocZ3 p.2 0) then
      (snocZ3 p.1 0, snocZ3 p.2 0)
    else if L (snocZ3 p.1 1) (snocZ3 p.2 2) ≠ M_bool R n (snocZ3 p.1 1) (snocZ3 p.2 2) then
      (snocZ3 p.1 1, snocZ3 p.2 2)
    else
      (snocZ3 p.1 1, snocZ3 p.2 1)
  have hmaps : ∀ p ∈ S_err, φ p ∈ T_err := by
    intro p hp
    simp only [S_err, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [T_err, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · push Not at h0 h1
      intro h2
      apply hp
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
      rw [h0, h1, h2]
      exact (three_block_disjoint_and_eval ω hω n).2.2.2 p.1 p.2
  have hinj : Set.InjOn φ S_err := by
    intro p _ q _ hEq
    have hsnoc_inj : ∀ {x₁ x₂ : Fin n → ZMod 3} {a₁ a₂ : ZMod 3},
        snocZ3 x₁ a₁ = snocZ3 x₂ a₂ → x₁ = x₂ := by
      intro x₁ x₂ a₁ a₂ h
      ext i
      have hi := congrFun h i.castSucc
      simpa [snocZ3, Fin.snoc_castSucc] using hi
    dsimp only [φ] at hEq
    split_ifs at hEq <;>
    · have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext (hsnoc_inj h1) (hsnoc_inj h2)
  exact Finset.card_le_card_of_injOn φ hmaps hinj

/-- Rank transfer from `M_{n+1}` to `F_n^(3)`: over any field `F`, the reconstructed matrix
`L₀ + ω L₁ + ω² L₂` built from three submatrices of `L` has rank `≤ 3 * L.rank`. -/
theorem three_block_rank_transfer
    {F : Type*} [Field F] (ω : F) (n : ℕ)
    (L : Matrix (Fin (n + 1) → ZMod 3) (Fin (n + 1) → ZMod 3) F) :
    let L0 := L.submatrix (fun x => snocZ3 x 0) (fun y => snocZ3 y 0)
    let L1 := L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 2)
    let L2 := L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 1)
    (L0 + ω • L1 + ω ^ 2 • L2).rank ≤ 3 * L.rank := by
  dsimp only
  set L0 := L.submatrix (fun x => snocZ3 x 0) (fun y => snocZ3 y 0)
  set L1 := L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 2)
  set L2 := L.submatrix (fun x => snocZ3 x 1) (fun y => snocZ3 y 1)
  have h0 : L0.rank ≤ L.rank := rank_submatrix_le L _ _
  have h1 : (ω • L1).rank ≤ L.rank := (rank_smul_le ω L1).trans (rank_submatrix_le L _ _)
  have h2 : (ω ^ 2 • L2).rank ≤ L.rank := (rank_smul_le (ω ^ 2) L2).trans (rank_submatrix_le L _ _)
  have hadd1 := rank_add_le_add (L0 + ω • L1) (ω ^ 2 • L2)
  have hadd2 := rank_add_le_add L0 (ω • L1)
  omega

/-! ## Section 2: Characteristic-2 Majority Amplification & Frobenius Rank (Theorem 1b) -/

/-- The characteristic-2 majority polynomial `P₃(z₁, z₂, z₃) = (z₁ z₂ + z₂ z₃ + z₃ z₁)²`. -/
def P3_poly {R : Type*} [CommRing R] (z₁ z₂ z₃ : R) : R :=
  (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 2

/-- Characteristic-2 majority identity: for any commutative ring `R` of characteristic 2,
any `b ∈ R` with `b³ = 1` (in particular `b ∈ {1, ω, ω²}`), and any `z ∈ R`,
`P₃(b, b, z) = P₃(b, z, b) = P₃(z, b, b) = b`. -/
theorem char2_majority_P3
    {R : Type*} [CommRing R] [CharP R 2] (b z : R) (hb : b ^ 3 = 1) :
    P3_poly b b z = b ∧ P3_poly b z b = b ∧ P3_poly z b b = b := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hb4 : b ^ 4 = b := by
    calc b ^ 4 = b ^ 3 * b := by ring
      _ = 1 * b := by rw [hb]
      _ = b := one_mul b
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold P3_poly
    linear_combination hb4 + (2 * b ^ 3 * z + 2 * b ^ 2 * z ^ 2) * h2

/-- Frobenius rank non-increase over characteristic 2: for any matrix `A` over a field `F`
with `CharP F 2`, the entrywise square `A^∘2` satisfies `(A^∘2).rank ≤ A.rank`. -/
theorem char2_frobenius_rank_le
    {F : Type*} [Field F] [CharP F 2] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n F) :
    (Matrix.of fun i j => (A i j) ^ 2).rank ≤ A.rank := by
  obtain ⟨U, V, hUV⟩ := exists_rank_factorization A
  let U2 : Matrix m (Fin A.rank) F := Matrix.of fun i k => (U i k) ^ 2
  let V2 : Matrix (Fin A.rank) n F := Matrix.of fun k j => (V k j) ^ 2
  have hsq : (Matrix.of fun i j => (A i j) ^ 2) = U2 * V2 := by
    ext i j
    have hAij : A i j = (U * V) i j := congrFun (congrFun hUV i) j
    rw [Matrix.of_apply, hAij, Matrix.mul_apply, Matrix.mul_apply]
    simp only [U2, V2, Matrix.of_apply]
    have hpow : (∑ k : Fin A.rank, U i k * V k j) ^ 2 =
        ∑ k : Fin A.rank, (U i k * V k j) ^ 2 := by
      have hfrob := map_sum (frobenius F 2) (fun k : Fin A.rank => U i k * V k j) Finset.univ
      simpa only [frobenius_def] using hfrob
    rw [hpow]
    refine Finset.sum_congr rfl fun k _ => mul_pow _ _ 2
  rw [hsq]
  simpa only [Fintype.card_fin] using rank_mul_le_card_mid U2 V2

/-- Hadamard (entrywise) product rank bound over any field:
`(A ⊙ B).rank ≤ A.rank * B.rank`. -/
theorem hadamard_rank_le
    {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n F) :
    (Matrix.of fun i j => A i j * B i j).rank ≤ A.rank * B.rank := by
  obtain ⟨UA, VA, hA⟩ := exists_rank_factorization A
  obtain ⟨UB, VB, hB⟩ := exists_rank_factorization B
  let U : Matrix m (Fin A.rank × Fin B.rank) F :=
    Matrix.of fun i p => UA i p.1 * UB i p.2
  let V : Matrix (Fin A.rank × Fin B.rank) n F :=
    Matrix.of fun p j => VA p.1 j * VB p.2 j
  have hhad : (Matrix.of fun i j => A i j * B i j) = U * V := by
    ext i j
    have hAij : A i j = (UA * VA) i j := congrFun (congrFun hA i) j
    have hBij : B i j = (UB * VB) i j := congrFun (congrFun hB i) j
    rw [Matrix.of_apply, hAij, hBij, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [U, V, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hhad]
  simpa only [Fintype.card_prod, Fintype.card_fin] using rank_mul_le_card_mid U V

/-- Matrix rank bound for one round of the characteristic-2 majority polynomial `P₃`:
if `L₁, L₂, L₃` each have rank `≤ r`, then `P₃(L₁, L₂, L₃)` has rank `≤ 3 * r²`. -/
theorem char2_P3_matrix_rank_le
    {F : Type*} [Field F] [CharP F 2] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L₁ L₂ L₃ : Matrix m n F) (r : ℕ)
    (h1 : L₁.rank ≤ r) (h2 : L₂.rank ≤ r) (h3 : L₃.rank ≤ r) :
    (Matrix.of fun i j => P3_poly (L₁ i j) (L₂ i j) (L₃ i j)).rank ≤ 3 * r ^ 2 := by
  let M₁₂ : Matrix m n F := Matrix.of fun i j => L₁ i j * L₂ i j
  let M₂₃ : Matrix m n F := Matrix.of fun i j => L₂ i j * L₃ i j
  let M₃₁ : Matrix m n F := Matrix.of fun i j => L₃ i j * L₁ i j
  let S : Matrix m n F := M₁₂ + M₂₃ + M₃₁
  have hP3 : (Matrix.of fun i j => P3_poly (L₁ i j) (L₂ i j) (L₃ i j)) =
      Matrix.of fun i j => (S i j) ^ 2 := by
    ext i j
    simp [P3_poly, S, M₁₂, M₂₃, M₃₁]
  rw [hP3]
  have hfrob : (Matrix.of fun i j => (S i j) ^ 2).rank ≤ S.rank :=
    char2_frobenius_rank_le S
  have h12 : M₁₂.rank ≤ r ^ 2 := by
    calc M₁₂.rank ≤ L₁.rank * L₂.rank := hadamard_rank_le L₁ L₂
      _ ≤ r * r := Nat.mul_le_mul h1 h2
      _ = r ^ 2 := (sq r).symm
  have h23 : M₂₃.rank ≤ r ^ 2 := by
    calc M₂₃.rank ≤ L₂.rank * L₃.rank := hadamard_rank_le L₂ L₃
      _ ≤ r * r := Nat.mul_le_mul h2 h3
      _ = r ^ 2 := (sq r).symm
  have h31 : M₃₁.rank ≤ r ^ 2 := by
    calc M₃₁.rank ≤ L₃.rank * L₁.rank := hadamard_rank_le L₃ L₁
      _ ≤ r * r := Nat.mul_le_mul h3 h1
      _ = r ^ 2 := (sq r).symm
  have hS : S.rank ≤ M₁₂.rank + M₂₃.rank + M₃₁.rank :=
    (rank_add_le_add (M₁₂ + M₂₃) M₃₁).trans (Nat.add_le_add_right (rank_add_le_add M₁₂ M₂₃) _)
  omega

/-! ## Section 3: Exact Unitary Swap Identity `Φ^(3)(χ^(3)) = Swap_Q` (Theorem 1) -/

/-- Character map `χ_ω(a) = ω^(a.val)` on `ZMod 3`. -/
def chi3 (ω : ℂ) (a : ZMod 3) : ℂ := ω ^ a.val

lemma chi3_add (ω : ℂ) (hω3 : ω ^ 3 = 1) (a b : ZMod 3) :
    chi3 ω (a + b) = chi3 ω a * chi3 ω b := by
  unfold chi3
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · change ω ^ (0 : ZMod 3).val = ω ^ (0 : ZMod 3).val * ω ^ (0 : ZMod 3).val; simp
  · change ω ^ (1 : ZMod 3).val = ω ^ (0 : ZMod 3).val * ω ^ (1 : ZMod 3).val; simp
  · change ω ^ (2 : ZMod 3).val = ω ^ (0 : ZMod 3).val * ω ^ (2 : ZMod 3).val; simp
  · change ω ^ (1 : ZMod 3).val = ω ^ (1 : ZMod 3).val * ω ^ (0 : ZMod 3).val; simp
  · change ω ^ (2 : ZMod 3).val = ω ^ (1 : ZMod 3).val * ω ^ (1 : ZMod 3).val
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h1, h2]; ring
  · change ω ^ (0 : ZMod 3).val = ω ^ (1 : ZMod 3).val * ω ^ (2 : ZMod 3).val
    have h0 : (0 : ZMod 3).val = 0 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h0, h1, h2, pow_zero, pow_one]
    calc (1 : ℂ) = ω ^ 3 := hω3.symm
      _ = ω * ω ^ 2 := by ring
  · change ω ^ (2 : ZMod 3).val = ω ^ (2 : ZMod 3).val * ω ^ (0 : ZMod 3).val; simp
  · change ω ^ (0 : ZMod 3).val = ω ^ (2 : ZMod 3).val * ω ^ (1 : ZMod 3).val
    have h0 : (0 : ZMod 3).val = 0 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h0, h1, h2, pow_zero, pow_one]
    calc (1 : ℂ) = ω ^ 3 := hω3.symm
      _ = ω ^ 2 * ω := by ring
  · change ω ^ (1 : ZMod 3).val = ω ^ (2 : ZMod 3).val * ω ^ (2 : ZMod 3).val
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h1, h2, pow_one]
    calc ω = 1 * ω := (one_mul ω).symm
      _ = ω ^ 3 * ω := by rw [hω3]
      _ = ω ^ 2 * ω ^ 2 := by ring

lemma chi3_zero (ω : ℂ) : chi3 ω 0 = 1 := by
  simp [chi3]

/-- Orthogonality of ternary characters on `Fin n → ZMod 3`:
`∑ z, ω^(⟨u, z⟩) = if u = 0 then 3^n else 0`. -/
theorem ternary_character_sum
    (ω : ℂ) (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0)
    (n : ℕ) (u : Fin n → ZMod 3) :
    ∑ z : Fin n → ZMod 3, chi3 ω (dotProduct u z) =
      if u = 0 then (3 : ℂ) ^ n else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, zero_dotProduct, chi3_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hu, ↓reduceIte]
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let S : ℂ := ∑ z : Fin n → ZMod 3, chi3 ω (dotProduct u z)
    let e : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) :=
      Equiv.addRight (Pi.single i₀ (1 : ZMod 3))
    have hshift : S = chi3 ω (u i₀) * S := by
      calc S = ∑ z : Fin n → ZMod 3, chi3 ω (dotProduct u (e z)) :=
            (Equiv.sum_comp e (fun z => chi3 ω (dotProduct u z))).symm
        _ = ∑ z : Fin n → ZMod 3, chi3 ω (dotProduct u z + u i₀) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            have hd : dotProduct u (e z) = dotProduct u z + u i₀ := by
              change dotProduct u (z + Pi.single i₀ (1 : ZMod 3)) = dotProduct u z + u i₀
              rw [dotProduct_add, dotProduct_single, mul_one]
            rw [hd]
        _ = ∑ z : Fin n → ZMod 3, chi3 ω (u i₀) * chi3 ω (dotProduct u z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [chi3_add ω hω3, mul_comm]
        _ = chi3 ω (u i₀) * S := (Finset.mul_sum _ _ _).symm
    have hne1 : chi3 ω (u i₀) ≠ 1 := by
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        rw [h1] at hωsum
        norm_num at hωsum
      have hω2_ne1 : ω ^ 2 ≠ 1 := by
        intro h2
        have h1 : ω = 1 := by
          calc ω = ω ^ 3 * ω := by rw [hω3, one_mul]
            _ = (ω ^ 2) ^ 2 := by ring
            _ = 1 ^ 2 := by rw [h2]
            _ = 1 := one_pow 2
        exact hω_ne1 h1
      rcases zmod3_cases (u i₀) with h0 | h1 | h2
      · exact absurd h0 hi₀
      · rw [h1]; unfold chi3
        have hv : (1 : ZMod 3).val = 1 := by decide
        rw [hv, pow_one]; exact hω_ne1
      · rw [h2]; unfold chi3
        have hv : (2 : ZMod 3).val = 2 := by decide
        rw [hv]; exact hω2_ne1
    have hmul : (chi3 ω (u i₀) - 1) * S = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- Normalized ternary Fourier matrix `K_{x, y} = c * ω^(⟨x, y⟩)` with `c² = 3^(-n)`. -/
def K_mat (ω c : ℂ) (n : ℕ) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  Matrix.of fun x y => c * chi3 ω (dotProduct x y)

/-- Adjoint ternary Fourier matrix `K*_{x, y} = c * ω^(-⟨x, y⟩)`. -/
def Kstar_mat (ω c : ℂ) (n : ℕ) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  Matrix.of fun x y => c * chi3 ω (-dotProduct x y)

/-- Diagonal ternary Fourier phase operator `D_χ |x, y⟩ = ω^(⟨x, y⟩) |x, y⟩`. -/
def Dchi_op (ω : ℂ) (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.diagonal fun p => chi3 ω (dotProduct p.1 p.2)

/-- `K₁ = K ⊗ I_Q` acting on the first register. -/
def K1_op (ω c : ℂ) (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then K_mat ω c n p.1 q.1 else 0

/-- `K₁* = K* ⊗ I_Q` acting on the first register. -/
def K1star_op (ω c : ℂ) (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then Kstar_mat ω c n p.1 q.1 else 0

/-- `K₂ = I_Q ⊗ K` acting on the second register. -/
def K2_op (ω c : ℂ) (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then K_mat ω c n p.2 q.2 else 0

/-- `K₂* = I_Q ⊗ K*` acting on the second register. -/
def K2star_op (ω c : ℂ) (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then Kstar_mat ω c n p.2 q.2 else 0

/-- `P₁ = P ⊗ I_Q` negating the first register: `P₁ |x, y⟩ = |-x, y⟩`. -/
def P1_op (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.1 = -q.1 ∧ p.2 = q.2 then 1 else 0

/-- The swap operator `Swap_Q |x, y⟩ = |y, x⟩` on `(Fin n → ZMod 3)²`. -/
def Swap_op (n : ℕ) :
    Matrix ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Step A of the ternary swap circuit: `(K₂* D_χ K₂) |x, y⟩ = |x, y + x⟩`. -/
private lemma step_K2star_Dchi_K2
    (ω c : ℂ) (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0)
    (n : ℕ) (hc : c ^ 2 * (3 : ℂ) ^ n = 1) :
    K2star_op ω c n * Dchi_op ω n * K2_op ω c n =
      Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0 := by
  ext ⟨x', y'⟩ ⟨x, y⟩
  simp only [Matrix.mul_apply, K2star_op, Dchi_op, K2_op, Kstar_mat, K_mat,
    Matrix.diagonal_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hx : x' = x
  · subst hx
    simp only [true_and]
    rw [Finset.sum_eq_single x']
    · simp only [↓reduceIte]
      have hterm : ∀ z : Fin n → ZMod 3,
          (∑ p : (Fin n → ZMod 3) × (Fin n → ZMod 3),
            (if x' = p.1 then c * chi3 ω (-dotProduct y' p.2) else 0) *
              (if p = (x', z) then chi3 ω (dotProduct p.1 p.2) else 0)) *
            (c * chi3 ω (dotProduct z y)) =
          c ^ 2 * chi3 ω (dotProduct (x' + y - y') z) := by
        intro z
        rw [Finset.sum_eq_single (x', z)]
        · simp only [↓reduceIte]
          have hdot : dotProduct (x' + y - y') z =
              -dotProduct y' z + dotProduct x' z + dotProduct z y := by
            rw [sub_dotProduct, add_dotProduct, dotProduct_comm z y]
            ring
          rw [hdot, chi3_add ω hω3, chi3_add ω hω3]
          ring
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd (Finset.mem_univ (x', z)) h
      rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]
      rw [ternary_character_sum ω hω3 hωsum n (x' + y - y')]
      have heq : (x' + y - y' = 0) ↔ (y' = y + x') := by
        constructor
        · intro h; rw [sub_eq_zero] at h; rw [← h, add_comm]
        · intro h; rw [h, add_comm, sub_self]
      simp only [heq]
      split_ifs
      · exact hc
      · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hu]
    · intro h
      exact absurd (Finset.mem_univ x') h
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hux : u = x
    · subst hux
      have hzero : (∑ p : (Fin n → ZMod 3) × (Fin n → ZMod 3),
          (if x' = p.1 then c * chi3 ω (-dotProduct y' p.2) else 0) *
            (if p = (u, z) then chi3 ω (dotProduct p.1 p.2) else 0)) = 0 := by
        rw [Finset.sum_eq_single (u, z)]
        · simp [hx]
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd (Finset.mem_univ (u, z)) h
      rw [hzero, zero_mul]
    · simp [hux]

/-- Step B of the ternary swap circuit: `(K₁ D_χ K₁*) |x, y⟩ = |x - y, y⟩`. -/
private lemma step_K1_Dchi_K1star
    (ω c : ℂ) (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0)
    (n : ℕ) (hc : c ^ 2 * (3 : ℂ) ^ n = 1) :
    K1_op ω c n * Dchi_op ω n * K1star_op ω c n =
      Matrix.of fun p q => if p.1 = q.1 - q.2 ∧ p.2 = q.2 then 1 else 0 := by
  ext ⟨x', y'⟩ ⟨x, y⟩
  simp only [Matrix.mul_apply, K1_op, Dchi_op, K1star_op, Kstar_mat, K_mat,
    Matrix.diagonal_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hy : y' = y
  · subst hy
    simp only [and_true]
    have hinner : ∀ u : Fin n → ZMod 3,
        (∑ v : Fin n → ZMod 3,
          (∑ p : (Fin n → ZMod 3) × (Fin n → ZMod 3),
            (if y' = p.2 then c * chi3 ω (dotProduct x' p.1) else 0) *
              (if p = (u, v) then chi3 ω (dotProduct p.1 p.2) else 0)) *
            (if v = y' then c * chi3 ω (-dotProduct u x) else 0)) =
        c ^ 2 * chi3 ω (dotProduct (x' + y' - x) u) := by
      intro u
      rw [Finset.sum_eq_single y']
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (u, y')]
        · simp only [↓reduceIte]
          have hdot : dotProduct (x' + y' - x) u =
              dotProduct x' u + dotProduct u y' + (-dotProduct u x) := by
            rw [sub_dotProduct, add_dotProduct, dotProduct_comm u y', dotProduct_comm u x]
            ring
          rw [hdot, chi3_add ω hω3, chi3_add ω hω3]
          ring
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd (Finset.mem_univ (u, y')) h
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd (Finset.mem_univ y') h
    rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.mul_sum]
    rw [ternary_character_sum ω hω3 hωsum n (x' + y' - x)]
    have heq : (x' + y' - x = 0) ↔ (x' = x - y') := by
      constructor
      · intro h; rw [sub_eq_zero] at h; exact eq_sub_of_add_eq h
      · intro h; rw [h, sub_add_cancel, sub_self]
    simp only [heq]
    split_ifs
    · exact hc
    · simp
  · simp only [hy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hvy : v = y
    · subst hvy
      have hzero : (∑ p : (Fin n → ZMod 3) × (Fin n → ZMod 3),
          (if y' = p.2 then c * chi3 ω (dotProduct x' p.1) else 0) *
            (if p = (u, v) then chi3 ω (dotProduct p.1 p.2) else 0)) = 0 := by
        rw [Finset.sum_eq_single (u, v)]
        · simp [hy]
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd (Finset.mem_univ (u, v)) h
      rw [hzero, zero_mul]
    · simp [hvy]

/-- Helper: composition of two deterministic permutation matrices `M_f * M_g = M_(f ∘ g)`. -/
private lemma perm_mat_mul {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → α) :
    (Matrix.of fun p q : α => if p = f q then (1 : ℂ) else 0) *
    (Matrix.of fun p q : α => if p = g q then (1 : ℂ) else 0) =
    (Matrix.of fun p q : α => if p = f (g q) then (1 : ℂ) else 0) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (g q)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ (g q)) h

/-- Exact Unitary Swap Identity (Theorem 1):
`Φ^(3)(χ^(3)) = P₁ (K₂* D_χ K₂) (K₁ D_χ K₁*) (K₂* D_χ K₂) = Swap_Q`
on `(Fin n → ZMod 3) × (Fin n → ZMod 3)`. -/
theorem unitary_swap_identity
    (ω c : ℂ) (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0)
    (n : ℕ) (hc : c ^ 2 * (3 : ℂ) ^ n = 1) :
    P1_op n *
      (K2star_op ω c n * Dchi_op ω n * K2_op ω c n) *
      (K1_op ω c n * Dchi_op ω n * K1star_op ω c n) *
      (K2star_op ω c n * Dchi_op ω n * K2_op ω c n) = Swap_op n := by
  rw [step_K2star_Dchi_K2 ω c hω3 hωsum n hc, step_K1_Dchi_K1star ω c hω3 hωsum n hc]
  let fP : (Fin n → ZMod 3) × (Fin n → ZMod 3) → (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    fun q => (-q.1, q.2)
  let fA : (Fin n → ZMod 3) × (Fin n → ZMod 3) → (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    fun q => (q.1, q.2 + q.1)
  let fB : (Fin n → ZMod 3) × (Fin n → ZMod 3) → (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    fun q => (q.1 - q.2, q.2)
  have hP : P1_op n = Matrix.of fun p q => if p = fP q then (1 : ℂ) else 0 := by
    ext ⟨x', y'⟩ ⟨x, y⟩; simp [P1_op, fP]
  have hA : (Matrix.of fun p q : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      if p.1 = q.1 ∧ p.2 = q.2 + q.1 then (1 : ℂ) else 0) =
      Matrix.of fun p q => if p = fA q then (1 : ℂ) else 0 := by
    ext ⟨x', y'⟩ ⟨x, y⟩; simp [fA]
  have hB : (Matrix.of fun p q : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      if p.1 = q.1 - q.2 ∧ p.2 = q.2 then (1 : ℂ) else 0) =
      Matrix.of fun p q => if p = fB q then (1 : ℂ) else 0 := by
    ext ⟨x', y'⟩ ⟨x, y⟩; simp [fB]
  rw [hP, hA, hB, perm_mat_mul, perm_mat_mul, perm_mat_mul]
  ext ⟨x', y'⟩ ⟨x, y⟩
  simp only [Swap_op, Matrix.of_apply, fP, fA, fB, Prod.mk.injEq]
  have h1 : -(x - (y + x)) = y := by abel
  have h2 : y + x + (x - (y + x)) = x := by abel
  rw [h1, h2]

/-- Six factors of `3^(-n/2)` combine to `3^(-3n) ∈ ℤ[1/3]` (no `√3` factors in `Φ^(3)`). -/
theorem swap_circuit_no_sqrt3 (n : ℕ) :
    (((Real.sqrt ((3 : ℝ) ^ n))⁻¹) ^ 6 : ℝ) = ((3 : ℝ) ^ (3 * n))⁻¹ := by
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
  rw [inv_pow]
  congr 1
  calc (Real.sqrt ((3 : ℝ) ^ n)) ^ 6
      = ((Real.sqrt ((3 : ℝ) ^ n)) ^ 2) ^ 3 := by ring
    _ = ((3 : ℝ) ^ n) ^ 3 := by rw [Real.sq_sqrt h3pos]
    _ = (3 : ℝ) ^ (3 * n) := by rw [← pow_mul, mul_comm]

/-! ## Section 4: Exact 1-Bucket Staircase Approximation Lemma (Theorem 3) -/

/-- Any matrix whose entries depend on the row `x` only through a bucket map `bucket : Fin Q → Fin K`
has matrix rank `≤ K` over EVERY field `F` (including `𝔽₂`). -/
theorem staircase_rank_le
    {F : Type*} [Field F] {Q K : ℕ}
    (bucket : Fin Q → Fin K) (val : Fin K → Fin Q → F) :
    (Matrix.of fun x y => val (bucket x) y).rank ≤ K := by
  let U : Matrix (Fin Q) (Fin K) F := Matrix.of fun x b => if bucket x = b then 1 else 0
  let V : Matrix (Fin K) (Fin Q) F := Matrix.of val
  have hfac : (Matrix.of fun x y => val (bucket x) y) = U * V := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [U, V, Matrix.of_apply]
    rw [Finset.sum_eq_single (bucket x)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ (bucket x)) h
  rw [hfac]
  simpa only [Fintype.card_fin] using rank_mul_le_card_mid U V

/-- Exact 1-Bucket Staircase Approximation Lemma (Theorem 3):
For any `Q ≥ 1`, `K ≥ 1`, arbitrary real functions `A, B : Fin Q → ℝ`, and threshold `θ : ℝ`,
there exist a bucket assignment `bucket : Fin Q → Fin K` and bucket-level Boolean table
`val : Fin K → Fin Q → Bool` such that the approximating Boolean matrix
`T̃(x, y) = val (bucket x) y` (which has rank `≤ K` over every field by `staircase_rank_le`)
disagrees with `T(x, y) = decide (A x + B y ≥ θ)` on:
1. at most `⌈Q / K⌉ = (Q + K - 1) / K` rows in EVERY column `y`, and
2. at most `Q * ((Q + K - 1) / K)` entries in total. -/
theorem one_bucket_staircase_approx
    {Q K : ℕ} (hQ : 0 < Q) (hK : 0 < K)
    (A B : Fin Q → ℝ) (θ : ℝ) :
    ∃ (bucket : Fin Q → Fin K) (val : Fin K → Fin Q → Bool),
      (∀ y : Fin Q,
        (Finset.univ.filter fun x : Fin Q =>
          val (bucket x) y ≠ decide (A x + B y ≥ θ)).card ≤ (Q + K - 1) / K) ∧
      (Finset.univ.filter fun p : Fin Q × Fin Q =>
        val (bucket p.1) p.2 ≠ decide (A p.1 + B p.2 ≥ θ)).card ≤ Q * ((Q + K - 1) / K) := by
  let π : Fin Q ≃ Fin Q := Tuple.sort A
  have hmono : Monotone (A ∘ π) := Tuple.monotone_sort A
  set s : ℕ := (Q + K - 1) / K
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact Nat.div_pos (by omega) hK
  have hKs : Q ≤ K * s := by
    dsimp only [s]
    have hdiv := Nat.div_add_mod (Q + K - 1) K
    have hmod := Nat.mod_lt (Q + K - 1) hK
    omega
  have hb_lt : ∀ i : Fin Q, i.1 / s < K := by
    intro i
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by rw [mul_comm]; exact hKs))
  let bucket : Fin Q → Fin K := fun x => ⟨(π.symm x).1 / s, hb_lt (π.symm x)⟩
  let repIdx : Fin K → Fin Q := fun b => ⟨min (b.1 * s) (Q - 1), by omega⟩
  let val : Fin K → Fin Q → Bool := fun b y => decide (A (π (repIdx b)) + B y ≥ θ)
  have hcol : ∀ y : Fin Q,
      (Finset.univ.filter fun x : Fin Q =>
        val (bucket x) y ≠ decide (A x + B y ≥ θ)).card ≤ s := by
    intro y
    set E_y := Finset.univ.filter fun x : Fin Q =>
      val (bucket x) y ≠ decide (A x + B y ≥ θ)
    by_cases hE : E_y.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hE
      set b₀ : Fin K := bucket x₀
      have hsame : ∀ x ∈ E_y, bucket x = b₀ := by
        intro x hx
        simp only [E_y, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx₀
        have herr_bounds : ∀ z : Fin Q,
            val (bucket z) y ≠ decide (A z + B y ≥ θ) →
            A (π (repIdx (bucket z))) < θ - B y ∧ θ - B y ≤ A z := by
          intro z hz
          have hrep_le : (repIdx (bucket z)).1 ≤ (π.symm z).1 := by
            simp only [repIdx, bucket]
            exact le_trans (min_le_left _ _) (Nat.div_mul_le_self (π.symm z).1 s)
          have hA_le : A (π (repIdx (bucket z))) ≤ A z := by
            have hle : repIdx (bucket z) ≤ π.symm z := hrep_le
            have := hmono hle
            simpa [Function.comp] using this
          dsimp only [val] at hz
          by_cases h1 : A (π (repIdx (bucket z))) + B y ≥ θ
          · have h2 : A z + B y ≥ θ := by linarith
            simp [h1, h2] at hz
          · push Not at h1
            by_cases h2 : A z + B y ≥ θ
            · exact ⟨by linarith, by linarith⟩
            · simp [not_le.mpr h1, h2] at hz
        obtain ⟨hrep_x, hAx⟩ := herr_bounds x hx
        obtain ⟨hrep_x0, hAx0⟩ := herr_bounds x₀ hx₀
        by_contra hne
        have hlt_or : (bucket x).1 < b₀.1 ∨ b₀.1 < (bucket x).1 :=
          Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        rcases hlt_or with hlt | hgt
        · have hidx : (π.symm x).1 ≤ (repIdx b₀).1 := by
            have h1 : (π.symm x).1 < ((bucket x).1 + 1) * s := by
              have := Nat.lt_div_mul_add (a := (π.symm x).1) hs_pos
              have hmul : ((bucket x).1 + 1) * s = (bucket x).1 * s + s := by ring
              dsimp only [bucket] at hmul ⊢
              omega
            have h2 : ((bucket x).1 + 1) * s ≤ b₀.1 * s :=
              Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
            have h3 : (π.symm x).1 ≤ Q - 1 := by omega
            simp only [repIdx]
            exact le_min (by omega) h3
          have hA_le : A x ≤ A (π (repIdx b₀)) := by
            have hle : π.symm x ≤ repIdx b₀ := hidx
            have := hmono hle
            simpa [Function.comp] using this
          linarith
        · have hidx : (π.symm x₀).1 ≤ (repIdx (bucket x)).1 := by
            have h1 : (π.symm x₀).1 < (b₀.1 + 1) * s := by
              have := Nat.lt_div_mul_add (a := (π.symm x₀).1) hs_pos
              have hmul : (b₀.1 + 1) * s = b₀.1 * s + s := by ring
              dsimp only [b₀, bucket] at hmul ⊢
              omega
            have h2 : (b₀.1 + 1) * s ≤ (bucket x).1 * s :=
              Nat.mul_le_mul_right s (Nat.succ_le_of_lt hgt)
            have h3 : (π.symm x₀).1 ≤ Q - 1 := by omega
            simp only [repIdx]
            exact le_min (by omega) h3
          have hA_le : A x₀ ≤ A (π (repIdx (bucket x))) := by
            have hle : π.symm x₀ ≤ repIdx (bucket x) := hidx
            have := hmono hle
            simpa [Function.comp] using this
          linarith
      let ψ : Fin Q → Fin s := fun x => ⟨(π.symm x).1 % s, Nat.mod_lt _ hs_pos⟩
      have hinj : Set.InjOn ψ E_y := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have hb1 : (π.symm x₁).1 / s = b₀.1 := congrArg Fin.val (hsame x₁ hx₁)
        have hb2 : (π.symm x₂).1 / s = b₀.1 := congrArg Fin.val (hsame x₂ hx₂)
        have hmod : (π.symm x₁).1 % s = (π.symm x₂).1 % s := congrArg Fin.val hEq
        have hval : (π.symm x₁).1 = (π.symm x₂).1 := by
          rw [← Nat.div_add_mod (π.symm x₁).1 s, ← Nat.div_add_mod (π.symm x₂).1 s,
            hb1, hb2, hmod]
        exact π.symm.injective (Fin.ext hval)
      calc E_y.card ≤ (Finset.univ : Finset (Fin s)).card :=
            Finset.card_le_card_of_injOn ψ (fun _ _ => Finset.mem_univ _) hinj
        _ = s := Finset.card_fin s
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨bucket, val, hcol, ?_⟩
  have hsum : (Finset.univ.filter fun p : Fin Q × Fin Q =>
      val (bucket p.1) p.2 ≠ decide (A p.1 + B p.2 ≥ θ)).card =
      ∑ y : Fin Q, (Finset.univ.filter fun x : Fin Q =>
        val (bucket x) y ≠ decide (A x + B y ≥ θ)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  calc ∑ y : Fin Q, (Finset.univ.filter fun x : Fin Q =>
          val (bucket x) y ≠ decide (A x + B y ≥ θ)).card
      ≤ ∑ _y : Fin Q, s := Finset.sum_le_sum fun y _ => hcol y
    _ = Q * s := by simp

/-! ## Section 5: CRT Divisibility Contradiction & Exact Parameter Inequalities (Theorem 1) -/

/-- CRT divisibility contradiction: for any `N ≥ 1` and `v : ℤ`, it is impossible that
`1 ≤ |v| ≤ 64^N` and `128^N ∣ v`. -/
theorem crt_divisibility_contradiction
    (N : ℕ) (hN : 1 ≤ N) (v : ℤ)
    (hpos : 1 ≤ |v|) (hle : |v| ≤ 64 ^ N) (hdvd : (128 : ℤ) ^ N ∣ v) :
    False := by
  have h128_pos : (0 : ℤ) < 128 ^ N := by positivity
  rcases hdvd with ⟨k, rfl⟩
  rw [abs_mul, abs_of_pos h128_pos] at hpos hle
  have hk_ne : |k| ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hpos
    omega
  have hk_ge1 : 1 ≤ |k| := by
    have hk_nn : 0 ≤ |k| := abs_nonneg k
    omega
  have hlt : (64 : ℤ) ^ N < 128 ^ N :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  nlinarith

/-- Exact threshold inequality: `n ≥ 2600 → n * log₂ 3 > 4120`. -/
theorem param_n_log2_3_gt_4120 (n : ℕ) (hn : 2600 ≤ n) :
    (4120 : ℝ) < (n : ℝ) * Real.logb 2 3 := by
  have hpow : ((2 : ℝ) ^ (84 : ℕ)) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log ((2 : ℝ) ^ (84 : ℕ)) < Real.log ((3 : ℝ) ^ (53 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlogb : (84 : ℝ) / 53 < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    push_cast at hlog_lt
    linarith
  have hn_real : (2600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Exact rank-amplification exponent identity for the degree-40 CRT polynomial:
`(2^(√x / 120))^40 ≤ 2^(√x / 3)` (in fact exact equality). -/
theorem param_rank_power_40 (x : ℝ) :
    ((2 : ℝ) ^ (Real.sqrt x / 120)) ^ (40 : ℕ) ≤ (2 : ℝ) ^ (Real.sqrt x / 3) := by
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos]
  have hexp : Real.sqrt x / 120 * (40 : ℕ) = Real.sqrt x / 3 := by
    push_cast
    ring
  rw [hexp]

/-! ## Section 6: Composite-Modulus Combinatorial Lemmas (Theorem 5) -/

/-- `ℓ`-way `AND`-pigeonhole lemma (Theorem 5b):
Given `ℓ ≥ 1` Boolean predicates `A : Fin ℓ → Ω → Bool` on a finite domain `Ω`,
let `C(x) = ∀ q, A q x = true` (the `ℓ`-way `AND`). Then:
1. `∑ q, #{x | A q x ≠ C x} ≤ (ℓ - 1) * #{x | C x = false}`, and
2. there exists `q : Fin ℓ` such that `ℓ * #{x | A q x ≠ C x} ≤ (ℓ - 1) * #{x | C x = false}`.
When `Pr[C = false] ≤ 1/2 + ε`, this yields `Pr[A q = C] ≥ 1/2 + 1/(2ℓ) - ε`. -/
theorem ell_way_and_pigeonhole
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Fin ℓ → Ω → Bool) :
    let C : Ω → Bool := fun x => decide (∀ q : Fin ℓ, A q x = true)
    (∑ q : Fin ℓ, (Finset.univ.filter fun x : Ω => A q x ≠ C x).card ≤
      (ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card) ∧
    (∃ q : Fin ℓ, ℓ * (Finset.univ.filter fun x : Ω => A q x ≠ C x).card ≤
      (ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card) := by
  dsimp only
  set C : Ω → Bool := fun x => decide (∀ q : Fin ℓ, A q x = true)
  -- Pointwise bound: for every `x`, `#{q | A q x ≠ C x} ≤ if C x = false then ℓ - 1 else 0`.
  have hpt : ∀ x : Ω,
      (Finset.univ.filter fun q : Fin ℓ => A q x ≠ C x).card ≤
        if C x = false then ℓ - 1 else 0 := by
    intro x
    by_cases hC : C x = true
    · rw [hC]
      have hall : ∀ q : Fin ℓ, A q x = true := by
        simpa [C] using hC
      have hempty : (Finset.univ.filter fun q : Fin ℓ => A q x ≠ true) = ∅ := by
        ext q
        simp [hall q]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hCf : C x = false := Bool.eq_false_iff.mpr hC
      rw [hCf]
      simp only [↓reduceIte]
      have hex : ∃ q₀ : Fin ℓ, A q₀ x = false := by
        by_contra hnone
        push Not at hnone
        have hall : ∀ q : Fin ℓ, A q x = true := fun q =>
          Bool.eq_true_of_not_eq_false (hnone q)
        have hCt : C x = true := by simp [C, hall]
        exact hC hCt
      obtain ⟨q₀, hq₀⟩ := hex
      have hsub : (Finset.univ.filter fun q : Fin ℓ => A q x ≠ false) ⊆
          Finset.univ.erase q₀ := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ q⟩
        intro hqq0
        subst hqq0
        exact hq hq₀
      calc (Finset.univ.filter fun q : Fin ℓ => A q x ≠ false).card
          ≤ (Finset.univ.erase q₀).card := Finset.card_le_card hsub
        _ = ℓ - 1 := by simp [Finset.card_erase_of_mem]
  have hsum : ∑ q : Fin ℓ, (Finset.univ.filter fun x : Ω => A q x ≠ C x).card ≤
      (ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card := by
    calc ∑ q : Fin ℓ, (Finset.univ.filter fun x : Ω => A q x ≠ C x).card
        = ∑ q : Fin ℓ, ∑ x : Ω, if A q x ≠ C x then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => Finset.card_filter _ _
      _ = ∑ x : Ω, ∑ q : Fin ℓ, if A q x ≠ C x then 1 else 0 := Finset.sum_comm
      _ = ∑ x : Ω, (Finset.univ.filter fun q : Fin ℓ => A q x ≠ C x).card := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ x : Ω, (if C x = false then ℓ - 1 else 0) := Finset.sum_le_sum fun x _ => hpt x
      _ = (ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            mul_comm]
  refine ⟨hsum, ?_⟩
  -- Pigeonhole over `q : Fin ℓ` (nonempty since `0 < ℓ`).
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ q : Fin ℓ, ℓ * (Finset.univ.filter fun x : Ω => A q x ≠ C x).card >
      ∑ _q : Fin ℓ, (ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card := by
    exact Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) (fun q _ => hnone q)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
  have hmul : ℓ * ∑ q : Fin ℓ, (Finset.univ.filter fun x : Ω => A q x ≠ C x).card ≤
      ℓ * ((ℓ - 1) * (Finset.univ.filter fun x : Ω => C x = false).card) :=
    Nat.mul_le_mul_left ℓ hsum
  omega

/-- Orbit 3b 3-way disjoint-error bound (Theorem 5a):
For the Orbit 3b accepting set `A = {0, 3, 4} ⊆ ZMod 6`, comparing `f(z) = 1[z ∈ {0, 3, 4}]`
against the three pure-modulus predicates
- `g₁(z) = 1[z ∈ {0, 3}]` (pure mod 3, disagrees only on `z = 4`),
- `g₂(z) = 1[z ∈ {0, 2, 4}]` (pure mod 2, disagrees only on `z ∈ {2, 3}`),
- `g₃(z) = 1[z ∈ {0, 1, 3, 4}]` (pure mod 3, disagrees only on `z = 1`),
the three error sets are pairwise disjoint. Hence for ANY map `S : Ω → ZMod 6` on a finite
domain `Ω`, `err(g₁ ∘ S, f ∘ S) + err(g₂ ∘ S, f ∘ S) + err(g₃ ∘ S, f ∘ S) ≤ |Ω|`,
so at least one of `g₁, g₂, g₃` agrees with `f ∘ S` on at least `2/3` of `Ω`. -/
theorem orbit3b_three_way_disjoint_error
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : Ω → ZMod 6) :
    let f : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 3 ∨ z = 4)
    let g₁ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 3)
    let g₂ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 2 ∨ z = 4)
    let g₃ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4)
    (Finset.univ.filter fun x : Ω => g₁ (S x) ≠ f (S x)).card +
    (Finset.univ.filter fun x : Ω => g₂ (S x) ≠ f (S x)).card +
    (Finset.univ.filter fun x : Ω => g₃ (S x) ≠ f (S x)).card ≤ Fintype.card Ω := by
  dsimp only
  set f : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 3 ∨ z = 4)
  set g₁ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 3)
  set g₂ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 2 ∨ z = 4)
  set g₃ : ZMod 6 → Bool := fun z => decide (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4)
  have hpt : ∀ z : ZMod 6,
      (if g₁ z ≠ f z then 1 else 0) +
      (if g₂ z ≠ f z then 1 else 0) +
      (if g₃ z ≠ f z then 1 else 0) ≤ 1 := by
    decide
  calc (Finset.univ.filter fun x : Ω => g₁ (S x) ≠ f (S x)).card +
       (Finset.univ.filter fun x : Ω => g₂ (S x) ≠ f (S x)).card +
       (Finset.univ.filter fun x : Ω => g₃ (S x) ≠ f (S x)).card
      = ∑ x : Ω, ((if g₁ (S x) ≠ f (S x) then 1 else 0) +
                  (if g₂ (S x) ≠ f (S x) then 1 else 0) +
                  (if g₃ (S x) ≠ f (S x) then 1 else 0)) := by
        simp only [Finset.card_filter, Finset.sum_add_distrib]
    _ ≤ ∑ _x : Ω, 1 := Finset.sum_le_sum fun x _ => hpt (S x)
    _ = Fintype.card Ω := by simp

end F2Rigidity

#print axioms F2Rigidity.f4_three_block_reconstruction
#print axioms F2Rigidity.f4_two_shift_trace_identity
#print axioms F2Rigidity.three_block_disjoint_and_eval
#print axioms F2Rigidity.three_block_error_transfer
#print axioms F2Rigidity.three_block_rank_transfer
#print axioms F2Rigidity.char2_majority_P3
#print axioms F2Rigidity.char2_frobenius_rank_le
#print axioms F2Rigidity.hadamard_rank_le
#print axioms F2Rigidity.char2_P3_matrix_rank_le
#print axioms F2Rigidity.ternary_character_sum
#print axioms F2Rigidity.unitary_swap_identity
#print axioms F2Rigidity.swap_circuit_no_sqrt3
#print axioms F2Rigidity.staircase_rank_le
#print axioms F2Rigidity.one_bucket_staircase_approx
#print axioms F2Rigidity.crt_divisibility_contradiction
#print axioms F2Rigidity.param_n_log2_3_gt_4120
#print axioms F2Rigidity.param_rank_power_40
#print axioms F2Rigidity.ell_way_and_pigeonhole
#print axioms F2Rigidity.orbit3b_three_way_disjoint_error
