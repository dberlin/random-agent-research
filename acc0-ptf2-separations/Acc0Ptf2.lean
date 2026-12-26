module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

/-!
# Formalized Core Lemmas for `ACC⁰ ∘ PTF₂` and `E^NP` Cross-Rank Separations

This module machine-checks the core algebraic, geometric-convexity, linear-algebraic,
and exponent-tradeoff lemmas underlying the paper:
*Unconditional Circuit Lower Bounds for `ACC⁰ ∘ PTF₂` and Constant-Depth Threshold
Circuits with Polynomial Cross-Rank*:

1. **`cross_partition_halfspace_lift`**: Exact bilinear halfspace lift in `ℝ^(r₀ + 1)`:
   `x₁ᵀ (U Vᵀ) x₂ + f(x₁) + h(x₂) = ⟨Φ(x₁), Ψ(x₂)⟩ + h(x₂)`.
2. **`simplex_verifier_sound_ge0` & `simplex_verifier_sound_lt0`**: 100% tie-safe
   convexity soundness for exact rational/real simplex-vertex halfspace verification.
3. **`shrunk_simplex_strict_interior_crossing`**: Contracting a simplex toward its
   centroid by `1 - ε` (`ε ∈ (0, 1)`) guarantees that any hyperplane touching or
   crossing the shrunk closed simplex `Δ'` strictly separates the original simplex `Δ`.
4. **`projection_rank_bound`**: Projection closure `rank(Pᵀ M P) ≤ rank(M)` under
   1-local projections `y = P r + c`.
5. **`waring_cross_rank_bound`**: Exact binomial cross-term decomposition of a degree-`k`
   Waring power `(a + b)^k - a^k - b^k` into `k - 1` rank-1 summands.
6. **`theorem2_wire_rank_tradeoff`**: Exact real exponent inequality
   `W^(β_d) * n^α ≤ n^(1 - β_d * ε)` for `W ≤ n^((1 - α) * (1 + 1 / (2^(d-1) - 1)) - ε)`.
7. **`vertex_cover_rank_bound`**: For any matrix `S` whose nonzero entries are covered
   by a vertex cover `C`, `rank(S) ≤ 2 * C.card` (the core of the Matching-Rank Lemma
   `rank(S) ≤ 2 τ(G) ≤ 4 ν(G)` in Theorem 5).
-/

namespace Acc0Ptf2

open Finset BigOperators Matrix

/-! ## Section 1: Cross-Partition Halfspace Lift in `ℝ^(r₀ + 1)` -/

/-- Exact bilinear halfspace lift in `ℝ^(r₀ + 1)`.
Given a rank-`r₀` cross-interaction matrix `U * Vᵀ` between `x₁ ∈ ℝ^(n₁)` and `x₂ ∈ ℝ^(n₂)`,
together with arbitrary intra-block terms `f(x₁)` and `h(x₂)`, lifting to
`Φ(x₁) = (f(x₁), Uᵀ x₁) ∈ ℝ^(r₀ + 1)` and `Ψ(x₂) = (1, Vᵀ x₂) ∈ ℝ^(r₀ + 1)`
satisfies `x₁ᵀ (U Vᵀ) x₂ + f(x₁) + h(x₂) = ⟨Φ(x₁), Ψ(x₂)⟩ + h(x₂)`. -/
theorem cross_partition_halfspace_lift
    {n₁ n₂ r₀ : ℕ}
    (U : Matrix (Fin n₁) (Fin r₀) ℝ)
    (V : Matrix (Fin n₂) (Fin r₀) ℝ)
    (x₁ : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → ℝ)
    (fx₁ hx₂ : ℝ) :
    let Φ : Fin (r₀ + 1) → ℝ := Fin.cons fx₁ (Uᵀ *ᵥ x₁)
    let Ψ : Fin (r₀ + 1) → ℝ := Fin.cons (1 : ℝ) (Vᵀ *ᵥ x₂)
    dotProduct x₁ ((U * Vᵀ) *ᵥ x₂) + fx₁ + hx₂ = dotProduct Φ Ψ + hx₂ := by
  dsimp only
  have hcons : dotProduct (Fin.cons fx₁ (Uᵀ *ᵥ x₁)) (Fin.cons (1 : ℝ) (Vᵀ *ᵥ x₂)) =
      fx₁ * 1 + dotProduct (Uᵀ *ᵥ x₁) (Vᵀ *ᵥ x₂) := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hcons, mul_one]
  have hbilin : dotProduct x₁ ((U * Vᵀ) *ᵥ x₂) = dotProduct (Uᵀ *ᵥ x₁) (Vᵀ *ᵥ x₂) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hbilin]
  ring

/-! ## Section 2: Tie-Safe Simplex Containment & Vertex-Crossing Soundness -/

/-- An affine functional `q ↦ ⟨a, q⟩ + c` on `ℝ^d` evaluated at a convex combination
`q = ∑ i, λ i • v i` equals `∑ i, λ i * (⟨a, v i⟩ + c)`. -/
private lemma affine_eval_convex_comb
    {d m : ℕ}
    (a : Fin d → ℝ) (c : ℝ)
    (v : Fin m → Fin d → ℝ)
    (lam : Fin m → ℝ)
    (hsum : ∑ i : Fin m, lam i = 1) :
    dotProduct a (fun j => ∑ i : Fin m, lam i * v i j) + c =
      ∑ i : Fin m, lam i * (dotProduct a (v i) + c) := by
  have hdot : dotProduct a (fun j => ∑ i : Fin m, lam i * v i j) =
      ∑ i : Fin m, lam i * dotProduct a (v i) := by
    simp only [dotProduct, mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdot]
  calc
    (∑ i : Fin m, lam i * dotProduct a (v i)) + c
        = (∑ i : Fin m, lam i * dotProduct a (v i)) + (∑ i : Fin m, lam i) * c := by
          rw [hsum, one_mul]
    _ = ∑ i : Fin m, (lam i * dotProduct a (v i) + lam i * c) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin m, lam i * (dotProduct a (v i) + c) := by
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Tie-safe soundness for the `≥ 0` branch of the simplex vertex verifier:
if an affine functional `f(q) = ⟨a, q⟩ + c` is `≥ 0` at every vertex `v i`, then
`f(q) ≥ 0` for every convex combination `q = ∑ i, λ i • v i`. -/
theorem simplex_verifier_sound_ge0
    {d m : ℕ}
    (a : Fin d → ℝ) (c : ℝ)
    (v : Fin m → Fin d → ℝ)
    (lam : Fin m → ℝ)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i : Fin m, lam i = 1)
    (hvert : ∀ i, 0 ≤ dotProduct a (v i) + c) :
    0 ≤ dotProduct a (fun j => ∑ i : Fin m, lam i * v i j) + c := by
  rw [affine_eval_convex_comb a c v lam hsum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg i) (hvert i)

/-- Tie-safe soundness for the `< 0` branch of the simplex vertex verifier:
if an affine functional `f(q) = ⟨a, q⟩ + c` is strictly `< 0` at every vertex `v i`,
then `f(q) < 0` for every convex combination `q = ∑ i, λ i • v i`. -/
theorem simplex_verifier_sound_lt0
    {d m : ℕ}
    (a : Fin d → ℝ) (c : ℝ)
    (v : Fin m → Fin d → ℝ)
    (lam : Fin m → ℝ)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i : Fin m, lam i = 1)
    (hvert : ∀ i, dotProduct a (v i) + c < 0) :
    dotProduct a (fun j => ∑ i : Fin m, lam i * v i j) + c < 0 := by
  rw [affine_eval_convex_comb a c v lam hsum]
  have hex : ∃ i : Fin m, 0 < lam i := by
    by_contra h
    push Not at h
    have hzero : ∀ i : Fin m, lam i = 0 := fun i => le_antisymm (h i) (hnonneg i)
    have h0 : (∑ i : Fin m, lam i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      lam i * (dotProduct a (v i) + c) ≤ 0 := fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hnonneg i) (le_of_lt (hvert i))
  have hlt : lam i₀ * (dotProduct a (v i₀) + c) < 0 :=
    mul_neg_of_pos_of_neg hi₀ (hvert i₀)
  have hsum_lt : ∑ i ∈ (Finset.univ : Finset (Fin m)),
      lam i * (dotProduct a (v i) + c) < ∑ _i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) :=
    Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
  simpa using hsum_lt

/-! ## Section 3: Shrunk Closed Simplex Strict Interior Crossing -/

/-- Contracting the `d + 1` vertices `v 0, ..., v d` of a simplex `Δ` in `ℝ^d` toward its
centroid `v̄ = (1 / (d + 1)) ∑ j, v j` by factor `1 - ε` (`ε ∈ (0, 1)`) yields vertices
`v' i = (1 - ε) v i + ε v̄` of the shrunk closed simplex `Δ' ⊂ int(Δ)`.
If an affine functional `f(q) = ⟨a, q⟩ + c` is marked CROSSED on `Δ'`—meaning it has
at least one vertex `v' i₀` with `f(v' i₀) < 0` and at least one vertex `v' j₀` with
`f(v' j₀) ≥ 0` (including exact boundary ties `f(v' j₀) = 0`)—then `f` *strictly*
separates the original simplex `Δ`: there exist vertices `v i` and `v k` with
`f(v i) < 0` and `f(v k) > 0`. -/
theorem shrunk_simplex_strict_interior_crossing
    {d : ℕ}
    (a : Fin d → ℝ) (c : ℝ)
    (v : Fin (d + 1) → Fin d → ℝ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (v' : Fin (d + 1) → Fin d → ℝ)
    (hv' : ∀ i coord, v' i coord =
      (1 - ε) * v i coord + ε * ((∑ m : Fin (d + 1), v m coord) / ((d : ℝ) + 1)))
    (hneg' : ∃ i₀, dotProduct a (v' i₀) + c < 0)
    (hnonneg' : ∃ j₀, 0 ≤ dotProduct a (v' j₀) + c) :
    (∃ i, dotProduct a (v i) + c < 0) ∧ (∃ k, 0 < dotProduct a (v k) + c) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Affine evaluation at each shrunk vertex `v' i`
  have hf' : ∀ i : Fin (d + 1),
      dotProduct a (v' i) + c =
        (1 - ε) * (dotProduct a (v i) + c) +
          ε * ((∑ m : Fin (d + 1), (dotProduct a (v m) + c)) / ((d : ℝ) + 1)) := by
    intro i
    have hdot_v' : dotProduct a (v' i) =
        (1 - ε) * dotProduct a (v i) +
          ε * ((∑ m : Fin (d + 1), dotProduct a (v m)) / ((d : ℝ) + 1)) := by
      simp only [dotProduct, hv']
      calc
        ∑ coord : Fin d,
            a coord * ((1 - ε) * v i coord + ε * ((∑ m : Fin (d + 1), v m coord) / ((d : ℝ) + 1)))
            = (1 - ε) * (∑ coord : Fin d, a coord * v i coord) +
                ε * ((∑ coord : Fin d, ∑ m : Fin (d + 1), a coord * v m coord) / ((d : ℝ) + 1)) := by
              rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun coord _ => ?_
              rw [← Finset.mul_sum]
              ring
        _ = (1 - ε) * (∑ coord : Fin d, a coord * v i coord) +
              ε * ((∑ m : Fin (d + 1), ∑ coord : Fin d, a coord * v m coord) / ((d : ℝ) + 1)) := by
              rw [Finset.sum_comm]
    have hsum_c : ∑ m : Fin (d + 1), (dotProduct a (v m) + c) =
        (∑ m : Fin (d + 1), dotProduct a (v m)) + ((d : ℝ) + 1) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [Nat.cast_add, Nat.cast_one]
    rw [hdot_v', hsum_c]
    have hne : ((d : ℝ) + 1) ≠ 0 := ne_of_gt hd_pos
    field_simp [hne]
    ring
  -- Part 1: there exists `i` with `f(v i) < 0`
  have hneg : ∃ i, dotProduct a (v i) + c < 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hneg'
    rw [hf' i₀] at hi₀
    have havg : 0 ≤ (∑ m : Fin (d + 1), (dotProduct a (v m) + c)) / ((d : ℝ) + 1) :=
      div_nonneg (Finset.sum_nonneg fun m _ => hall m) (le_of_lt hd_pos)
    have hterm1 : 0 ≤ (1 - ε) * (dotProduct a (v i₀) + c) :=
      mul_nonneg (by linarith) (hall i₀)
    have hterm2 : 0 ≤ ε * ((∑ m : Fin (d + 1), (dotProduct a (v m) + c)) / ((d : ℝ) + 1)) :=
      mul_nonneg (le_of_lt hε0) havg
    linarith
  -- Part 2: there exists `k` with `f(v k) > 0` strictly
  have hpos : ∃ k, 0 < dotProduct a (v k) + c := by
    by_contra hall
    push Not at hall
    obtain ⟨i₁, hi₁⟩ := hneg
    have hsum_neg : ∑ m : Fin (d + 1), (dotProduct a (v m) + c) < 0 := by
      have hlt : ∑ m ∈ (Finset.univ : Finset (Fin (d + 1))), (dotProduct a (v m) + c) <
          ∑ _m ∈ (Finset.univ : Finset (Fin (d + 1))), (0 : ℝ) :=
        Finset.sum_lt_sum (fun m _ => hall m) ⟨i₁, Finset.mem_univ i₁, hi₁⟩
      simpa using hlt
    have havg_neg : (∑ m : Fin (d + 1), (dotProduct a (v m) + c)) / ((d : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos hsum_neg hd_pos
    obtain ⟨j₀, hj₀⟩ := hnonneg'
    rw [hf' j₀] at hj₀
    have hterm1 : (1 - ε) * (dotProduct a (v j₀) + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (hall j₀)
    have hterm2 : ε * ((∑ m : Fin (d + 1), (dotProduct a (v m) + c)) / ((d : ℝ) + 1)) < 0 :=
      mul_neg_of_pos_of_neg hε0 havg_neg
    linarith
  exact ⟨hneg, hpos⟩

/-! ## Section 4: Projection Closure Under 1-Local Projections -/

/-- Under any linear projection `y = P r + c`, the quadratic form matrix `M` transforms
as `Pᵀ M P`, whose rank never exceeds `rank(M)`. -/
theorem projection_rank_bound
    {F : Type*} [Field F]
    {m k : ℕ}
    (M : Matrix (Fin m) (Fin m) F)
    (P : Matrix (Fin m) (Fin k) F) :
    (Pᵀ * M * P).rank ≤ M.rank := by
  calc
    (Pᵀ * M * P).rank ≤ (Pᵀ * M).rank := (Matrix.rank_mul_le (Pᵀ * M) P).trans (min_le_left _ _)
    _ ≤ M.rank := (Matrix.rank_mul_le Pᵀ M).trans (min_le_right _ _)

/-! ## Section 5: Waring Cross-Rank Decomposition for `PTF_k` -/

/-- Exact binomial cross-term identity for a degree-`k` Waring power `(a + b)^k`:
subtracting the pure intra-block terms `a^k` and `b^k` leaves the sum over
`j ∈ Ioo 0 k` (cardinality `k - 1`) of rank-1 cross-terms `C(k, j) a^j b^(k - j)`. -/
theorem waring_cross_rank_bound
    {R : Type*} [CommRing R]
    (a b : R) (k : ℕ) (hk : 1 ≤ k) :
    (a + b) ^ k - a ^ k - b ^ k =
      ∑ j ∈ Finset.Ioo 0 k, a ^ j * b ^ (k - j) * (Nat.choose k j : R) ∧
    (Finset.Ioo 0 k).card = k - 1 := by
  constructor
  · rw [add_pow]
    have hsplit : Finset.range (k + 1) =
        insert 0 (insert k (Finset.Ioo 0 k)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hk_not_mem : k ∉ Finset.Ioo 0 k := by simp
    have h0_not_mem : 0 ∉ insert k (Finset.Ioo 0 k) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert h0_not_mem, Finset.sum_insert hk_not_mem]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self]
    ring
  · simp [Nat.card_Ioo]

/-! ## Section 6: Theorem 2 Wire-vs-Cross-Rank Exponent Tradeoff -/

/-- Exact identity relating the depth-`d` LP exponent `β_d = 1 - 2^(1 - d)` to the
wire exponent `1 + 1 / (2^(d - 1) - 1)`. -/
theorem beta_d_reciprocal_identity (d : ℕ) (hd : 2 ≤ d) :
    (1 : ℝ) / (1 - (2 : ℝ) ^ (1 - (d : ℤ))) = 1 + 1 / ((2 : ℝ) ^ (d - 1) - 1) := by
  have hpow_pos : (1 : ℝ) < (2 : ℝ) ^ (d - 1) := by
    have h1 : 1 ≤ d - 1 := by omega
    calc
      (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ < (2 : ℝ) ^ (d - 1) := by
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hinv : (2 : ℝ) ^ (1 - (d : ℤ)) = ((2 : ℝ) ^ (d - 1))⁻¹ := by
    have hsub : (1 : ℤ) - (d : ℤ) = -((d - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast]
  rw [hinv]
  have h2ne : (2 : ℝ) ^ (d - 1) ≠ 0 := by linarith
  have hden1 : (2 : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
  field_simp [h2ne, hden1]
  ring

/-- Theorem 2 wire-vs-cross-rank exponent tradeoff:
for `d ≥ 2`, `β_d = 1 - 2^(1 - d) ∈ (0, 1)`, `α ∈ [0, 1)`, `ε > 0`, `n ≥ 1`, and `W ≥ 0`,
whenever `W ≤ n^((1 - α) * (1 + 1 / (2^(d - 1) - 1)) - ε)`, we have
`W^(β_d) * n^α ≤ n^(1 - β_d * ε)`. -/
theorem theorem2_wire_rank_tradeoff
    (d : ℕ) (hd : 2 ≤ d)
    (α ε n W : ℝ)
    (hn : 1 ≤ n) (hW0 : 0 ≤ W)
    (hW : W ≤ n ^ ((1 - α) * (1 + 1 / ((2 : ℝ) ^ (d - 1) - 1)) - ε)) :
    let β_d : ℝ := 1 - (2 : ℝ) ^ (1 - (d : ℤ))
    W ^ β_d * n ^ α ≤ n ^ (1 - β_d * ε) := by
  dsimp only
  set β_d : ℝ := 1 - (2 : ℝ) ^ (1 - (d : ℤ))
  have hpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (d - 1) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ < (2 : ℝ) ^ (d - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hinv : (2 : ℝ) ^ (1 - (d : ℤ)) = ((2 : ℝ) ^ (d - 1))⁻¹ := by
    have hsub : (1 : ℤ) - (d : ℤ) = -((d - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast]
  have hβ_pos : 0 < β_d := by
    change 0 < 1 - (2 : ℝ) ^ (1 - (d : ℤ))
    rw [hinv]
    have hlt : ((2 : ℝ) ^ (d - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt1
    linarith
  have hrecip : 1 + 1 / ((2 : ℝ) ^ (d - 1) - 1) = 1 / β_d :=
    (beta_d_reciprocal_identity d hd).symm
  rw [hrecip] at hW
  have hn_pos : 0 < n := by linarith
  have hW_pow : W ^ β_d ≤ (n ^ ((1 - α) * (1 / β_d) - ε)) ^ β_d :=
    Real.rpow_le_rpow hW0 hW (le_of_lt hβ_pos)
  rw [← Real.rpow_mul (le_of_lt hn_pos)] at hW_pow
  have hβ_ne : β_d ≠ 0 := ne_of_gt hβ_pos
  have hexp : ((1 - α) * (1 / β_d) - ε) * β_d + α = 1 - β_d * ε := by
    field_simp [hβ_ne]
    ring
  calc
    W ^ β_d * n ^ α
        ≤ n ^ (((1 - α) * (1 / β_d) - ε) * β_d) * n ^ α := by
          exact mul_le_mul_of_nonneg_right hW_pow (Real.rpow_nonneg (le_of_lt hn_pos) α)
    _ = n ^ (((1 - α) * (1 / β_d) - ε) * β_d + α) := by
          rw [← Real.rpow_add hn_pos]
    _ = n ^ (1 - β_d * ε) := by
          rw [hexp]

/-! ## Section 7: Vertex-Cover Rank Bound (Matching-Rank Lemma for Theorem 5) -/

/-- Helper: a matrix product `U * V` factoring through a finite type `α` has rank `≤ Fintype.card α`. -/
private lemma rank_mul_le_card_mid
    {F : Type*} [Field F] {m n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (Fin m) α F) (V : Matrix α (Fin n) F) :
    (U * V).rank ≤ Fintype.card α :=
  ((Matrix.rank_mul_le U V).trans (min_le_left _ _)).trans (Matrix.rank_le_card_width U)

/-- Helper: subadditivity of matrix rank over a field: `(A + B).rank ≤ A.rank + B.rank`. -/
private lemma rank_add_le_add
    {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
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

/-- Vertex-cover rank bound: if every nonzero entry `S i j ≠ 0` of a matrix `S` has
`i ∈ C ∨ j ∈ C` for a vertex cover `C : Finset (Fin n)`, then `S.rank ≤ 2 * C.card`.
Combined with the standard König/greedy inequality `τ(G) ≤ 2 ν(G)` for any simple
graph `G`, this yields the Matching-Rank Lemma `rank(S) ≤ 2 τ(G) ≤ 4 ν(G)`. -/
theorem vertex_cover_rank_bound
    {F : Type*} [Field F]
    {n : ℕ}
    (S : Matrix (Fin n) (Fin n) F)
    (C : Finset (Fin n))
    (hC : ∀ i j : Fin n, S i j ≠ 0 → i ∈ C ∨ j ∈ C) :
    S.rank ≤ 2 * C.card := by
  classical
  let S₁ : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i ∈ C then S i j else 0
  let S₂ : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i ∉ C then S i j else 0
  have hS : S = S₁ + S₂ := by
    ext i j
    rw [Matrix.add_apply]
    simp only [S₁, S₂, Matrix.of_apply]
    by_cases hi : i ∈ C <;> simp [hi]
  -- Factor `S₁ = U₁ * V₁` through `C`
  let U₁ : Matrix (Fin n) C F := Matrix.of fun i c => if i = c.1 then 1 else 0
  let V₁ : Matrix C (Fin n) F := Matrix.of fun c j => S c.1 j
  have hS₁ : S₁ = U₁ * V₁ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [S₁, U₁, V₁, Matrix.of_apply]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : C)]
      · simp
      · intro c _ hne
        have hne' : i ≠ c.1 := fun h => hne (Subtype.ext h.symm)
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ (⟨i, hi⟩ : C)) hmem
    · simp only [hi, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have hne' : i ≠ c.1 := fun h => hi (h ▸ c.2)
      simp [hne']
  -- Factor `S₂ = U₂ * V₂` through `C` (since `i ∉ C` and `S i j ≠ 0` implies `j ∈ C`)
  let U₂ : Matrix (Fin n) C F := Matrix.of fun i c => S₂ i c.1
  let V₂ : Matrix C (Fin n) F := Matrix.of fun c j => if c.1 = j then 1 else 0
  have hS₂ : S₂ = U₂ * V₂ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [U₂, V₂, Matrix.of_apply]
    by_cases hj : j ∈ C
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : C)]
      · simp
      · intro c _ hne
        have hne' : c.1 ≠ j := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ (⟨j, hj⟩ : C)) hmem
    · have hzero : S₂ i j = 0 := by
        simp only [S₂, Matrix.of_apply]
        by_cases hi : i ∈ C
        · simp [hi]
        · simp only [hi, not_false_eq_true, ↓reduceIte]
          by_contra hne
          rcases hC i j hne with h1 | h2
          · exact hi h1
          · exact hj h2
      rw [hzero]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have hne' : c.1 ≠ j := fun h => hj (h ▸ c.2)
      simp [hne']
  have hrank₁ : S₁.rank ≤ C.card := by
    rw [hS₁, ← Fintype.card_coe C]
    exact rank_mul_le_card_mid U₁ V₁
  have hrank₂ : S₂.rank ≤ C.card := by
    rw [hS₂, ← Fintype.card_coe C]
    exact rank_mul_le_card_mid U₂ V₂
  calc
    S.rank = (S₁ + S₂).rank := by rw [hS]
    _ ≤ S₁.rank + S₂.rank := rank_add_le_add S₁ S₂
    _ ≤ C.card + C.card := Nat.add_le_add hrank₁ hrank₂
    _ = 2 * C.card := by ring

end Acc0Ptf2
