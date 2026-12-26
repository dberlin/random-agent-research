module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# NOF3 Tensor Rigidity and FPNP Formalization

Core algebraic, combinatorial, circuit, and exponent-tradeoff theorems for
3-party Number-on-Forehead (NOF) tensor rigidity and fast rectangular/4-way
trace evaluation.
-/

namespace Nof3RigidityFpnp

open scoped BigOperators

section TensorTrace

/-- 1. 3-tensor trace identity: the triple sum of a rank-1 NOF cylinder equals
`tr(C * A * Bᵀ)`. -/
theorem nof3_triple_sum_eq_trace {β R : Type*} [Fintype β] [CommRing R]
    (A B C : Matrix β β R) :
    ∑ x₁ : β, ∑ x₂ : β, ∑ x₃ : β, A x₂ x₃ * B x₁ x₃ * C x₁ x₂ =
      Matrix.trace (C * A * B.transpose) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  calc
    ∑ x₂ : β, ∑ x₃ : β, A x₂ x₃ * B x₁ x₃ * C x₁ x₂
        = ∑ x₃ : β, ∑ x₂ : β, C x₁ x₂ * A x₂ x₃ * B x₁ x₃ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          ring
    _ = ∑ x₃ : β, (∑ x₂ : β, C x₁ x₂ * A x₂ x₃) * B x₁ x₃ := by
          refine Finset.sum_congr rfl fun x₃ _ => ?_
          rw [Finset.sum_mul]

/-- 2. Four-way pointwise product factorization of four rank-1 NOF cylinder terms. -/
theorem nof3_four_way_product_factor {β R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : β → β → R) (x₁ x₂ x₃ : β) :
    (a₁ x₂ x₃ * b₁ x₁ x₃ * c₁ x₁ x₂) *
      (a₂ x₂ x₃ * b₂ x₁ x₃ * c₂ x₁ x₂) *
      (a₃ x₂ x₃ * b₃ x₁ x₃ * c₃ x₁ x₂) *
      (a₄ x₂ x₃ * b₄ x₁ x₃ * c₄ x₁ x₂) =
    (a₁ x₂ x₃ * a₂ x₂ x₃ * a₃ x₂ x₃ * a₄ x₂ x₃) *
      (b₁ x₁ x₃ * b₂ x₁ x₃ * b₃ x₁ x₃ * b₄ x₁ x₃) *
      (c₁ x₁ x₂ * c₂ x₁ x₂ * c₃ x₁ x₂ * c₄ x₁ x₂) := by
  ring

/-- 3. Four-way triple sum of rank-1 NOF cylinders reduces to a single matrix trace
of Hadamard-product matrices. -/
theorem nof3_four_way_sum_eq_trace {β R : Type*} [Fintype β] [CommRing R]
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Matrix β β R) :
    ∑ x₁ : β, ∑ x₂ : β, ∑ x₃ : β,
      (a₁ x₂ x₃ * b₁ x₁ x₃ * c₁ x₁ x₂) *
      (a₂ x₂ x₃ * b₂ x₁ x₃ * c₂ x₁ x₂) *
      (a₃ x₂ x₃ * b₃ x₁ x₃ * c₃ x₁ x₂) *
      (a₄ x₂ x₃ * b₄ x₁ x₃ * c₄ x₁ x₂) =
      Matrix.trace
        ((Matrix.of fun i j => c₁ i j * c₂ i j * c₃ i j * c₄ i j) *
          (Matrix.of fun i j => a₁ i j * a₂ i j * a₃ i j * a₄ i j) *
          (Matrix.of fun i j => b₁ i j * b₂ i j * b₃ i j * b₄ i j).transpose) := by
  rw [← nof3_triple_sum_eq_trace]
  refine Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun x₂ _ =>
      Finset.sum_congr rfl fun x₃ _ => ?_
  simp only [Matrix.of_apply]
  exact nof3_four_way_product_factor a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ x₁ x₂ x₃

end TensorTrace

section FieldDescent

/-- 4. Applying an additive map `ψ : K →+ F` never increases support size. -/
theorem field_descent_supp_le {α K F : Type*} [Fintype α] [DecidableEq K] [DecidableEq F]
    [AddZeroClass K] [AddZeroClass F] (S : α → K) (ψ : K →+ F) :
    (Finset.univ.filter (fun x : α => ψ (S x) ≠ 0)).card ≤
      (Finset.univ.filter (fun x : α => S x ≠ 0)).card := by
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro hzero
  apply hx
  rw [hzero, map_zero]

/-- 5. Field descent over a `κ`-dimensional basis expands a rank-`R` 3-tensor over `K`
into a sum of `R * κ * κ` rank-1 3-tensors over `F`. -/
theorem field_descent_rank_bound {β F K : Type*} {R κ : ℕ}
    [CommRing F] [CommRing K] [Algebra F K]
    (ψ : K →ₗ[F] F) (θ : Fin κ → K)
    (a b : Fin R → β → β → K) (c : Fin R → β → β → K)
    (a' b' : Fin R → Fin κ → β → β → F)
    (ha : ∀ j x₂ x₃, a j x₂ x₃ = ∑ u : Fin κ, a' j u x₂ x₃ • θ u)
    (hb : ∀ j x₁ x₃, b j x₁ x₃ = ∑ v : Fin κ, b' j v x₁ x₃ • θ v)
    (x₁ x₂ x₃ : β) :
    ψ (∑ j : Fin R, a j x₂ x₃ * b j x₁ x₃ * c j x₁ x₂) =
      ∑ j : Fin R, ∑ u : Fin κ, ∑ v : Fin κ,
        a' j u x₂ x₃ * b' j v x₁ x₃ * ψ (θ u * θ v * c j x₁ x₂) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha j x₂ x₃, hb j x₁ x₃]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmul :
      (a' j u x₂ x₃ • θ u) * (b' j v x₁ x₃ • θ v) * c j x₁ x₂ =
        (a' j u x₂ x₃ * b' j v x₁ x₃) • (θ u * θ v * c j x₁ x₂) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, mul_smul]
  rw [hmul, map_smul, smul_eq_mul]

/-- 6. The index set of the descended decomposition has exact cardinality `κ ^ 2 * R`. -/
theorem field_descent_rank_card (R κ : ℕ) :
    Fintype.card (Fin R × Fin κ × Fin κ) = κ ^ 2 * R := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

end FieldDescent

section Padding

/-- 7. Averaging / pigeonhole over `2 ^ r` padding slices preserves sparsity. -/
theorem padding_averaging_sparsity {α F : Type*} [Fintype α] [DecidableEq F] [Zero F]
    (r : ℕ) (S : α × Fin (2 ^ r) → F) :
    ∃ z : Fin (2 ^ r),
      (Finset.univ.filter (fun x : α => S (x, z) ≠ 0)).card * 2 ^ r ≤
        (Finset.univ.filter (fun p : α × Fin (2 ^ r) => S p ≠ 0)).card := by
  have hsum :
      ∑ z : Fin (2 ^ r), (Finset.univ.filter (fun x : α => S (x, z) ≠ 0)).card =
        (Finset.univ.filter (fun p : α × Fin (2 ^ r) => S p ≠ 0)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  have hne : (Finset.univ : Finset (Fin (2 ^ r))).Nonempty := by
    refine ⟨⟨0, Nat.two_pow_pos r⟩, Finset.mem_univ _⟩
  by_contra hall
  push Not at hall
  have hlt :
      ∑ z : Fin (2 ^ r), (Finset.univ.filter (fun p : α × Fin (2 ^ r) => S p ≠ 0)).card <
        ∑ z : Fin (2 ^ r), (Finset.univ.filter (fun x : α => S (x, z) ≠ 0)).card * 2 ^ r :=
    Finset.sum_lt_sum_of_nonempty hne (fun z _ => hall z)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    ← Finset.sum_mul, hsum] at hlt
  exact lt_irrefl _ hlt

end Padding

section ModulusAmplification

/-- 8. Modulus amplification at `0`: `p^k ∣ y → p^(2k) ∣ (3y^2 - 2y^3)`. -/
theorem mod_amp_step_zero {p y : ℤ} {k : ℕ} (h : p ^ k ∣ y) :
    p ^ (2 * k) ∣ (3 * y ^ 2 - 2 * y ^ 3) := by
  rcases h with ⟨q, rfl⟩
  refine ⟨3 * q ^ 2 - 2 * p ^ k * q ^ 3, ?_⟩
  rw [pow_mul', sq]
  ring

/-- 9. Modulus amplification at `1`: `p^k ∣ (y - 1) → p^(2k) ∣ ((3y^2 - 2y^3) - 1)`. -/
theorem mod_amp_step_one {p y : ℤ} {k : ℕ} (h : p ^ k ∣ (y - 1)) :
    p ^ (2 * k) ∣ ((3 * y ^ 2 - 2 * y ^ 3) - 1) := by
  rcases h with ⟨q, hq⟩
  have hy : y = p ^ k * q + 1 := by linarith
  rw [hy]
  refine ⟨-(q ^ 2 * (2 * (p ^ k * q) + 3)), ?_⟩
  rw [pow_mul', sq]
  ring

/-- 10. Over `ℤ`, a sum of squares vanishes iff every term vanishes. -/
theorem sum_sq_eq_zero_iff_all_zero {α : Type*} [Fintype α] (E : α → ℤ) :
    ∑ x : α, (E x) ^ 2 = 0 ↔ ∀ x : α, E x = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (E x))]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- 11. If `|E x| ≤ 1`, `|α| < M`, and `M ∣ ∑ (E x)^2`, then `E` is identically zero. -/
theorem mod_sum_sq_implies_zero {α : Type*} [Fintype α] (E : α → ℤ) (M : ℕ)
    (hbound : ∀ x : α, |E x| ≤ 1) (hcard : Fintype.card α < M)
    (hdvd : (M : ℤ) ∣ ∑ x : α, (E x) ^ 2) :
    ∀ x : α, E x = 0 := by
  rw [← sum_sq_eq_zero_iff_all_zero]
  have hnonneg : 0 ≤ ∑ x : α, (E x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg (E x))
  have hle : ∑ x : α, (E x) ^ 2 ≤ (Fintype.card α : ℤ) := by
    calc
      ∑ x : α, (E x) ^ 2 ≤ ∑ _x : α, (1 : ℤ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx := abs_le.mp (hbound x)
        nlinarith
      _ = (Fintype.card α : ℤ) := by simp
  have hlt : ∑ x : α, (E x) ^ 2 < (M : ℤ) :=
    lt_of_le_of_lt hle (Int.ofNat_lt.mpr hcard)
  rcases hdvd with ⟨q, hq⟩
  have hMpos : (0 : ℤ) < (M : ℤ) := by omega
  have hq0 : 0 ≤ q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  have hq_eq : q = 0 := by omega
  rw [hq, hq_eq, mul_zero]

end ModulusAmplification

section BenesSwap

/-- Boolean NAND gate. -/
def nand (a b : Bool) : Bool := !(a && b)

/-- 12. Beneš conditional swap implemented by 4 NAND gates. -/
theorem nand_conditional_swap (z₀ x y : Bool) :
    let z₁ := nand z₀ z₀
    let z₂ := nand z₀ y
    let z₃ := nand z₁ x
    nand z₂ z₃ = if z₀ then y else x := by
  cases z₀ <;> cases x <;> cases y <;> rfl

end BenesSwap

section ExponentsAndTradeoffs

/-- 13. Pure-`L` 4-way sum exponent saving: `R ≤ B^((3 - ω₀)/4 - δ)` implies
`R^4 * B^(ω₀ + δ) ≤ B^(3 - 3δ)`. -/
theorem pure_L_exponent_saving {R B ω₀ δ : ℝ} (hB : 0 < B) (hR0 : 0 ≤ R)
    (hR : R ≤ B ^ ((3 - ω₀) / 4 - δ)) :
    R ^ 4 * B ^ (ω₀ + δ) ≤ B ^ (3 - 3 * δ) := by
  have hpow : R ^ 4 ≤ (B ^ ((3 - ω₀) / 4 - δ)) ^ 4 :=
    pow_le_pow_left₀ hR0 hR 4
  have hBpow : 0 ≤ B ^ (ω₀ + δ) := Real.rpow_nonneg hB.le _
  calc
    R ^ 4 * B ^ (ω₀ + δ) ≤ (B ^ ((3 - ω₀) / 4 - δ)) ^ 4 * B ^ (ω₀ + δ) :=
      mul_le_mul_of_nonneg_right hpow hBpow
    _ = B ^ (((3 - ω₀) / 4 - δ) * (4 : ℕ)) * B ^ (ω₀ + δ) := by
      rw [← Real.rpow_natCast (B ^ ((3 - ω₀) / 4 - δ)) 4, ← Real.rpow_mul hB.le]
    _ = B ^ ((((3 - ω₀) / 4 - δ) * (4 : ℕ)) + (ω₀ + δ)) := by
      rw [← Real.rpow_add hB]
    _ = B ^ (3 - 3 * δ) := by
      congr 1
      norm_num
      ring

/-- 14. Concrete WXXZ (`ω₀ = 2.371552`) exponent rate in `N = B^3`:
for `0 < δ < 0.00021`, `((3 - ω₀) / 4 - δ) / 3 > 0.0523`. -/
theorem omega_wxxz_concrete_rate {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 0.00021) :
    ((3 - (2.371552 : ℝ)) / 4 - δ) / 3 > 0.0523 := by
  linarith

/-- 15. Concrete Strassen (`ω₀ = 2.8074`) exponent rate in `N = B^3`:
for `0 < δ < 0.00015`, `((3 - ω₀) / 4 - δ) / 3 > 0.016`. -/
theorem omega_strassen_concrete_rate {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 0.00015) :
    ((3 - (2.8074 : ℝ)) / 4 - δ) / 3 > 0.016 := by
  linarith

/-- 16. Rigidity sparsity exponent with WXXZ (`ω₀ = 2.371552`):
`1 - ((3 - ω₀) / 4 - δ) / 3 > 0.9476`. -/
theorem rigidity_sparsity_exponent {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 0.00021) :
    1 - ((3 - (2.371552 : ℝ)) / 4 - δ) / 3 > 0.9476 := by
  linarith

/-- 17. For `ω₀ ≥ 2` and `δ > 0`, `2 * ((3 - ω₀) / 4 - δ) < 1 / 2 < 1`,
showing `R^2 ≪ B` and hence `R B^2 ≪ N / R`. -/
theorem r_squared_lt_B {ω₀ δ : ℝ} (hω : 2 ≤ ω₀) (hδ : 0 < δ) :
    2 * ((3 - ω₀) / 4 - δ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  constructor <;> linarith

/-- 18. Deterministic 3-party NOF is subsumed by 3-party `⊕`-NOF:
the indicator of a pairwise disjoint union of `R` sets equals their `ℤ/2ℤ` sum. -/
theorem det_nof_subsumed_by_xor_nof {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j)) (x : α) :
    (if ∃ i : ι, x ∈ S i then (1 : ZMod 2) else 0) =
      ∑ i : ι, (if x ∈ S i then (1 : ZMod 2) else 0) := by
  by_cases hx : ∃ i : ι, x ∈ S i
  · rcases hx with ⟨i, hi⟩
    have hex : ∃ k : ι, x ∈ S k := ⟨i, hi⟩
    simp only [hex, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte]
    · intro j _ hji
      have hnot : x ∉ S j := Finset.disjoint_left.mp (hdisj i j hji.symm) hi
      simp only [hnot, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · simp only [hx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : x ∉ S i := fun hi => hx ⟨i, hi⟩
    simp only [hnot, ↓reduceIte]

end ExponentsAndTradeoffs

end Nof3RigidityFpnp
