module
public import WeightedWindowRow
public import WeightedWindowColumn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Window
open Finset
open scoped InnerProductSpace

abbrev Space (M : ℕ) := EuclideanSpace ℝ (Fin M × Fin 2)

private def pack (M : ℕ) (f g : ℕ → ℝ) : Space M :=
  WithLp.toLp 2 fun j => if j.2 = 0 then f j.1 else g j.1

private theorem inner_pack (M : ℕ) (f g u v : ℕ → ℝ) :
    ⟪pack M f g, pack M u v⟫_ℝ = ∑ j ∈ range M, (f j * u j + g j * v j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp [pack, mul_comm]

private theorem norm_pack (M : ℕ) (f g : ℕ → ℝ) :
    ‖pack M f g‖ ^ 2 = ∑ j ∈ range M, (f j ^ 2 + g j ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_pack]; simp only [sq]

/-- One pair of real Euclidean maps works for every integer pair at distance
at least `δ`. No ordering or separation within either side is required. -/
theorem cauchy_factors (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ U V : ℕ → Space (N+⌈δ/2⌉₊), (∀ a ≤ N, ‖U a‖ ^ 2 ≤ 8/δ) ∧
      (∀ b, ‖V b‖ ^ 2 ≤ 8/δ) ∧ ∀ a b, a ≤ N → δ ≤ (Nat.dist a b : ℝ) →
        ⟪U a,V b⟫_ℝ = 1 / ((b : ℝ) - a) := by
  let L := ⌈δ/2⌉₊
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr hl
  have ge : δ/2 ≤ (L:ℝ) := Nat.le_ceil _
  have lt : (L:ℝ) < δ/2+1 := Nat.ceil_lt_add_one (by positivity)
  have bound : 4 / (L:ℝ) ≤ 8/δ := (div_le_div_iff₀ hL hd).mpr (by linarith)
  refine ⟨fun a => Real.sqrt 2 • pack (N+L) (left L a) (ramp L a),
    fun b => (Real.sqrt 2)⁻¹ • pack (N+L) (right L b) (slope L b), ?_, ?_, ?_⟩
  · intro a ha
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), norm_pack]
    exact (mul_le_mul_of_nonneg_left (row_bound hl ha) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_div_assoc]; norm_num; exact bound)
  · intro b
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num), norm_pack]
    apply (mul_le_mul_of_nonneg_left (column_bound (N+L) b hl) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans
    rw [← mul_div_assoc]; norm_num; exact bound
  · intro a b ha sep
    have near : 2*L < Nat.dist a b + 2 := by
      have : 2*(L:ℝ) < Nat.dist a b + (2:ℝ) := by linarith
      exact_mod_cast this
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, inner_pack]
    exact window_inner hl ha (by omega)

/-- On a count rectangle the bit and reciprocal factors give the unit
identity, with both one-string charges explicit. -/
theorem rectangle_witness {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (m : ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ U V : Cube (Fin N) → Fin N → Space (N+⌈δ/2⌉₊),
      (∀ x, (sites x).card ≤ 2*m → ∑ i, v i * ‖U x i‖ ^ 2 ≤ 3 * (8/δ) * gauge v m) ∧
      (∀ y, (sites y).card ≤ 2*m → ∑ i, v i * ‖V y i‖ ^ 2 ≤ 3 * (8/δ) * gauge v m) ∧
      ∀ x y, (sites x).card ≤ 2*m → (sites y).card ≤ 2*m →
        δ ≤ (Nat.dist (sites x).card (sites y).card : ℝ) →
        ∑ i ∈ univ.filter (fun i => x i ≠ y i), ⟪U x i, V y i⟫_ℝ = 1 := by
  obtain ⟨F,G,hF,hG,eq⟩ := cauchy_factors N hd
  have size (x : Cube (Fin N)) : (sites x).card ≤ N := by simpa using card_le_univ (sites x)
  refine ⟨rectangleVector v m false F, rectangleVector v m true G,
    fun x hx => rectangleVector_cost v m false F x _ hv hx (hF _ (size x)),
    fun y hy => rectangleVector_cost v m true G y _ hv hy (hG _), ?_⟩
  intro x y hx hy sep
  apply rectangleVector_inner v m F G x y hv hx hy _ (eq _ _ (size x) sep)
  intro same
  rw [same, Nat.dist_self, Nat.cast_zero] at sep
  exact hd.not_ge sep

#check cauchy_factors
#print axioms cauchy_factors
#check rectangle_witness
#print axioms rectangle_witness
end PartialComposition.Weighted.Window
