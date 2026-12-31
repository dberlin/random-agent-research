module

public import PachGaussianFactor
public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Matrix Real

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Coordinates in the row span of the original matrix; the common Gram
factor `B` furnishes an orthonormal frame without choosing any eigenvectors. -/
lemma orthogonal_frame [DecidableEq ι] {U : Matrix ι κ ℝ} {B : Matrix ι ι ℝ}
    (hb : B.det ≠ 0) (he : B * Bᵀ = U * Uᵀ) :
    ∃ Q : Matrix ι κ ℝ, Q * Qᵀ = 1 ∧ B * Q = U := by
  let Q := B⁻¹ * U
  have hu := isUnit_iff_ne_zero.mpr hb
  have hQ : B * Q = U := B.mul_nonsing_inv_cancel_left U hu
  refine ⟨Q, ?_, hQ⟩
  have h₁ : B * (Q * Qᵀ) * Bᵀ = B * Bᵀ := by
    rw [he, ← hQ, transpose_mul B Q]
    simp only [Matrix.mul_assoc]
  have h₂ := congrArg (fun M => B⁻¹ * (M * (Bᵀ)⁻¹)) h₁
  rw [mul_nonsing_inv_cancel_right Bᵀ _ (by rw [det_transpose]; exact hu),
    nonsing_inv_mul_cancel_left _ _ hu,
    mul_nonsing_inv_cancel_right Bᵀ _ (by rw [det_transpose]; exact hu), nonsing_inv_mul _ hu] at h₂
  exact h₂

lemma shadow_norm_le [DecidableEq ι] {Q : Matrix ι κ ℝ} (hq : Q * Qᵀ = 1) (x : κ → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x := by
  let p := Q *ᵥ x
  let v := Qᵀ *ᵥ p
  have h₁ : x ⬝ᵥ v = p ⬝ᵥ p := dotProduct_transpose_mulVec Q x p
  have h₂ : v ⬝ᵥ v = p ⬝ᵥ p := by
    rw [show v = Qᵀ *ᵥ p from rfl, dotProduct_transpose_mulVec, mulVec_mulVec, hq, one_mulVec]
  have hn : 0 ≤ (x-v) ⬝ᵥ (x-v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm v x, h₁, h₂] at hn
  change p ⬝ᵥ p ≤ _
  linarith only [hn]

/-- Append one perpendicular coordinate. -/
def pad (p : ι → ℝ) (a : ℝ) : Option ι → ℝ
  | none => a
  | some i => p i

lemma pad_dot (p : ι → ℝ) (a : ℝ) (x : Option ι → ℝ) :
    pad p a ⬝ᵥ x = a*x none + p ⬝ᵥ (fun i => x (some i)) := by
  unfold dotProduct
  rw [Fintype.sum_option]
  rfl

lemma pad_self (p : ι → ℝ) (a : ℝ) : pad p a ⬝ᵥ pad p a = a^2 + p ⬝ᵥ p := by
  rw [pad_dot, sq]
  rfl

/-- Orient the perpendicular residual to have nonnegative pairing with a
prescribed depth point. Either orientation realizes the same Gram. -/
lemma oriented_pad [DecidableEq ι] {Q : Matrix ι κ ℝ} (hq : Q * Qᵀ = 1)
    (x : κ → ℝ) (hx : x ⬝ᵥ x = 1) (z : Option ι → ℝ) :
    ∃ v : Option ι → ℝ, v ⬝ᵥ v = 1 ∧
      x ⬝ᵥ (Qᵀ *ᵥ fun i => z (some i)) ≤ v ⬝ᵥ z ∧
      ∀ p : ι → ℝ, pad p 0 ⬝ᵥ v = p ⬝ᵥ (Q *ᵥ x) := by
  let p := Q *ᵥ x
  let a := √(1 - p ⬝ᵥ p)
  have ha : a^2 = 1 - p ⬝ᵥ p := sq_sqrt (sub_nonneg.mpr ((shadow_norm_le hq x).trans_eq hx))
  let b := if 0 ≤ z none then a else -a
  have hb : b^2 = 1 - p ⬝ᵥ p := by unfold b; split <;> simp [ha]
  have hz : 0 ≤ b*z none := by
    have ha' : 0 ≤ a := sqrt_nonneg _
    unfold b
    split
    · exact mul_nonneg ha' (by assumption)
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha') (by linarith)
  refine ⟨pad p b, ?_, ?_, ?_⟩
  · rw [pad_self, hb, sub_add_cancel]
  · rw [dotProduct_transpose_mulVec, dotProduct_comm _ (Q *ᵥ x), pad_dot]
    exact le_add_of_nonneg_left hz
  · intro y
    rw [pad_dot, zero_mul, zero_add]
    rfl

end PachSelection.Orthant
