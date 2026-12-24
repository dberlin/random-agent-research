module
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic
@[expose] public section
namespace PartialComposition.Weighted
open Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : E ≃ₗᵢ[ℂ] E) (e : E) (T : ℕ)

/-- Average of the first `T` iterates, starting with the identity. -/
def walkMean := ((T : ℂ)⁻¹) • ∑ j ∈ range T, (U ^ j) e

def walkQ := ‖walkMean U e T‖ ^ 2

theorem walkQ_bounds (he : ‖e‖ = 1) : 0 ≤ walkQ U e T ∧ walkQ U e T ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h : ‖walkMean U e T‖ ≤ 1 := by
    rw [walkMean, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (T : ℝ)⁻¹ * ∑ j ∈ range T, ‖(U ^ j) e‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (T : ℝ)⁻¹ * T := by simp [he]
      _ ≤ 1 := inv_mul_le_one_of_le₀ le_rfl (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow _)

variable {U e T} {H V : E} {W : ℝ}

/-- Averaging preserves the component along every fixed vector. -/
theorem walkMean_inner (e : E) (hT : 0 < T) (hH : U H = H) :
    ⟪H, walkMean U e T⟫_ℂ = ⟪H, e⟫_ℂ := by
  have fixH (j : ℕ) : (U ^ j) H = H := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ]
      change (U ^ j) (U H) = H
      rw [hH, ih]
  have h (j : ℕ) : ⟪H, (U ^ j) e⟫_ℂ = ⟪H, e⟫_ℂ := by
    simpa only [fixH] using (U ^ j).inner_map_map H e
  rw [walkMean, inner_smul_right, inner_sum]
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hT.ne') _

theorem walkQ_fixed (hT : 0 < T) (hH : U H = H) (heH : ⟪H, e⟫_ℂ = 1) :
    1 / ‖H‖ ^ 2 ≤ walkQ U e T := by
  have h := norm_inner_le_norm (𝕜 := ℂ) H (walkMean U e T)
  rw [walkMean_inner e hT hH, heH, norm_one] at h
  have hp : 0 < ‖H‖ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h) (norm_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < ‖H‖ ^ 2), mul_comm, walkQ, ← mul_pow]
  simpa using pow_le_pow_left₀ zero_le_one h 2

theorem walkQ_positive (hT : 0 < T) (hH : U H = H) (heH : ⟪H, e⟫_ℂ = 1)
    (hsize : ‖H‖ ^ 2 ≤ 5 / 4) : 4 / 5 ≤ walkQ U e T := by
  have hn : H ≠ 0 := by rintro rfl; simp at heH
  apply le_trans _ (walkQ_fixed hT hH heH)
  rw [le_div_iff₀ (by positivity : 0 < ‖H‖ ^ 2)]
  linarith

/-- For a difference witness only the endpoints of its orbit survive. -/
theorem walk_telescope (T : ℕ) (hV : V - U V = (2 : ℂ) • e) :
    (2 : ℂ) • (∑ j ∈ range T, (U ^ j) e) = V - (U ^ T) V := by
  rw [smul_sum]
  calc
    _ = ∑ j ∈ range T, ((U ^ j) V - (U ^ (j + 1)) V) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← map_smul, ← hV, map_sub, pow_succ]
      rfl
    _ = _ := sum_range_sub' (fun j => (U ^ j) V) T

theorem walkQ_difference (T : ℕ) (hV : V - U V = (2 : ℂ) • e) :
    walkQ U e T ≤ ‖V‖ ^ 2 / (T : ℝ) ^ 2 := by
  have h := norm_sub_le V ((U ^ T) V)
  rw [← walk_telescope T hV, norm_smul, LinearIsometryEquiv.norm_map] at h
  norm_num at h
  rw [walkQ, walkMean, norm_smul, norm_inv, Complex.norm_natCast, ← div_pow, div_eq_inv_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2

theorem walkQ_negative (hV : V - U V = (2 : ℂ) • e) (hsize : ‖V‖ ^ 2 ≤ 1 + 16 * W ^ 2)
    (hW : 1 ≤ W) (hT : 20 * W ≤ (T : ℝ)) :
    walkQ U e T ≤ (1 + 16 * W ^ 2) / (T : ℝ) ^ 2 ∧
    (1 + 16 * W ^ 2) / (T : ℝ) ^ 2 < 1 / 5 := by
  refine ⟨(walkQ_difference T hV).trans (div_le_div_of_nonneg_right hsize (sq_nonneg _)), ?_⟩
  have ht : 0 < (T : ℝ) := by linarith
  rw [div_lt_iff₀ (pow_pos ht 2)]
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 20 * W) hT 2]

/-- The same test works globally and on either promise, with the paper's time cutoff. -/
theorem walkQ_test (U : E ≃ₗᵢ[ℂ] E) (he : ‖e‖ = 1) (hW : 1 ≤ W) :
    let q := walkQ U e ⌈20 * W⌉₊
    (0 ≤ q ∧ q ≤ 1) ∧
    (∀ H, U H = H → ⟪H, e⟫_ℂ = 1 → ‖H‖ ^ 2 ≤ 5 / 4 → 4 / 5 ≤ q) ∧
    (∀ V, V - U V = (2 : ℂ) • e → ‖V‖ ^ 2 ≤ 1 + 16 * W ^ 2 → q < 1 / 5) := by
  have hT := Nat.le_ceil (20 * W)
  refine ⟨walkQ_bounds U e _ he, fun _ => walkQ_positive (Nat.ceil_pos.mpr (by linarith)),
    fun _ hV hs => ?_⟩
  obtain ⟨h, h'⟩ := walkQ_negative hV hs hW hT
  exact h.trans_lt h'

#check walkQ_test
#print axioms walkQ_test
end
end PartialComposition.Weighted
