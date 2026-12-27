module

public import FormulaComposition.GridDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset Real

variable {k D m t r : ℕ} {C γ : ℝ} {H : Bits k → Bool}

private theorem norm_smooth {ψ : Bits k → ℝ} (hn : expUnif (fun z => |ψ z|) = 1)
    (hk : (k : ℝ) ≤ 2 * C * D) : expUnif (fun z => ψ z ^ 2) ≤ (2 : ℝ) ^ (2 * C * D) := by
  have hp : 0 < (Fintype.card (Bits k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : ∑ z, |ψ z| = Fintype.card (Bits k) := by
    rw [expUnif, div_eq_iff hp.ne', one_mul] at hn; exact hn
  have h (z) : |ψ z| ≤ Fintype.card (Bits k) := by
    rw [← hh]; exact single_le_sum (f := fun z => |ψ z|) (fun _ _ => abs_nonneg _) (mem_univ z)
  calc
    _ ≤ expUnif (fun z => Fintype.card (Bits k) * |ψ z|) := by
      apply expUnif_mono
      intro z
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (h z) (abs_nonneg _)
    _ = (2 : ℝ) ^ (k : ℝ) := by rw [expUnif_mul, hn]; simp [Bits]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) hk

private theorem normalize {f : Bits k → ℝ} (hp : ∀ S, S.card < D → fourier f S = 0)
    (hpos : 0 < |overlap f (fun z => boolSign (H z))|)
    (hal : γ * expUnif (fun z => |f z|) ≤ |overlap f (fun z => boolSign (H z))|)
    (hk : (k : ℝ) ≤ 2 * C * D) : ∃ ψ, Dual D C γ H ψ := by
  let n := expUnif fun z => |f z|
  let y := fun z => boolSign (H z)
  let s := if 0 ≤ overlap f y then (1 : ℝ) else -1
  have hn : 0 < n := by
    refine hpos.trans_le ((abs_expUnif_le _).trans ?_)
    simp [abs_mul, n]
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  have he : s * overlap f y = |overlap f y| := by
    unfold s; split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let ψ (z) := (s / n) * f z
  have hnorm : expUnif (fun z => |ψ z|) = 1 := by
    simp only [ψ, abs_mul, abs_div, hs, abs_of_pos hn, expUnif_mul]
    exact one_div_mul_cancel hn.ne'
  refine ⟨ψ, ?_, hnorm, ?_, norm_smooth hnorm hk⟩
  · intro S hS
    unfold fourier ψ
    rw [overlap_scale, show overlap f (character S) = 0 from hp S hS, mul_zero]
  · change γ ≤ overlap (fun z => s / n * f z) y
    rw [overlap_scale, div_mul_eq_mul_div, he, le_div_iff₀ hn]
    exact hal

/-- Explicit signed dual for any full-layer jump, including EXACT and
threshold functions. Its degree is linear in the distance to the edge. -/
theorem jump_dual (h : Jump H t) (ht : 2 * r * m ≤ t) (hk : t + 2 * r * m ≤ k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hrγ : 14 / (r : ℝ) ≤ γ)
    (hC : (k : ℝ) ≤ 2 * C * (2 * m : ℕ)) : ∃ ψ, Dual (2 * m) C (1 - γ) H ψ := by
  have ht1 : 1 ≤ t := by nlinarith
  have htr : t + r ≤ k := by nlinarith
  have hh := raw_jump h ht1 (by omega) m r hr
  apply normalize (f := raw t m r) _ (by linarith) _ hC
  · intro S hS
    rw [fourier, raw_pairing]
    exact character_annihilation ht hk ht1 htr hr S hS
  · have hle := mul_le_mul_of_nonneg_left (raw_norm k t m r hr) (sub_nonneg.mpr hγ')
    have hp : 0 ≤ 14 / (r : ℝ) := by positivity
    nlinarith

end FormulaComposition.Smooth.Grid
