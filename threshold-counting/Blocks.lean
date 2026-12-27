module

public import Digits

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset

abbrev Block (b : ℕ) := Option (Bool × Fin (b+1))
def half (b : ℕ) := 2 * 2^b
lemma half_pos (b : ℕ) : 0 < half b := by unfold half; positivity

def sign (o : Bool) : ℝ := if o then 1 else -1
@[simp] lemma abs_sign (o : Bool) : |sign o| = 1 := by cases o <;> simp [sign]

variable {b : ℕ}
def width : Block b → ℕ
  | none => 1
  | some p => len p.2.val

def freq : Block b → ℕ → ℝ
  | none, _ => 0
  | some p, j => sign p.1 * oddTurn (half b) (start p.2.val + j)

def scalar : Block b → Bool → ℕ → ℂ
  | none, _, _ => 1 / 2
  | some p, o, j => sign o * (width (some p) : ℂ) * (divisor (half b) (freq (some p) j))⁻¹

lemma width_pos (p : Block b) : 0 < width p := by
  cases p with
  | none => exact Nat.one_pos
  | some p => exact len_pos _

lemma width_bound (p : Block b) : width p ≤ 2^b := by
  cases p with
  | none => exact Nat.one_le_two_pow
  | some p =>
    have ht : 2^p.2.val ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.isLt)
    rw [← endpoint] at ht; change len p.2.val ≤ _; omega

lemma freq_affine (p : Block b) : ∃ d : ℝ, |d| * half b ≤ 1 ∧
    ∀ j : ℕ, freq p j = freq p 0 + d * j := by
  cases p with
  | none => exact ⟨0, by simp, by simp [freq]⟩
  | some p =>
    have hh := half_pos b
    refine ⟨sign p.1 / half b, ?_, fun j => ?_⟩
    · rw [abs_div, abs_sign, abs_of_pos (by positivity : (0 : ℝ) < half b), div_mul_cancel₀ _ (by positivity)]
    · simp only [freq, oddTurn, Nat.cast_add, Nat.cast_zero]; ring

private lemma divisor_lower (p : Bool × Fin (b+1)) (j : ℕ) (hj : j < width (some p)) :
    2 * (width (some p) : ℝ) ≤ ‖divisor (half b) (freq (some p) j)‖ := by
  let k := start p.2.val + j
  have ht : 2^p.2.val ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.isLt)
  rw [← endpoint] at ht
  have hk : 2*k + 1 ≤ half b := by unfold half k; change j < len p.2.val at hj; omega
  have hw : width (some p) ≤ 2*k + 1 := by
    change len p.2.val ≤ _
    unfold k; cases p.2.val <;> simp only [start, len] <;> omega
  have hh : (0 : ℝ) < half b := by exact_mod_cast half_pos b
  have he : |-(freq (some p) j)| = (2 * (k : ℝ) + 1) / (2 * half b) := by
    rw [abs_neg, freq, abs_mul, abs_sign, one_mul]; exact abs_of_nonneg (by unfold oddTurn; positivity)
  have hx : |-(freq (some p) j)| ≤ 1/2 := by
    rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 2*(k : ℝ)+1 ≤ half b by exact_mod_cast hk]
  rw [divisor, norm_mul, Complex.norm_natCast, norm_sub_rev]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (turn_lower _ hx) hh.le)
  rw [he]; field_simp
  linarith [show (width (some p) : ℝ) ≤ 2*k+1 by exact_mod_cast hw]

lemma scalar_bound (p : Block b) (o : Bool) (j : ℕ) (hj : j < width p) :
    ‖scalar p o j‖ ≤ 1 / 2 := by
  cases p with
  | none => norm_num [scalar]
  | some p =>
    have h := divisor_lower p j hj
    have hw := width_pos (some p)
    rw [scalar, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, one_mul,
      Complex.norm_natCast, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
    linarith

lemma scalar_jump (p : Block b) (o : Bool) (j : ℕ) (hj : j+1 < width p) :
    ‖scalar p o (j+1) - scalar p o j‖ ≤ 2 / width p := by
  cases p with
  | none => simp [scalar, width]
  | some p =>
    let D := fun j => divisor (half b) (freq (some p) j)
    have hw : (0 : ℝ) < width (some p) := by exact_mod_cast width_pos (some p)
    have hj' : 2 * (width (some p) : ℝ) ≤ ‖D j‖ := divisor_lower p j (by omega)
    have hn : 2 * (width (some p) : ℝ) ≤ ‖D (j+1)‖ := divisor_lower p (j+1) hj
    have h1 : 0 < ‖D j‖ := by linarith
    have h2 : 0 < ‖D (j+1)‖ := by linarith
    have hd : ‖D j - D (j+1)‖ ≤ 8 := by
      obtain ⟨d, hd, e⟩ := freq_affine (some p)
      unfold D divisor
      rw [← mul_sub, sub_sub_sub_cancel_left, norm_mul, Complex.norm_natCast, turn_dist]
      refine (mul_le_mul_of_nonneg_left (turn_upper _) (Nat.cast_nonneg _)).trans ?_
      rw [e (j+1), e j, Nat.cast_succ, show -(freq (some p) 0 + d * (j + (1 : ℝ))) -
        -(freq (some p) 0 + d * j) = -d by ring, abs_neg]
      linarith
    have he : (D (j+1))⁻¹ - (D j)⁻¹ = (D j - D (j+1)) / (D j * D (j+1)) := by
      have h := norm_pos_iff.mp h1; have h' := norm_pos_iff.mp h2; field_simp
    rw [scalar, scalar, ← mul_sub, he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_sign, one_mul, Complex.norm_natCast, norm_div, norm_mul, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hw]
    nlinarith [mul_le_mul hj' hn (by positivity) h1.le, mul_le_mul_of_nonneg_right hd (sq_nonneg (width (some p) : ℝ))]

/-- Every score and either answer, including ties, use the same frequency list. -/
def thresholdDigit (p : Block b) (o : Bool) (s : ℤ) : Digit where
  m := width p
  pos := width_pos p
  value := fun j => scalar p o j * turn (freq p j * s)
  budget := 16 * ((b : ℝ) + 2)
  nonneg := by positivity
  twisted := by
    intro θ
    obtain ⟨d, _, he⟩ := freq_affine p
    obtain ⟨c,hc,eq⟩ := twisted_expansion (width_pos p) (width_bound p)
      (scalar p o) (scalar_bound p o) (scalar_jump p o) (d*s + θ)
    refine ⟨fun u => turn (freq p 0 * s) * c u, ?_, fun j hj => ?_⟩
    · simp only [norm_mul, norm_turn, one_mul]; linarith [Nat.cast_nonneg (α := ℝ) b]
    simp only [mul_assoc, ← mul_sum]
    rw [← eq j hj, mul_left_comm (turn _), ← turn_add, ← turn_add, he j]; congr 2; ring

/-- The uniform means of all blocks reconstruct the comparison exactly. -/
theorem threshold_identity (o : Bool) (s : ℤ) (hs : |s| < half b) :
    (if decide (0 ≤ s) = o then (1 : ℂ) else 0) = ∑ p : Block b,
      mix (uniform (width p)) (fun j => (thresholdDigit p o s).value j.val) := by
  have e (q : Bool × Fin (b+1)) : mix (uniform (width (some q)))
      (fun j => (thresholdDigit (some q) o s).value j.val) =
      sign o * ∑ j ∈ range (len q.2.val), wave (half b) s (freq (some q) j) := by
    have hw := width_pos (some q)
    rw [mix, ← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [thresholdDigit, scalar, uniform, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, wave]
    have nz : (width (some q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
    rw [mul_comm (sign o : ℂ) _, mul_assoc (width (some q) : ℂ), mul_assoc (width (some q) : ℂ),
      inv_mul_cancel_left₀ nz, mul_assoc]
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 : mix (uniform (width (none : Block b)))
      (fun j => (thresholdDigit (none : Block b) o s).value j.val) = 1/2 := by
    change mix (uniform 1) (fun j => scalar (none : Block b) o j.val * turn (0 * s)) = _
    simp [mix, uniform, scalar]
  rw [h0]
  simp_rw [e, ← mul_sum]
  have a := dyadic_sum (fun k => wave (half b) s (oddTurn (half b) k)) b
  have z := dyadic_sum (fun k => wave (half b) s (-oddTurn (half b) k)) b
  simp only [freq, sign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, a, z]
  unfold half at hs ⊢
  rw [← mul_add, ← wave_split, odd_signed s hs]
  cases o <;> by_cases h : 0 ≤ s <;> simp [h] <;> ring

end
end ThresholdCounting
