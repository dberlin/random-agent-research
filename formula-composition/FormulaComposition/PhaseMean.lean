module

public import FormulaComposition.XorTail
public import FormulaComposition.Johnson
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Periodic

open Finset Real
open scoped ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]

noncomputable def cmean (f : X → ℂ) : ℂ := (∑ x, f x) / Fintype.card X

theorem cmean_pi [DecidableEq X] (f : X → Y → ℂ) :
    cmean (fun y : X → Y => ∏ i, f i (y i)) = ∏ i, cmean (f i) := by
  unfold cmean
  rw [← Fintype.prod_sum f, prod_div_distrib]
  simp

theorem cmean_mul (c : ℂ) (f : X → ℂ) : cmean (fun i => c * f i) = c * cmean f := by
  rw [cmean, ← mul_sum, mul_div_assoc]; rfl

theorem cmean_re (f : X → ℂ) : (cmean f).re = expUnif (fun x => (f x).re) := by
  unfold expUnif cmean
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

theorem cmean_norm [Nonempty X] (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖cmean f‖ ≤ 1 := by
  rw [cmean, norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => hf i)

theorem cmean_re_mul (f : X → ℂ) (z : ℂ) :
    ((cmean f) * conj z).re = expUnif (fun x => (f x * conj z).re) := by
  rw [← cmean_re, mul_comm]
  simp_rw [mul_comm _ (conj z), cmean_mul]

theorem cmean_sq (f : X → ℂ) : ‖cmean f‖ ^ 2 =
    expUnif (fun y => expUnif (fun x => (f x * conj (f y)).re)) := by
  simp_rw [← cmean_re_mul]
  have h (z w : ℂ) : (z * conj w).re = (w * conj z).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [h (cmean f)]
  rw [← cmean_re_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Realification preserves the real inner product exactly, and projection
onto a real-valued test extracts the real part, with no dimension loss. -/
def lift (f : X → ℂ) (p : X × Bool) : ℝ := (f p.1).re + boolSign p.2 * (f p.1).im

theorem lift_overlap (f g : X → ℂ) : overlap (lift f) (lift g) =
    (cmean (fun x => f x * conj (g x))).re := by
  rw [cmean_re, overlap]
  unfold expUnif
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have he (x : X) : (∑ b, lift f (x, b) * lift g (x, b)) = 2 * (f x * conj (g x)).re := by
    simp [lift, boolSign]; ring
  simp_rw [he, ← mul_sum]
  rw [mul_comm (Fintype.card X : ℝ), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem lift_real (f : X → ℂ) (g : X → ℝ) :
    overlap (fun p : X × Bool => g p.1) (lift f) = expUnif (fun x => g x * (f x).re) := by
  have h := lift_overlap (fun x => (g x : ℂ)) f
  rw [cmean_re] at h
  have he : lift (fun x => (g x : ℂ)) = fun p => g p.1 := by funext p; simp [lift]
  rw [he] at h
  simpa using h

theorem expUnif_abs_le [Nonempty X] (f : X → ℝ) (h : ∀ x, |f x| ≤ 1) : |expUnif f| ≤ 1 := by
  have hh : |(Fintype.card X : ℝ)| = Fintype.card X := abs_of_nonneg (Nat.cast_nonneg _)
  rw [expUnif, abs_div, hh]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
    (expUnif_le_const h)

/-- A general elementary estimate for a phase taking two classes of
values. Only the cross-class inner product matters. -/
theorem separating_phase [Nonempty X] (f : X → ℂ) (r : X → Bool) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x y, (f x * conj (f y)).re ≤
      1 + κ * (boolSign (r x) * boolSign (r y) + (-1))) :
    ‖cmean f‖ ≤ exp (κ / 4 * log (clipped r)) := by
  have hb : |bias r| ≤ 1 := expUnif_abs_le _ (fun _ => (abs_boolSign _).le)
  have hu : clipped r ≤ 1 := max_le (by norm_num) hb
  have hl : 1 / 2 ≤ clipped r := le_max_left _ _
  have hp : 0 < clipped r := by linarith
  have hh : bias r ^ 2 ≤ clipped r := by
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (le_max_right _ _)
  have hg : 2 * (1 - clipped r) + log (clipped r) ≥ 0 := by
    have hz := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hz
    have he : (clipped r)⁻¹ ≤ 3 - 2 * clipped r := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      nlinarith
    linarith
  have hu' : ‖cmean f‖ ^ 2 ≤ 1 + κ * (bias r ^ 2 - 1) := by
    rw [cmean_sq]
    refine (expUnif_mono fun y => expUnif_mono (fun x => h x y)).trans ?_
    have he (x y : X) : boolSign (r x) * boolSign (r y) = boolSign (r y) * boolSign (r x) :=
      mul_comm _ _
    have hi (y : X) : expUnif (fun x => boolSign (r x) * boolSign (r y)) =
        bias r * boolSign (r y) := by
      simp_rw [he _ y, expUnif_mul]; exact mul_comm _ _
    have inner (y : X) : expUnif (fun x => 1 + κ * (boolSign (r x) * boolSign (r y) + (-1))) =
        1 + κ * (bias r * boolSign (r y) + (-1)) := by
      rw [expUnif_add, expUnif_const, expUnif_mul, expUnif_add, hi, expUnif_const]
    simp_rw [inner]
    rw [expUnif_add, expUnif_const, expUnif_mul, expUnif_add, expUnif_mul, expUnif_const]
    unfold bias; exact le_of_eq (by ring)
  have hz := mul_le_mul_of_nonneg_left (show bias r ^ 2 - 1 ≤ log (clipped r) / 2 by linarith) hκ
  have hs : ‖cmean f‖ ^ 2 ≤ exp (κ / 4 * log (clipped r)) ^ 2 := by
    rw [← exp_nat_mul]; push_cast
    refine le_trans ?_ (add_one_le_exp _)
    linarith
  nlinarith [exp_pos (κ / 4 * log (clipped r))]

end FormulaComposition.Periodic
