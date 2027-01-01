module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

def shoot (u : ℝ) (z : ℂ) := z - (u:ℂ)^2/z

lemma shoots_up (u : ℝ) {z : ℂ} (hz : z ≠ 0) : 0 < (shoot u z).im ↔ 0 < z.im := by
  have pos : 0 < 1 + u^2 / ‖z‖^2 := by positivity
  have eq : (shoot u z).im = z.im * (1 + u^2 / ‖z‖^2) := by
    rw [shoot,Complex.sub_im,← Complex.ofReal_pow,Complex.div_im,Complex.ofReal_im,zero_mul,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    ring
  rw [eq,mul_pos_iff_of_pos_right pos]

structure PairRoots (u : ℝ) (t : ℂ) (x : Bool → ℂ) : Prop where
  lift : ∀ b, shoot u (x b) = t
  sum : x true + x false = t
  prod : x true * x false = -(u:ℂ)^2
  distinct : x true ≠ x false
  band : ∀ b, u/2 ≤ ‖x b‖ ∧ ‖x b‖ ≤ 2*u

lemma first_bounds {u : ℝ} {t z : ℂ} (up : 0 < u) (small : ‖t‖ ≤ u/2)
    (eq : z^2 = z*t + (u:ℂ)^2) : u/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2*u := by
  have norm : ‖(u:ℂ)^2‖ = u^2 := by rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos up]
  have a := norm_add_le (z*t) ((u:ℂ)^2)
  have b := norm_sub_le (z^2) (z*t)
  have diff : z^2-z*t = (u:ℂ)^2 := by rw [eq,add_sub_cancel_left]
  rw [← eq,norm_pow,norm_mul,norm] at a
  rw [diff,norm,norm_pow,norm_mul] at b
  have h := mul_le_mul_of_nonneg_left small (norm_nonneg z)
  constructor
  · by_contra! low
    nlinarith only [b,h,low,up,norm_nonneg z,mul_lt_mul_of_pos_right low up,
      mul_le_mul_of_nonneg_left low.le (norm_nonneg z)]
  by_contra! high
  nlinarith only [a,h,mul_lt_mul_of_pos_left high up,mul_lt_mul_of_pos_right high (norm_pos_iff.mpr
    (show z ≠ 0 from norm_pos_iff.mp (by linarith)))]

lemma two_roots {u : ℝ} {t : ℂ} (up : 0 < u) (small : ‖t‖ ≤ u/2) : ∃ x, PairRoots u t x := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (t^2+4*(u:ℂ)^2) (by decide : 0 < 2)
  let x := fun b : Bool => if b then (t+d)/2 else (t-d)/2
  have sum : x true + x false = t := by simp [x]; ring
  have prod : x true * x false = -(u:ℂ)^2 := by simp [x]; linear_combination -hd / 4
  have eq (b : Bool) : x b ^ 2 = x b * t + (u:ℂ)^2 := by
    rw [← sum,show (u:ℂ)^2 = -(x true*x false) by rw [prod,neg_neg]]
    cases b <;> ring
  have band := fun b => first_bounds up small (eq b)
  refine ⟨x,?_,sum,prod,?_,band⟩
  · intro b
    have nz : x b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (band b).1)
    rw [shoot,sub_eq_iff_eq_add]
    field_simp
    linear_combination eq b
  intro same
  rw [same,← two_mul] at sum
  rw [← sum,norm_mul,Complex.norm_two] at small
  linarith only [small,(band false).1,up]

/-- Each target in the upper half-plane has two distinct upper preimages;
the sum of their imaginary coordinates is exactly the old coordinate. -/
lemma split_level {u : ℝ} {t : ℂ} (up : 0 < u) (small : ‖t‖ ≤ u/2) (high : 0 < t.im) :
    ∃ x, PairRoots u t x ∧ (∀ b, 0 < (x b).im) ∧ (∑ b, (x b).im) = t.im := by
  obtain ⟨x,h⟩ := two_roots up small
  refine ⟨x,h,?_,?_⟩
  · intro b
    have nz : x b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h.band b).1)
    exact (shoots_up u nz).mp (by rwa [h.lift])
  rw [Fintype.sum_bool,← Complex.add_im,h.sum]

end PartialComposition.Suffix
