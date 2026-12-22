import Mathlib

/-!
# Above one half: the summation behind the restricted sharpness bound

* `collision_sum`: `(1 - r)^3 ∑_{j ≤ t} j (j - 1) r^j + r^(t+1) R_t(r) = 2 r^2` with an explicit
  `R_t(r) ≥ 0` on `[0, 1]`; hence `∑_{j ≤ t} j (j - 1) r^j ≤ 2 r^2 / (1 - r)^3`.
* `series_lower` (abstract form): if `|f_j| ≤ 1` for all `j` and `f_j ≥ 1 - j(j-1)/m` for
  `j ≤ t`, then `∑' j, r^j f_j ≥ (1 - 2 r^(t+1))/(1 - r) - 2 r^2 / (m (1 - r)^3)`.
* `above_algebra`: with `r = (1 - a)/a` and `a > 1/2`, dividing that bound by `a` gives
  `(1 - 2 r^(t+1))/(2a - 1) - 2 (1 - a)^2 / (m (2a - 1)^3)`.
-/

namespace WalshInverseNorm

open Finset

/-- **The collision sum in closed form.** -/
theorem collision_sum (r : ℝ) (t : ℕ) :
    (1 - r) ^ 3 * ∑ j ∈ range (t + 1), (j:ℝ) * ((j:ℝ) - 1) * r ^ j +
      r ^ (t + 1) * (2 * r ^ 2 + 2 * ((t:ℝ) + 1) * r * (1 - r) +
        (t:ℝ) * ((t:ℝ) + 1) * (1 - r) ^ 2) = 2 * r ^ 2 := by
  induction t with
  | zero => simp; ring
  | succ t ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem collision_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ j ∈ range (t + 1), (j:ℝ) * ((j:ℝ) - 1) * r ^ j ≤ 2 * r ^ 2 / (1 - r) ^ 3 := by
  have h := collision_sum r t
  have h1r : 0 < 1 - r := by linarith
  have hR : 0 ≤ r ^ (t + 1) * (2 * r ^ 2 + 2 * ((t:ℝ) + 1) * r * (1 - r) +
      (t:ℝ) * ((t:ℝ) + 1) * (1 - r) ^ 2) := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The series bound** (abstract form). -/
theorem series_lower (f : ℕ → ℝ) (r m : ℝ) (t : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 0 < m)
    (hf : ∀ j, |f j| ≤ 1) (hft : ∀ j, j ≤ t → 1 - (j:ℝ) * ((j:ℝ) - 1) / m ≤ f j) :
    (1 - 2 * r ^ (t + 1)) / (1 - r) - 2 * r ^ 2 / (m * (1 - r) ^ 3) ≤ ∑' j, r ^ j * f j := by
  have h1r : 0 < 1 - r := by linarith
  have hgeo : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr0 hr1
  have hsum : Summable (fun j => r ^ j * f j) := by
    refine Summable.of_norm_bounded hgeo (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 j)]
    exact mul_le_of_le_one_right (pow_nonneg hr0 j) (hf j)
  rw [← hsum.sum_add_tsum_nat_add (t + 1)]
  -- the head
  have hhead : (1 - r ^ (t + 1)) / (1 - r) - 2 * r ^ 2 / (m * (1 - r) ^ 3) ≤
      ∑ j ∈ range (t + 1), r ^ j * f j := by
    have h1 : ∑ j ∈ range (t + 1), r ^ j * (1 - (j:ℝ) * ((j:ℝ) - 1) / m) ≤
        ∑ j ∈ range (t + 1), r ^ j * f j :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
        (hft j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_nonneg hr0 j))
    have h2 : ∑ j ∈ range (t + 1), r ^ j * (1 - (j:ℝ) * ((j:ℝ) - 1) / m) =
        ∑ j ∈ range (t + 1), r ^ j - (∑ j ∈ range (t + 1), (j:ℝ) * ((j:ℝ) - 1) * r ^ j) / m := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h3 : ∑ j ∈ range (t + 1), r ^ j = (1 - r ^ (t + 1)) / (1 - r) := by
      rw [geom_sum_eq hr1.ne, div_eq_div_iff (sub_ne_zero.mpr hr1.ne) h1r.ne']; ring
    have h4 : (∑ j ∈ range (t + 1), (j:ℝ) * ((j:ℝ) - 1) * r ^ j) / m ≤
        2 * r ^ 2 / (m * (1 - r) ^ 3) := by
      rw [div_le_iff₀ hm]
      have := collision_le r hr0 hr1 t
      calc _ ≤ 2 * r ^ 2 / (1 - r) ^ 3 := this
        _ = 2 * r ^ 2 / (m * (1 - r) ^ 3) * m := by field_simp
    linarith
  -- the tail
  have htail : -(r ^ (t + 1) / (1 - r)) ≤ ∑' i, r ^ (i + (t + 1)) * f (i + (t + 1)) := by
    have hg2 : Summable (fun i : ℕ => r ^ (i + (t + 1))) := by
      simp_rw [pow_add]; exact hgeo.mul_right _
    have e : ∑' i : ℕ, r ^ (i + (t + 1)) = r ^ (t + 1) / (1 - r) := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring
    have hle : ∑' i : ℕ, -(r ^ (i + (t + 1))) ≤ ∑' i, r ^ (i + (t + 1)) * f (i + (t + 1)) := by
      refine Summable.tsum_le_tsum (fun i => ?_) hg2.neg
        ((summable_nat_add_iff (t + 1)).mpr hsum)
      have := hf (i + (t + 1))
      have hp := pow_nonneg hr0 (i + (t + 1))
      have : -1 ≤ f (i + (t + 1)) := (abs_le.mp this).1
      nlinarith
    rw [tsum_neg, e] at hle
    exact hle
  have e2 : (1 - 2 * r ^ (t + 1)) / (1 - r) =
      (1 - r ^ (t + 1)) / (1 - r) - r ^ (t + 1) / (1 - r) := by ring
  rw [e2]
  linarith

/-- **The algebra of the restricted sharpness bound.** -/
theorem above_algebra (a m : ℝ) (t : ℕ) (ha : 1 / 2 < a) (hm : 0 < m) :
    let r := (1 - a) / a
    1 / a * ((1 - 2 * r ^ (t + 1)) / (1 - r) - 2 * r ^ 2 / (m * (1 - r) ^ 3)) =
      (1 - 2 * r ^ (t + 1)) / (2 * a - 1) - 2 * (1 - a) ^ 2 / (m * (2 * a - 1) ^ 3) := by
  intro r
  have ha0 : 0 < a := by linarith
  have h2a : 0 < 2 * a - 1 := by linarith
  have h1r : 1 - r = (2 * a - 1) / a := by simp only [r]; field_simp; ring
  rw [h1r]
  have hr : r = (1 - a) / a := rfl
  rw [show r ^ 2 = (1 - a) ^ 2 / a ^ 2 by rw [hr, div_pow]]
  field_simp

end WalshInverseNorm
