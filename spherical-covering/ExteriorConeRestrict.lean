module

public import ExteriorConeBandSeries

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Finset Laurent

/-- Executable column sum. The common denominator is retained by Laurent
addition, so the signed cancellations happen before the charge is taken. -/
def transformSum (m : ℕ → ℕ → ℤ) (b : Table) (j : ℕ) : ℕ → Band
  | 0 => 0
  | k+1 => transformSum m b j k + times (rat (m k j) (2^38)) (b.band k)

def transform (m : ℕ → ℕ → ℤ) (b : Table) (j : ℕ) : Band := transformSum m b j 32

def cost (m : ℕ → ℕ → ℤ) (b : Table) (H : ℕ → Band) : ℚ :=
  32/2^39 * Z.Bank.total (fun k => charge 9 (b.band k)) 32 +
    Z.Bank.total (fun j => charge 9 (transform m b j - H j)) 32

noncomputable section
variable {u v : ℂ} {X Y x : ℝ} {b : Table} {z z' : ℕ → ℂ} {H : ℕ → Band} {m : ℕ → ℕ → ℤ}

lemma Decodes.transform (hz : Decodes u v Y b z) (m : ℕ → ℕ → ℤ) (j : ℕ) :
    Realizes u v Y 9 (Slab.transform m b j)
      (∑ k ∈ range 32, (((m k j:ℝ)/2^38:ℝ):ℂ) * z k) := by
  unfold Slab.transform
  generalize 32 = n
  induction n with
  | zero => rw [sum_range_zero]; exact Realizes.zero _ _ _ _
  | succ n ih =>
    rw [transformSum, sum_range_succ]
    apply ih.add
    apply (hz.eval n).times
    convert eval_rat (s := 25) (w := 127) u v (m n j) (b := 2^38) (by positivity) using 1
    norm_num

private lemma poly_eq (z : ℕ → ℂ) (x : ℝ) :
    poly z x = ∑ k ∈ range 32, (z k).re * cheb ((x-0.5)/2.75) k := by
  rw [show 32 = 31+1 by rfl, sum_range_succ', poly, Backward.series, add_comm]
  simp only [Hermite.mode_eq, cheb, mul_one]

private lemma expand (m : ℕ → ℕ → ℤ) (z : ℕ → ℂ) (X : ℝ) :
    (∑ j ∈ range 32, (∑ k ∈ range 32, (((m k j:ℝ)/2^38:ℝ):ℂ) * z k).re * cheb X j) =
      ∑ k ∈ range 32, (z k).re * ∑ j ∈ range 32, (m k j:ℝ)/2^38 * cheb X j := by
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem Decodes.restrict_error (hz : Decodes u v Y b z)
    (hz' : ∀ j, Realizes u v Y 9 (H j) (z' j))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hY : |Y| ≤ 1) (hX : |X| ≤ 1)
    (hm : ∀ k < 32, |cheb ((x-0.5)/2.75) k -
      ∑ j ∈ range 32, (m k j:ℝ)/2^38 * cheb X j| ≤ 32/2^39) :
    |(∑ j ∈ range 32, (z' j).re * cheb X j) - poly z x| ≤ (cost m b H:ℝ) := by
  rw [abs_sub_comm, poly_eq, cost, Z.Bank.total_eq, Z.Bank.total_eq]
  push_cast
  refine (abs_sub_le _ (∑ j ∈ range 32,
    (∑ k ∈ range 32, (((m k j:ℝ)/2^38:ℝ):ℂ) * z k).re * cheb X j) _).trans (add_le_add ?_ ?_)
  · rw [expand, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul (hm k (mem_range.mp hk))
      ((Complex.abs_re_le_norm _).trans ((hz.eval k).bound hu hv hY)) (abs_nonneg _) (by positivity)
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← sub_mul, abs_mul, ← Complex.sub_re]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hX j)).trans
      ((Complex.abs_re_le_norm _).trans (((hz.transform m j).sub (hz' j)).bound hu hv hY))

/-- Restriction without a retained head gives a bound on the whole field. -/
theorem Decodes.restrict_zero (hz : Decodes u v Y b z)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hY : |Y| ≤ 1) (hX : |X| ≤ 1)
    (hm : ∀ k < 32, |cheb ((x-0.5)/2.75) k -
      ∑ j ∈ range 32, (m k j:ℝ)/2^38 * cheb X j| ≤ 32/2^39) :
    |poly z x| ≤ (cost m b 0:ℝ) := by
  simpa only [Complex.zero_re, zero_mul, sum_const_zero, zero_sub, abs_neg] using
    hz.restrict_error (H := 0) (z' := fun _ => 0) (fun _ => Realizes.zero u v Y 9) hu hv hY hX hm

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
