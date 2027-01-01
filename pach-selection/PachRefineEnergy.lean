module

public import PachRefineCovariance

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset Metric WithLp
variable {ι : Type*} [Fintype ι] {a c : ℝ}
local notation "E" => EuclideanSpace ℝ ι

theorem row_quadratic (M : ι → ι → ℝ) (sym : ∀ i j, M i j = M j i) {b : ℝ}
    (row : ∀ i, ∑ j, |M i j| ≤ b) (u : ι → ℝ) :
    (∑ i, ∑ j, u i*u j*M i j) ≤ (∑ i, (u i)^2)*b := by
  have point (x y z : ℝ) : 2*(x*y*z) ≤ x^2*|z|+y^2*|z| := by
    rcases le_total 0 z with pos|neg
    · rw [abs_of_nonneg pos]
      linarith only [mul_nonneg (sq_nonneg (x-y)) pos]
    rw [abs_of_nonpos neg]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+y)) neg]
  have half : (∑ i, ∑ j, (u i)^2*|M i j|) ≤ (∑ i, (u i)^2)*b := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have flip : (∑ i, ∑ j, (u j)^2*|M i j|) = (∑ i, ∑ j, (u i)^2*|M i j|) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  have twice : 2*(∑ i, ∑ j, u i*u j*M i j) ≤ ∑ i, ∑ j, ((u i)^2*|M i j|+(u j)^2*|M i j|) := by
    simp only [mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => point _ _ _
  simp only [sum_add_distrib,flip] at twice
  linarith only [twice,half]

lemma projected_second (ha : 0 ≤ a) (hac : a ≤ c) (u : ι → ℝ) :
    (∫ z in slice ι a c, (∑ i, u i*z i)^2) ≤
      (∑ i, (u i)^2)*(2*c^2*volume.real (slice ι a c)) := by
  let f := fun i j (z : E) => u i*u j*(z i*z j)
  have int (i j : ι) : IntegrableOn (f i j) (slice ι a c) volume :=
    (cov_integrable i j).const_mul _
  have expn (z : E) : (∑ i, u i*z i)^2 = ∑ i, ∑ j, f i j z := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have sym (i j : ι) : covariance a c i j = covariance a c j i := by
    unfold covariance
    simp only [mul_comm]
  simp only [expn]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => int i j)]
  refine le_trans (le_of_eq ?_) (row_quadratic (covariance a c) sym (row_bound ha hac) u)
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => int i j)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

end PachSelection.Refine
