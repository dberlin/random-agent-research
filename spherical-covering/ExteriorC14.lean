module

public import ExteriorDiagonal

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C14
open Diagonal SignedTangent Real Set Finset Filter Topology MeasureTheory

/-! All truncation errors use the first omitted Taylor term, not asymptotic
notation. For nonnegative abscissae each differentiated integrand is largest
in absolute value at zero. -/

variable {n m j : ℕ} {x : ℝ}

def factor (n m : ℕ) : ℝ := 1+(m:ℝ)/n

def coef (n : ℕ) : ℕ → ℕ → ℕ → ℝ
  | m,j,0 => moment n 0 m j
  | m,j,l+1 => -factor n m * coef n (m+2) (j+1) l / (l+1:ℝ)

def series (n m j k : ℕ) (x : ℝ) := ∑ l ∈ range k, coef n m j l*x^l

def radius (n m j k : ℕ) (x : ℝ) := |coef n m j k| * x^k

lemma factor_pos (n m : ℕ) : 0 < factor n m := by unfold factor;positivity

lemma series_deriv (n m j k : ℕ) (x : ℝ) :
    HasDerivAt (series n m j (k+1)) (-factor n m*series n (m+2) (j+1) k x) x := by
  have he : series n m j (k+1) = fun u =>
      (∑ l ∈ range k, coef n m j (l+1)*u^(l+1)) + coef n m j 0 := by
    ext u
    rw [series,sum_range_succ']
    simp
  rw [he,series,Finset.mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  refine (((hasDerivAt_id' x).pow (i+1)).const_mul _).congr_deriv ?_
  rw [coef,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

lemma radius_deriv (n m j k : ℕ) (x : ℝ) :
    HasDerivAt (radius n m j (k+1)) (factor n m*radius n (m+2) (j+1) k x) x := by
  refine (((hasDerivAt_id' x).pow (k+1)).const_mul |coef n m j (k+1)|).congr_deriv ?_
  rw [coef,abs_div,abs_mul,abs_neg,abs_of_pos (factor_pos n m),
    abs_of_pos (by positivity : 0 < (k:ℝ)+1),Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,radius]
  field_simp

private lemma sub_bound {f g a b : ℝ → ℝ} (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, HasDerivAt f (a y) y)
    (hg : ∀ y ∈ Icc 0 x, HasDerivAt g (b y) y) (h : ∀ y ∈ Icc 0 x, |a y| ≤ b y)
    (hz : |f 0| ≤ g 0) : |f x| ≤ g x := by
  have hmono {u v : ℝ → ℝ} (hu : ∀ y ∈ Icc 0 x, HasDerivAt u (v y) y)
      (hv : ∀ y ∈ Icc 0 x, 0 ≤ v y) : u 0 ≤ u x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => (hu y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hu y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hu y (interior_subset hy)).deriv];exact hv y (interior_subset hy))
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have h₁ := hmono (u := fun y => g y + f y) (v := fun y => b y + a y)
    (fun y hy => (hg y hy).add (hf y hy)) (fun y hy => by linarith [(abs_le.mp (h y hy)).1])
  have h₂ := hmono (u := fun y => g y - f y) (v := fun y => b y - a y)
    (fun y hy => (hg y hy).sub (hf y hy)) (fun y hy => sub_nonneg.mpr (abs_le.mp (h y hy)).2)
  rw [abs_le] at hz ⊢
  constructor <;> linarith

lemma moment_nonneg (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m j : ℕ) :
    0 ≤ moment n x m j := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < (n:ℝ) := by linarith
  have hv : 0 < 1+(2*x*y+y^2)/(n:ℝ) := by
    have h := rad_pos hp hx
    unfold rad at h
    field_simp
    linarith only [h,sq_nonneg (x+y)]
  have hy' : 0 < y := hy
  unfold angularZ angularKernel
  positivity

private lemma subband (hn : 3 < (n:ℝ)) (hx : x ∈ band n) {u : ℝ} (hu : u ∈ Icc 0 x) :
    u ∈ band n := ⟨(neg_neg_of_pos (sqrt_pos.mpr (by linarith : 0 < (n:ℝ)))).trans_le hu.1,
      hu.2.trans_lt hx.2⟩

lemma moment_le (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x) (hj : j ≤ m) :
    moment n x m j ≤ moment n 0 m j := by
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) := moment_deriv hn (subband hn hx hy) hj
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => ?_) (left_mem_Icc.mpr hx₀) (right_mem_Icc.mpr hx₀) hx₀
  rw [(hd y (interior_subset hy)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (factor_pos n m).le)
    (moment_nonneg hn (subband hn hx (interior_subset hy)) _ _)

/-- Certified truncation at order k (exclusive) on the positive half-band. -/
theorem truncation (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x)
    (hj : j ≤ m) (k : ℕ) : |moment n x m j-series n m j k x| ≤ radius n m j k x := by
  induction k generalizing x m j with
  | zero =>
    simp only [series,range_zero,sum_empty,sub_zero,radius,coef,pow_zero,mul_one]
    rw [abs_of_nonneg (moment_nonneg hn hx _ _)]
    exact (moment_le hn hx hx₀ hj).trans (le_abs_self _)
  | succ k ih =>
    apply sub_bound (f := fun u => moment n u m j-series n m j (k+1) u)
      (g := radius n m j (k+1))
      (a := fun u => -factor n m*moment n u (m+2) (j+1)-(-factor n m*series n (m+2) (j+1) k u))
      (b := fun u => factor n m*radius n (m+2) (j+1) k u) hx₀
      (fun y hy => (moment_deriv hn (subband hn hx hy) hj).sub (series_deriv n m j k y))
      (fun y _ => radius_deriv n m j k y)
    · intro y hy
      rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (factor_pos n m)]
      exact mul_le_mul_of_nonneg_left (ih (subband hn hx hy) hy.1 (by omega)) (factor_pos n m).le
    simp [series,radius,sum_range_succ',coef]

/-- First and second derivatives use the same scalar evaluator with shifts
of two and four in m. -/
lemma deriv_truncation (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x)
    (hj : j ≤ m) (k : ℕ) :
    |deriv (fun u => moment n u m j) x-deriv (series n m j (k+1)) x| ≤
      factor n m * radius n (m+2) (j+1) k x := by
  rw [(moment_deriv hn hx hj).deriv,(series_deriv n m j k x).deriv]
  change |-factor n m*_-(-factor n m*_)| ≤ _
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (factor_pos n m)]
  exact mul_le_mul_of_nonneg_left (truncation hn hx hx₀ (by omega) k) (factor_pos n m).le

lemma deriv₂_truncation (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x)
    (hj : j ≤ m) (k : ℕ) :
    |deriv (deriv (fun u => moment n u m j)) x-deriv (deriv (series n m j (k+2))) x| ≤
      factor n m * factor n (m+2) * radius n (m+4) (j+2) k x := by
  have he : deriv (fun u => moment n u m j) =ᶠ[𝓝 x] fun u => -factor n m*moment n u (m+2) (j+1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (moment_deriv hn hu hj).deriv
  have hg : deriv (series n m j (k+2)) = fun u => -factor n m*series n (m+2) (j+1) (k+1) u :=
    funext fun u => (series_deriv n m j (k+1) u).deriv
  have hm := moment_deriv hn hx (show j+1 ≤ m+2 by omega)
  have hs := series_deriv n (m+2) (j+1) k x
  rw [he.deriv_eq,hg,(hm.differentiableAt.hasDerivAt.const_mul _).deriv,
    (hs.differentiableAt.hasDerivAt.const_mul _).deriv,← mul_sub,abs_mul,abs_neg,
    abs_of_pos (factor_pos n m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (deriv_truncation hn hx hx₀ (by omega) k) (factor_pos n m).le

end SphericalCovering.AngularLoss.Exterior.C14
