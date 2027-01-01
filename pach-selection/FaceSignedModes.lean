module

public import PlackettSimplex

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Finset Real Orthant

lemma negative_mode {u : ℝ} (h : 0 ≤ u) (hh : u ≤ 1) :
    -u^2/2 + u^3/6 ≤ log (1+u) - u := by
  let f (t : ℝ) := log (1+t) - t + t^2/2 - t^3/6
  have he : f 0 ≤ f u := by
    apply endpoint_comparison (f := f) h
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2.trans hh
    have hp : 0 < 1+t := by positivity
    have d := hasDerivAt_id' t
    have hd := (((((d.const_add 1).log hp.ne').sub d).add ((d.pow 2).div_const 2)).sub
      ((d.pow 3).div_const 6))
    refine ⟨_,?_,hd⟩
    norm_num
    field_simp
    linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
  simp [f] at he
  linarith only [he]

lemma small_mode {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 0.001) :
    -0.501*x^2+0.10*x^3 ≤ log (1-x) + x := by
  let f (t : ℝ) := log (1-t) + t + 0.501*t^2 - 0.10*t^3
  have he : f 0 ≤ f x := by
    apply endpoint_comparison (f := f) h
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2.trans hh
    have hp : 0 < 1-t := by linarith
    have d := hasDerivAt_id' t
    have hd := ((((d.const_sub 1).log hp.ne').add d).add
      ((d.pow 2).const_mul 0.501)).sub ((d.pow 3).const_mul 0.10)
    refine ⟨_,?_,hd⟩
    norm_num
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht₁ ht₀,ht₀,pow_nonneg ht₀ 3]
  simp [f] at he
  linarith only [he]

/-- The added eigenvalue for each near-singular direction. -/
def correctionMode (x : ℝ) := if 0.001 ≤ x then x/(1-x) else 0

lemma correctionMode_nonneg {x : ℝ} (hx : x < 1) : 0 ≤ correctionMode x := by
  unfold correctionMode
  split_ifs with h
  · exact div_nonneg (by linarith) (sub_nonneg.mpr hx.le)
  · exact le_rfl

/-- Uniform even as `x` approaches one. We charge `x` here; the sum of
these linear terms vanishes because the diagonal of X is zero. -/
lemma lifted_mode {x c : ℝ} (hl : -1 ≤ x) (hx : x < 1) (hc : c ≤ 1.000001) :
    -0.501*x^2 + 0.10*|x|^3 ≤
      log (1-x) + log (1+correctionMode x) + x - c*((1-x)*correctionMode x) := by
  unfold correctionMode
  split_ifs with h
  · have hp := sub_pos.mpr hx
    have hn : 0 ≤ x := by linarith
    rw [abs_of_nonneg hn,← Real.log_mul hp.ne' (by positivity),
      mul_add,mul_one,mul_div_cancel₀ _ hp.ne',sub_add_cancel,log_one]
    linarith only [mul_le_mul_of_nonneg_left hc hn,mul_le_mul_of_nonneg_left h hn,
      mul_le_mul_of_nonneg_left hx.le (sq_nonneg x),sq_nonneg x]
  · simp only [add_zero,log_one,mul_zero,sub_zero]
    rcases le_total 0 x with hn | hn
    · rw [abs_of_nonneg hn]
      exact small_mode hn (le_of_not_ge h)
    · rw [abs_of_nonpos hn]
      have he := negative_mode (neg_nonneg.mpr hn) (by linarith)
      rw [← sub_eq_add_neg] at he
      linarith only [he,sq_nonneg x,pow_nonneg (neg_nonneg.mpr hn) 3]

/-- Jensen in the spectral basis, via a tangent with a polynomial
remainder. `w i j` represents the squared eigenvector entry. -/
theorem sum_row_cube_le {ι : Type} [Fintype ι] (w : ι → ι → ℝ) (x v : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, ∑ j, w i j * (x j)^2 = (v i)^2) :
    (∑ i, (v i)^3) ≤ ∑ j, |x j|^3 := by
  have he (i j : ι) : 3*v i*(w i j * (x j)^2) - (v i)^3*w i j ≤
      2*(w i j * |x j|^3) := by
    have hn := mul_nonneg (hw i j) (mul_nonneg (sq_nonneg (|x j|-v i))
      (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (x j))) (hv i)))
    rw [← sq_abs (x j)]
    linarith only [hn]
  have hrow (i : ι) : v i ^ 3 ≤ ∑ j, w i j * |x j|^3 := by
    have he' := sum_le_sum (s := univ) (fun j _ => he i j)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,h,hr] at he'
    linarith only [he']
  refine (sum_le_sum fun i _ => hrow i).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,hc,one_mul]

/-- Lifted log-determinant lower bound in spectral coordinates. -/
theorem lifted_modes {ι : Type} [Fintype ι] (w : ι → ι → ℝ) (x v : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, ∑ j, w i j * (x j)^2 = (v i)^2)
    (hx : ∀ i, -1 ≤ x i) (hx' : ∀ i, x i < 1) (hz : ∑ i, x i = 0)
    {c : ℝ} (hcost : c ≤ 1.000001) :
    -0.501*(∑ i, (v i)^2) + 0.10*(∑ i, (v i)^3) ≤
      log (∏ i, (1-x i)) + log (∏ i, (1+correctionMode (x i))) -
        c*(∑ i, (1-x i)*correctionMode (x i)) := by
  have hs : (∑ i, (v i)^2) = ∑ j, (x j)^2 := by
    simp only [← h]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul,hc,one_mul]
  have he := sum_le_sum (s := univ) fun i _ => lifted_mode (hx i) (hx' i) hcost
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hz] at he
  rw [Real.log_prod (fun i _ => (sub_pos.mpr (hx' i)).ne'),
    Real.log_prod (fun i _ => (add_pos_of_pos_of_nonneg zero_lt_one
      (correctionMode_nonneg (hx' i))).ne'),hs]
  linarith only [he,sum_row_cube_le w x v hw hr hc hv h]

lemma heavy_row {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1.004*v^2-0.10*v^3 ≤ 0.904 := by
  have h := mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 0.904*(1+v)-0.10*v^2 by
    linarith only [mul_le_mul_of_nonneg_left hv' hv,hv])
  linarith only [h]

end PachSelection.GramLift
