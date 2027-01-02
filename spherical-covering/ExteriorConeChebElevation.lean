module

public import ExteriorConeTensor
public import ExteriorSupportTable
import all ExteriorSupport
import all ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Tensor
open BernsteinCone Finset Real Support
open Set (Icc)

/-- Clear the common denominator `choose d i` of all modes at control `i`. -/
def chebNumerator (d j i : ℕ) : ℤ :=
  zsum (fun k => (-1:ℤ)^(j-k) * (2*j).fast_choose (2*k) * (d-j).fast_choose (i-k))
    (min i j + 1)

def chebControl (d j i : ℕ) : ℚ := (chebNumerator d j i : ℚ) / d.fast_choose i

noncomputable section
variable {j d : ℕ} {x : ℝ}

private lemma even_sum (f : ℕ → ℂ) (ho : ∀ k, f (2*k+1) = 0) (m : ℕ) :
    ∑ k ∈ range (2*m+1), f k = ∑ k ∈ range (m+1), f (2*k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ (n := 2*m+1),ho,add_zero,ih,
      sum_range_succ (n := m+1),Nat.mul_succ]

/-- Averaging opposite square roots removes all odd powers. -/
private lemma even_binomial (a b : ℂ) (j : ℕ) :
    (a+b)^(2*j) + (-a+b)^(2*j) =
      2 * ∑ k ∈ range (j+1), (a^2)^k * (b^2)^(j-k) * (2*j).choose (2*k) := by
  rw [add_pow,add_pow,← sum_add_distrib,even_sum _ _ j,mul_sum]
  · refine sum_congr rfl fun k _ => ?_
    rw [← Nat.mul_sub_left_distrib,pow_mul,pow_mul,pow_mul,neg_sq]
    ring
  · intro k
    rw [pow_succ,pow_succ (-a),pow_mul,pow_mul (-a),neg_sq]
    ring

private lemma base (j : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    cheb (2*x-1) j = ∑ k ∈ range (j+1),
      x^k * (-(1-x))^(j-k) * (2*j).choose (2*k) := by
  let a : ℂ := √x
  let b : ℂ := Complex.I * √(1-x)
  have ha : a^2 = (x:ℂ) := by unfold a; rw [← Complex.ofReal_pow,sq_sqrt hx.1]
  have hb : b^2 = -(↑(1-x:ℝ):ℂ) := by
    unfold b
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,sq_sqrt (sub_nonneg.mpr hx.2),neg_one_mul]
  have hp : (a+b)^2 * (-a+b)^2 = 1 := by
    rw [← mul_pow,show (a+b)*(-a+b) = b^2-a^2 by ring,ha,hb]
    push_cast
    ring
  have hz : (a+b)^2 ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hi : ((a+b)^2)⁻¹ = (-a+b)^2 := by rw [inv_eq_one_div,div_eq_iff hz,mul_comm,hp]
  have he : (a+b)^2 + ((a+b)^2)⁻¹ = 2*(↑(2*x-1:ℝ):ℂ) := by
    rw [hi,show (a+b)^2+(-a+b)^2 = 2*(a^2+b^2) by ring,ha,hb]
    push_cast
    ring
  have h := Laurent.symmetric hz he j
  rw [hi,← pow_mul,← pow_mul,even_binomial,ha,hb] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_natCast] using mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h

/-- Reindex by the total exponent `i = k+l`. The binomial factor vanishes
when `i-k` exceeds the degree of the elevating polynomial. -/
private lemma diagonal_sum (hj : j ≤ d) (f : ℕ → ℕ → ℝ)
    (hz : ∀ i k, d-j < i-k → f i k = 0) :
    ∑ i ∈ range (d+1), ∑ k ∈ range (min i j+1), f i k =
      ∑ k ∈ range (j+1), ∑ l ∈ range (d-j+1), f (k+l) k := by
  have h (i : ℕ) : ∑ k ∈ range (min i j+1), f i k =
      ∑ k ∈ range (j+1), if k ≤ i then f i k else 0 := by
    rw [← sum_filter,show (range (j+1)).filter (fun k => k ≤ i) = range (min i j+1) by
      ext k; simp only [mem_filter,mem_range]; omega]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [show d+1 = k+(d+1-k) by omega,sum_range_add]
  have h₀ : (∑ i ∈ range k, if k ≤ i then f i k else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
  rw [h₀,zero_add]
  simp only [Nat.le_add_right,ite_true]
  exact (sum_subset (range_mono (show d-j+1 ≤ d+1-k by omega)) (fun l _ hl =>
    hz (k+l) k (by simp only [mem_range] at hl; omega))).symm

private lemma elevate (hj : j ≤ d) (hx : x ∈ Icc (0:ℝ) 1) :
    ∑ i ∈ range (d+1), x^i * (1-x)^(d-i) * (chebNumerator d j i : ℝ) = cheb (2*x-1) j := by
  simp only [chebNumerator,cast_zsum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,← Nat.choose_eq_fast_choose,mul_sum]
  rw [diagonal_sum hj,base j hx]
  · have one : (x+(1-x))^(d-j) = 1 := by rw [add_sub_cancel,one_pow]
    conv_rhs =>
      rw [← mul_one (∑ _k ∈ _, _)]
      rhs; rw [← one,add_pow]
    rw [sum_mul_sum]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    have := mem_range.mp hk
    have := mem_range.mp hl
    rw [Nat.add_sub_cancel_left,show d-(k+l) = (j-k)+(d-j-l) by omega,pow_add,pow_add,
      show -(1-x) = (-1)*(1-x) by ring,mul_pow]
    ring
  · intro i k hk
    rw [Nat.choose_eq_zero_of_lt hk,Nat.cast_zero,mul_zero,mul_zero]

/-- Exact degree elevation of a shifted Chebyshev mode on the closed interval. -/
theorem mean_chebControl (hj : j ≤ d) (hx : x ∈ Icc (0:ℝ) 1) :
    (bernstein d x hx.1 hx.2).mean (fun i => (chebControl d j i : ℝ)) = cheb (2*x-1) j := by
  rw [Weights.mean,← elevate hj hx]
  simp only [bernstein]
  rw [Fin.sum_univ_eq_sum_range (fun i => x^i * (1-x)^(d-i) * d.choose i * (chebControl d j i:ℝ))]
  refine sum_congr rfl fun i hi => ?_
  have hp : 0 < (d.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [chebControl,← Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    mul_assoc,mul_div_cancel₀ _ hp.ne']

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Tensor
