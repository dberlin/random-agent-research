module

public import PromiseAdaptiveDegree
public import PromiseAdaptiveTube

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial
variable {I K Ω : Type} {δ b : ℝ} {k d : ℕ}


/-- Transfer a bound on a complete class polynomial, never the norm of
its coefficient list. The parameters of previously processed classes can
be frozen inside a. -/
lemma relative (S : Finset K) (a : K → ℝ) (U : K → Finset I)
    (hd : ∀ j ∈ S, (U j).card ≤ d) (hb : 0 < b)
    (cap : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |∑ j ∈ S, (∏ i ∈ U j, y i)*a j| ≤ b)
    (u : I → ℝ) (v : I → Bool) (aδ : ∀ i, Accurate (v i) δ (u i)) (p : 0 ≤ δ)
    {t : ℂ} (ht : ‖t‖ ≤ 4) (k : ℕ) :
    ‖∑ j ∈ S, (∏ i ∈ U j, (wire (u i) (v i) k).eval t)*(a j:ℂ)‖ ≤ b*(1+10*√δ)^d := by
  let x : Unit → Unit → ℝ := fun _ _ => 0
  let L : Field Unit I := fun _ w => ∑ j ∈ S, (∏ i ∈ U j, w i)*(a j:ℂ)
  have form : Form x d 0 L := by
    apply Form.sum S (fun j _ w => (∏ i ∈ U j, w i)*(a j:ℂ))
    intro j hj
    have f := (WeightedRounding.monomial_form x (id : I → I) (U j)).mono (hd j hj) le_rfl
    simpa only [WeightedRounding.monomial,id_eq,Nat.add_zero] using f.mul (Form.scalar (Deg.const (a j)))
  have norm (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) : ‖L () (fun i => y i)‖ ≤ b := by
    simp only [L,← Complex.ofReal_prod,← Complex.ofReal_mul,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs]
    exact cap y hy
  let w := fun i => (wire (u i) (v i) k).eval t
  let target := fun i => sgn (v i)
  have unit (i) : |target i| ≤ 1 := (abs_sgn _).le
  change ‖L () w‖ ≤ _
  rcases p.eq_or_lt with zero|pos
  · have e : w = fun i => (target i:ℂ) := by
      funext i
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      exact (wire_bound (aδ i) ht k).trans (by rw [← zero,mul_zero])
    rw [e,← zero,Real.sqrt_zero,mul_zero,add_zero,one_pow,mul_one]
    exact norm _ unit
  exact WeightedRounding.tube_relative form () b hb norm _ (by have := Real.sqrt_pos.2 pos; linarith) w target unit
    (fun i => tube (aδ i) ht k)

lemma cut_sum (S : Finset K) (a : K → ℝ) (p : K → ℂ[X]) (k : ℕ) :
    (Disk.partialSum (k+1) (∑ j ∈ S, p j*C (a j:ℂ))).re =
    ∑ j ∈ S, (Disk.partialSum (k+1) (p j)).re*a j := by
  simp only [Disk.partialSum,finsetSum_coeff,coeff_mul_C]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem class_error (S : Finset K) (a : K → ℝ) (U : K → Finset I)
    (hd : ∀ j ∈ S, (U j).card ≤ d) (hb : 0 < b)
    (cap : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |∑ j ∈ S, (∏ i ∈ U j, y i)*a j| ≤ b)
    (u : I → Ω → ℝ) (v : I → Ω → Bool) (z : Ω) (aδ : ∀ i, Accurate (v i z) δ (u i z))
    (p : 0 ≤ δ) (k : ℕ) :
    |(∑ j ∈ S, (∏ i ∈ U j, sgn (v i z))*a j) - ∑ j ∈ S, term u v k (U j) z*a j| ≤
      b*(1+10*√δ)^d*(1/2)^(k+1) := by
  let T := fun j => localProduct u v k (U j) z
  let P := ∑ j ∈ S, T j*C (a j:ℂ)
  have h (t : ℂ) (ht : ‖t‖ ≤ 4) : ‖P.eval t‖ ≤ b*(1+10*√δ)^d := by
    simp only [P,T,localProduct,eval_finsetSum,eval_mul,eval_C,eval_prod]
    exact relative S a U hd hb cap (fun i => u i z) (fun i => v i z) aδ p ht k
  have e : P.eval 1 = (↑(∑ j ∈ S, (∏ i ∈ U j, sgn (v i z))*a j:ℝ):ℂ) := by
    simp only [P,T,localProduct,eval_finsetSum,eval_mul,eval_C,eval_prod,endpoint,
      Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  have r := (Complex.abs_re_le_norm _).trans (Disk.tail (k+1) (by norm_num : (1:ℝ) ≤ 4) h)
  rw [Complex.sub_re,e,Complex.ofReal_re,show (2:ℝ)/4 = 1/2 by norm_num] at r
  change |_ - ∑ j ∈ S, (Disk.partialSum (k+1) (T j)).re*a j| ≤ _
  rw [← cut_sum S a T]
  exact r

end PartialComposition.Adaptive
