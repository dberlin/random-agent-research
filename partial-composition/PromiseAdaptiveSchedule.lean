module

public import PromiseAdaptiveClass
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial
variable {I K Ω : Type} {δ b : ℝ} {k d : ℕ}


/-- The logarithmic reserve is omitted on an exact band. N is floor log₂ D. -/
def keep (N j d : ℕ) (δ : ℝ) : ℕ :=
  if δ = 0 then 0 else ⌈16*d*√δ⌉₊ + (9+(N-j))

def allowance (N j : ℕ) : ℝ := 2^j / 2^(N+9)

lemma payment (d : ℕ) (δ : ℝ) : (1+10*√δ)^d ≤ (2:ℝ)^⌈16*d*√δ⌉₊ := by
  let n := ⌈16*d*√δ⌉₊
  have l : (16:ℝ)*d*√δ ≤ n := Nat.le_ceil _
  have v : (10:ℝ)/16 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  calc
    _ ≤ (Real.exp (10*√δ))^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (d*(10*√δ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (n*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have hv := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) n)
      linarith only [hv,l]
    _ = (2:ℝ)^n := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

lemma tail_fee {N j : ℕ} (fit : j ≤ N) (e : δ ≠ 0) (hb : 0 < b) :
    b*(1+10*√δ)^d*(1/2)^(keep N j d δ + 1) ≤ b*allowance N j := by
  have t := payment d δ
  calc
    _ ≤ b*2^⌈16*d*√δ⌉₊*(1/2)^(keep N j d δ+1) := by gcongr
    _ = b*allowance N j*(1/2) := by
      rw [keep,ite_eq_right e,allowance,show N+9=(N-j)+j+9 by omega]
      simp only [pow_add,one_div,inv_pow,pow_one]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by unfold allowance; positivity) (by norm_num)

lemma exact_term (u : I → Ω → ℝ) (v : I → Ω → Bool) (z : Ω)
    (a : ∀ i, Accurate (v i z) 0 (u i z)) (S : Finset I) :
    term u v 0 S z = ∏ i ∈ S, sgn (v i z) := by
  have e (i) : (wire (u i z) (v i z) 0).eval 0 = (sgn (v i z):ℂ) := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact (wire_bound (a i) (by norm_num) _).trans (by norm_num)
  simp only [term,Disk.partialSum,zero_add,sum_range_one,coeff_zero_eq_eval_zero,localProduct,
    eval_prod,e,← Complex.ofReal_prod,Complex.ofReal_re]

lemma band_error (S : Finset K) (a : K → ℝ) (U : K → Finset I)
    (hd : ∀ j ∈ S, (U j).card ≤ d) (hb : 0 < b)
    (cap : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |∑ j ∈ S, (∏ i ∈ U j, y i)*a j| ≤ b)
    (u : I → Ω → ℝ) (v : I → Ω → Bool) (z : Ω) (aδ : ∀ i, Accurate (v i z) δ (u i z))
    (p : 0 ≤ δ) {N j : ℕ} (fit : j ≤ N) :
    |(∑ l ∈ S, (∏ i ∈ U l, sgn (v i z))*a l) - ∑ l ∈ S, term u v (keep N j d δ) (U l) z*a l| ≤
      b*allowance N j := by
  by_cases e : δ = 0
  · subst δ
    simp only [keep,ite_true,exact_term u v z aδ,sub_self,abs_zero]
    unfold allowance; positivity
  exact (class_error S a U hd hb cap u v z aδ p _).trans (tail_fee fit e hb)

end PartialComposition.Adaptive
