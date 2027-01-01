module

public import PromiseCodeLayer
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical
namespace Majority

private lemma harmonic (h : ℕ) :
    ∑ i ∈ Finset.range h, 1/((i:ℝ)+1)^2 ≤ 2 := by
  have a (i : ℕ) : 1/((i:ℝ)+1)^2 ≤ 2/(i+1)-2/((↑(i+1:ℕ):ℝ)+1) := by
    push_cast
    field_simp
    linarith
  apply (sum_le_sum (s:=Finset.range h) (fun i _ => a i)).trans
  rw [sum_range_sub' (fun i : ℕ => 2 / ((i:ℝ)+1))]
  norm_num
  positivity

private lemma centered_sum (h : ℕ) (v : ℕ → ℝ) (zero : ∑ i ∈ Finset.range (2*h+1), v i = 0) :
    |v h| ≤ (∑ i ∈ Finset.range h, |v (h-1-i)|) + ∑ i ∈ Finset.range h, |v (h+(i+1))| := by
  rw [show 2*h+1 = h+(h+1) by omega,sum_range_add,sum_range_succ' (fun i => v (h+i)),
    Nat.add_zero] at zero
  rw [sum_range_reflect (fun i => |v i|) h]
  have e : v h = -((∑ i ∈ Finset.range h,v i) + ∑ i ∈ Finset.range h,v (h+(i+1))) := by
    linarith only [zero]
  rw [e,abs_neg]
  exact (abs_add_le ..).trans (add_le_add (abs_sum_le_sum_abs ..) (abs_sum_le_sum_abs ..))

/-- The centered difference kills R. Every other binomial coefficient costs
at most the central one, so summable off-center samples cannot mask R(0). -/
theorem center {h : ℕ} (R : ℝ[X]) (degree : R.natDegree < 2*h)
    (decay : ∀ j : ℕ, 1 ≤ j → j ≤ h →
      |R.eval (100*(j:ℝ))| ≤ 1/((j:ℝ)^2*2500) ∧ |R.eval (-(100*(j:ℝ)))| ≤ 1/((j:ℝ)^2*2500)) :
    |R.eval 0| ≤ 4/2500 := by
  let Q := R.comp (C 100 * X)
  have small : Q.natDegree < 2*h := by
    apply lt_of_le_of_lt natDegree_comp_le
    exact lt_of_le_of_lt (mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans
      (by simp))) degree
  let v := fun i : ℕ => ((-1:ℤ)^(2*h-i)*(2*h).choose i) • Q.eval (-(h:ℝ) + i • (1:ℝ))
  have zero : ∑ i ∈ Finset.range (2*h+1), v i = 0 := by
    have a := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt small) (-(h:ℝ))
    rw [fwdDiff_iter_eq_sum_shift] at a
    exact a
  let c := ((2*h).choose h:ℝ)
  have cp : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have form (i : ℕ) : |v i| = ((2*h).choose i:ℝ) * |R.eval (100*((i:ℝ)-h))| := by
    unfold v Q
    rw [zsmul_eq_mul,eval_comp,eval_mul,eval_C,eval_X,nsmul_eq_mul,mul_one,
      neg_add_eq_sub,abs_mul,Int.cast_mul,abs_mul,Int.cast_pow,abs_pow]
    simp
  have peak : |v h| = c*|R.eval 0| := by rw [form,sub_self,mul_zero]
  have le (i : ℕ) : ((2*h).choose i:ℝ) ≤ c := by
    apply Nat.cast_le.mpr
    show (2*h).choose i ≤ (2*h).choose h
    simpa [show 2*h/2 = h by omega] using Nat.choose_le_middle i (2*h)
  have off (i : ℕ) (hi : i ∈ Finset.range h) :
      |v (h-1-i)| + |v (h+(i+1))| ≤ (2*c/2500) * (1/((i:ℝ)+1)^2) := by
    have lt := mem_range.mp hi
    obtain ⟨a,b⟩ := decay (i+1) (by omega) (by omega)
    have e : 100*((↑(h-1-i:ℕ):ℝ)-h) = -(100*↑(i+1:ℕ)) := by
      rw [Nat.cast_sub (by omega : i ≤ h-1),Nat.cast_sub (by omega : 1 ≤ h)]
      push_cast
      ring
    have f : 100*((↑(h+(i+1):ℕ):ℝ)-h) = 100*↑(i+1:ℕ) := by push_cast; ring
    rw [form,form,e,f]
    apply (add_le_add (mul_le_mul (le _) b (abs_nonneg _) cp.le)
      (mul_le_mul (le _) a (abs_nonneg _) cp.le)).trans
    push_cast
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have cap := centered_sum h v zero
  rw [peak,← sum_add_distrib] at cap
  apply (mul_le_mul_iff_right₀ cp).mp
  apply (cap.trans (sum_le_sum off)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic h) (by positivity : 0 ≤ 2*c/2500)).trans_eq (by ring)

end Majority

end PartialComposition.Unbounded.PromiseCode
