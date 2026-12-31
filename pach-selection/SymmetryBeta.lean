module

public import PachSymmetryFactor

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory intervalIntegral

def beta (m n : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t^m * (1-t)^n

private lemma beta_step (m n : ℕ) :
    ((m:ℝ)+1) * beta m (n+1) = ((n:ℝ)+1) * beta (m+1) n := by
  let u := fun t : ℝ => ((m:ℝ)+1)*(t^m*(1-t)^(n+1))
  let v := fun t : ℝ => ((n:ℝ)+1)*(t^(m+1)*(1-t)^n)
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x^(m+1)*(1-x)^(n+1)) (u t - v t) t := by
    have ht := (hasDerivAt_pow (m+1) t).mul (((hasDerivAt_id' t).const_sub 1).pow (n+1))
    convert ht using 1
    simp only [u,v,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have h := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _ => hd t)
    ((hu.sub hv).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at h
  simp only [u,v,intervalIntegral.integral_const_mul,sub_self,zero_pow (Nat.succ_ne_zero _),
    mul_zero,zero_mul,sub_zero] at h
  exact sub_eq_zero.mp h

theorem beta_value (m n : ℕ) :
    beta m n = (m.factorial:ℝ)*n.factorial/(m+n+1).factorial := by
  induction n generalizing m with
  | zero =>
    simp only [beta,pow_zero,mul_one,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),
      sub_zero,Nat.factorial_zero,Nat.add_zero,Nat.cast_one,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add]
    field_simp
  | succ n ih =>
    apply (mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0))
    rw [beta_step,ih,show m+(n+1)+1 = m+1+n+1 by omega]
    rw [Nat.factorial_succ m,Nat.factorial_succ n]
    push_cast
    ring

def weight (m : ℕ) (t : ℝ) := (m:ℝ)*t^(m-1)

lemma weight_value {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∫ t in (0:ℝ)..1, weight m t * (1-t)^n) = (m.factorial:ℝ)*n.factorial/(m+n).factorial := by
  simp only [weight,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  change (m:ℝ)*beta (m-1) n = _
  rw [beta_value,show m-1+n+1 = m+n by omega]
  have he : (m:ℝ) * ↑(m-1).factorial = m.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
  rw [← he]
  ring

/-- Exact cancellation against the cone profile. -/
theorem balance {d : ℕ} (hd : 0 < d) :
    (∫ t in (0:ℝ)..1, weight (2*d) t * (1-t)^d) =
    symmetryFactor d * (∫ t in (0:ℝ)..1, weight d t * (1-t)^d) := by
  rw [weight_value (by omega : 0 < 2*d),weight_value hd,symmetryFactor_factorial,
    show 2*d+d = 3*d by omega,show d+d = 2*d by omega]
  field_simp

end PachSelection.OrthantWitness.Symmetry
