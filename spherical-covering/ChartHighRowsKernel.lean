module

public import ChartMiddleCost

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartGaussian.Dirichlet Real MeasureTheory

/-- Integrate `t^k(1+t*x)^(-n/2-k-1)` by parts, retaining one common
inverse power `p` at the right endpoint. -/
def recur {α : Type} [Field α] (n : ℕ) (x p : α) : ℕ → α
  | 0 => (1-p)/(n/2*x)
  | k+1 => (((k:α)+1)*recur n x p k-p/(1+x)^(k+1))/((n/2+k+1)*x)

noncomputable section
variable {n k : ℕ} {x g v : ℝ}

def fn (n k : ℕ) (x t : ℝ) := t^k * (1+t*x)^(-((n:ℝ)/2+k)-1)

def moment (n k : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, fn n k x t

private lemma integrable (n k : ℕ) (hx : 0 < x) :
    IntervalIntegrable (fn n k x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) ?_)
  exact fun t ht => Or.inl (by have := ht.1; positivity)

private lemma parts (n k : ℕ) (hx : 0 < x) :
    k * moment n (k-1) x - ((n:ℝ)/2+k)*x*moment n k x =
      (1+x)^(-((n:ℝ)/2))/(1+x)^k - (0:ℝ)^k := by
  let a := (n:ℝ)/2+k
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => s^k*(1+s*x)^(-a))
        ((k:ℝ)*fn n (k-1) x t-a*x*fn n k x t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht' := ht.1
    have h : HasDerivAt (fun s : ℝ => 1+s*x) x t := by
      simpa using ((hasDerivAt_id' t).mul_const x).const_add 1
    convert ((hasDerivAt_id' t).pow k).mul (h.rpow_const (p := -a) (.inl (by positivity))) using 1
    simp only [a,fn,Pi.pow_apply]
    cases k with
    | zero => simp [mul_comm]
    | succ k =>
      rw [Nat.succ_sub_one,Nat.cast_succ,show -((n:ℝ)/2+k)-1 = -(n/2+(k+1:ℝ)) by ring]
      ring
  have hi := (integrable n (k-1) hx).const_mul (k:ℝ)
  have hj := (integrable n k hx).const_mul (a*x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [one_pow,one_mul,zero_mul,add_zero,one_rpow,mul_one,a] at h
  rw [neg_add_rev,add_comm (-(k:ℝ)),Real.rpow_add (by positivity : 0 < 1+x),
    Real.rpow_neg (by positivity : 0 ≤ 1+x) (k:ℝ),Real.rpow_natCast,← div_eq_mul_inv] at h
  exact h

theorem moment_eq (hn : 0 < n) (hx : 0 < x) (k : ℕ) :
    moment n k x = recur n x ((1+x)^(-((n:ℝ)/2))) k := by
  induction k with
  | zero =>
    have h := parts n 0 hx
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,div_one] at h
    rw [recur,eq_div_iff (by positivity)]
    linarith only [h]
  | succ k ih =>
    have h := parts n (k+1) hx
    rw [Nat.succ_sub_one,ih,zero_pow (by omega : k+1 ≠ 0),sub_zero,Nat.cast_succ] at h
    rw [recur,eq_div_iff (by positivity)]
    linarith only [h]

theorem value_eq (hn : 0 < n) (hx : 0 < x) :
    kernel n x = recur n x ((1+x)^(-((n:ℝ)/2))) 3 / 6 := by
  rw [← moment_eq hn hx,kernel,moment,← intervalIntegral.integral_div]
  congr 1
  funext t
  rw [fn,show -((n:ℝ)/2+(3:ℕ))-1 = -(n/2+4:ℝ) by push_cast; ring]
  ring

theorem slope_eq (hn : 0 < n) (hg : 0 < g) (hv : 0 < v) :
    deriv (fun s => kernel n (g*s)) v =
      -(g*((n:ℝ)/2+4)/6*recur n (g*v) ((1+g*v)^(-((n:ℝ)/2))) 4) := by
  have e : (fun s => kernel n (g*s)) = kernelJet n g 0 := funext fun s => (kernelJet_zero n g s).symm
  rw [e,(kernelJet_deriv n 0 hg.le hv.le).deriv,← moment_eq hn (mul_pos hg hv),moment,
    ← neg_mul,← intervalIntegral.integral_const_mul,kernelJet]
  congr 1
  funext t
  simp only [fn,powerJet,rising,Nat.cast_zero,add_zero,Nat.cast_ofNat,
    one_mul,mul_assoc,show -((n:ℝ)/2+4)-1 = -(n/2+4+1:ℝ) by ring]
  ring

end
end SphericalCovering.ChartHighRows
