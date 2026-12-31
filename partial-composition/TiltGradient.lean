module

public import TiltSmooth

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Real Finset

lemma tanh_shift {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (e : s^2 = 1-b^2) (v : ℝ) :
    slope s v = tanh (log ((1+s)/b)-v) := by
  let a := log ((1+s)/b)
  have no : ¬active s b a := by
    rw [active,exp_neg,show exp a = (1+s)/b from exp_log (by positivity),inv_div]
    exact lt_irrefl _
  have z : slope s a = 0 := by simpa only [a,clipping hs hb,min_self] using (inactive hs e no).2
  have rel : s*cosh a = sinh a := sub_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right (gain_ne hs e a))
  change slope s v = tanh (a-v)
  rw [slope,tanh_eq_sinh_div_cosh,div_eq_div_iff (gain_ne hs e v) (cosh_pos _).ne',
    sinh_sub,cosh_sub,← rel,gain]
  ring

variable {I : Type} [Fintype I] {b : I → ℝ}

/-- Logarithmic derivative at every real tilt, including the clipping
    thresholds and the endpoint t=0 with deterministic coordinates. -/
theorem gradient (w : I → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => log (scale w b u)) (-center w b t) t := by
  have h (i) : |b i| ≤ 1 := by rw [abs_of_nonneg (hb i).1]; exact (hb i).2
  have eq : (fun u => log (scale w b u)) = fun u =>
      ∑ i, log (gain (coordS b i) (shift w b u i)) := by
    funext u
    exact log_prod fun i _ => gain_ne (sqrt_nonneg _) (unit h i) _
  rw [eq,center,← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have c := (coordinate_derivative (sqrt_nonneg _) (hb i).1 (unit h i) (t*w i)).comp t
    ((hasDerivAt_id' t).mul_const (w i))
  exact c.congr_deriv (by unfold shift coordS; rw [one_mul,neg_mul,mul_comm])

end PartialComposition.ProductLaw.Tilt
