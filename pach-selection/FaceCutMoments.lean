module

public import FaceCutShell

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.ChiThree
open Real Set MeasureTheory Filter
open scoped Topology

def total := √(2*π)/2

lemma total_pos : 0 < total := by unfold total; positivity

lemma shell_int : Integrable shell volume := square_int zero_lt_one

lemma shell_total : (∫ t in Ioi (0:ℝ), shell t) = total := by
  have hd (t : ℝ) : HasDerivAt (fun x => x*bell 1 x) (bell 1 t-shell t) t := by
    have h := (hasDerivAt_id' t).mul (bell_slope 1 t)
    convert h using 1
    unfold shell; ring
  have hi := (bell_int zero_lt_one).sub shell_int
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun t _ => hd t)
    hi.integrableOn first_tail
  rw [integral_sub (bell_int zero_lt_one).integrableOn shell_int.integrableOn,zero_mul,sub_zero] at hh
  have hg : (∫ t in Ioi (0:ℝ), bell 1 t) = total := by
    unfold bell total
    rw [integral_gaussian_Ioi,show π/(1/2) = 2*π by ring]
  linarith only [hg,hh]

lemma cubic_total {c : ℝ} (hc : 0 < c) : (∫ t in Ioi (0:ℝ), cubic c t) = 2/c^2 := by
  let a := 2/c^2
  let F := fun t => -(t^2/c+a)*bell c t
  have hd (t : ℝ) : HasDerivAt F (cubic c t) t := by
    have h := (((((hasDerivAt_id' t).pow 2).div_const c).add_const a).neg).mul (bell_slope c t)
    convert h using 1
    unfold cubic a
    norm_num [Pi.neg_apply,Pi.pow_apply]
    field_simp; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h := (((square_tail hc).div_const c).add ((bell_tail hc).const_mul a)).neg
    rw [zero_div,mul_zero,add_zero,neg_zero] at h
    refine h.congr' (.of_forall fun t => ?_)
    unfold F; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (cubic_int hc).integrableOn ht]
  simp [F,a,bell]

lemma normal_total : (√(2*π))⁻¹ = total/π := by
  have h : 0 < √(2*π) := by positivity
  unfold total
  field_simp
  rw [Real.sq_sqrt (by positivity)]

end PachSelection.Orthant.ChiThree
