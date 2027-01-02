module

public import ExteriorAxis

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Axis
open Real SignedTangent Set Filter MeasureTheory Topology

variable {n m x : ℝ}

/-- Negative logarithmic derivative of the retained tail kernel. -/
def logRate (n m x : ℝ) := (m*J n m x/q n m x-m*x)/rad n x

def ric (n m x p : ℝ) := p^2+((m+2)*x*p-m)/rad n x

lemma logRate_flux (hn : 0 < n) (_hm : 2 < m) (hx : x ∈ band n) :
    m*x+rad n x*logRate n m x = m*J n m x/q n m x := by
  rw [logRate,mul_div_cancel₀ _ (rad_pos hn hx).ne',add_sub_cancel]

lemma logRate_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (logRate n m) (ric n m x (logRate n m x)) x := by
  have hr := rad_pos hn hx
  have hq := q_pos hn hm hx
  have hv : HasDerivAt (fun y => m * J n m y/q n m y)
      ((m*x+rad n x*logRate n m x)*logRate n m x) x := by
    refine (((J_deriv hn hm hx).const_mul m).div (q_deriv n x hm) hq.ne').congr_deriv ?_
    rw [logRate_flux hn hm hx,logRate,J]
    have hm₀ : 0 < m := by linarith
    field_simp
    ring
  have hw : HasDerivAt (rad n) (-2*x) x :=
    (((hasDerivAt_id' x).pow 2).const_sub n).congr_deriv (by norm_num)
  refine ((hv.sub ((hasDerivAt_id' x).const_mul m)).div hw hr.ne').congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [← logRate_flux hn hm hx]
  unfold ric
  field_simp
  ring

/-- A barrier for the Riccati equation only has to have a one-sided defect:
the endpoint contribution vanishes because the weight is the original tail. -/
lemma compare (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hx₀ : 0 ≤ x)
    (L : ℝ → ℝ) (σ : ℝ)
    (hc : ContinuousOn L (Ici 0))
    (hd : ∀ u : ℝ, 0 < u → ∃ v, HasDerivAt L v u ∧
      0 ≤ σ * (rad n u*(v-L u^2) - (m+2)*u*L u + m)) :
    0 ≤ σ*(logRate n m x - L x) := by
  let I := Icc x (√n)
  let a (u : ℝ) := ∫ t in x..u, L t
  let F (u : ℝ) := σ*(m*J n m u-(m*u+rad n u*L u)*q n m u)*exp (-a u)
  have hI : I ⊆ Ici 0 := fun _ h => hx₀.trans h.1
  have hle := hx.2.le
  have hi : IntegrableOn L (uIcc x (√n)) := (hc.mono (by rw [uIcc_of_le hle];exact hI)).integrableOn_uIcc
  have ha : ContinuousOn a I := by
    simpa [I,uIcc_of_le hle] using intervalIntegral.continuousOn_primitive_interval hi
  have hfc : ContinuousOn F I := by
    have hq := q_cont n hm
    have hj := J_cont n hm
    have hl := hc.mono hI
    unfold F rad
    fun_prop
  have hfd (y : ℝ) (hy : y ∈ Ioo x (√n)) : ∃ v, HasDerivAt F v y ∧ v ≤ 0 := by
    have hy₀ := hx₀.trans_lt hy.1
    have hy' : y ∈ band n := ⟨hx.1.trans hy.1,hy.2⟩
    have hi' : IntervalIntegrable L volume x y := (hc.mono (show Icc x y ⊆ Ici 0 from
      fun _ h => hx₀.trans h.1)).intervalIntegrable_of_Icc hy.1.le
    obtain ⟨v,hv,hv'⟩ := hd y hy₀
    have he : HasDerivAt a (L y) y := intervalIntegral.integral_hasDerivAt_right hi'
      ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi y hy₀) hv.continuousAt
    have hw : HasDerivAt (rad n) (-2*y) y :=
      (((hasDerivAt_id' y).pow 2).const_sub n).congr_deriv (by norm_num)
    have hf := ((((J_deriv hn hm hy').const_mul m).sub
      ((((hasDerivAt_id' y).const_mul m).add (hw.mul hv)).mul (q_deriv n y hm))).const_mul σ).mul
      he.neg.exp
    refine ⟨_,hf,?_⟩
    have h : m*J n m y = rad n y*f n m y := by rw [J,mul_div_cancel₀ _ (by linarith : m ≠ 0)]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply]
    rw [h]
    linarith only [mul_nonneg (mul_nonneg hv' (q_pos hn hm hy').le) (exp_pos (-a y)).le]
  have hu := antitoneOn_of_deriv_nonpos (convex_Icc x (√n)) hfc
    (fun y hy => ((hfd y (by rwa [interior_Icc] at hy)).choose_spec.1).differentiableAt.differentiableWithinAt)
    (fun y hy => by obtain ⟨v,hv,hv'⟩ := hfd y (by rwa [interior_Icc] at hy);rwa [hv.deriv])
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hend : F (√n) = 0 := by simp [F,J,q,rad,sq_sqrt hn.le]
  rw [hend,show F x = σ*(logRate n m x-L x)*rad n x*q n m x by
    simp only [F,a,intervalIntegral.integral_same,neg_zero,exp_zero,mul_one,logRate]
    have hr := rad_pos hn hx
    have hq := q_pos hn hm hx
    field_simp
    ring] at hu
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hu (q_pos hn hm hx)) (rad_pos hn hx)

end SphericalCovering.AngularLoss.Exterior.Axis
