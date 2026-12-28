module

public import PachFloorVariance
public import PachFloorDensity

@[expose] public section
noncomputable section
namespace PachSelection.FloorCube
open MeasureTheory Real Finset Metric
open scoped Classical

/-- The affine tangent at the mean of the positive random variable. -/
private theorem tangent {x a p : ℝ} (hx : 0 < x) (ha : 0 < a) (hp : 0 ≤ p) :
    a^(-p) * (1 - p * (x/a-1)) ≤ x^(-p) := by
  have h : 1-p*(x/a-1) ≤ exp (log (x/a) * (-p)) := by
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx ha)) hp
    linarith only [e,add_one_le_exp (log (x/a) * (-p))]
  rw [← rpow_def_of_pos (div_pos hx ha),div_rpow hx.le ha.le] at h
  exact (le_div_iff₀' (rpow_pos_of_pos ha _)).mp h

theorem jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hf : ∀ x, 0 < f x)
    (hi : Integrable f μ) (hi' : Integrable (fun x => f x ^ (-p)) μ) (he : (∫ x, f x ∂μ) = a) :
    a ^ (-p) ≤ ∫ x, f x ^ (-p) ∂μ := by
  have hm : Integrable (fun x => p * (f x / a - 1)) μ :=
    ((hi.div_const a).sub (integrable_const 1)).const_mul p
  have h := integral_mono (((integrable_const 1).sub hm).const_mul (a^(-p))) hi'
    (fun x => tangent (hf x) ha hp)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub (integrable_const _) hm,integral_const_mul,
    integral_sub (hi.div_const a) (integrable_const _),integral_div,he] at h
  simpa [ha.ne'] using h

private theorem price (k : ℕ) :
    exp (-1/96) ≤ (1+(k:ℝ)/(48*(k+1)^2))^(-((k:ℝ)+2)/2) := by
  let t := (k:ℝ)/(48*(k+1)^2)
  have ht : 0 < 1+t := by unfold t; positivity
  rw [rpow_def_of_pos ht,exp_le_exp]
  have h : log (1+t) ≤ t := by linarith only [log_le_sub_one_of_pos ht]
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)+2)
  have b : ((k:ℝ)+2)*t ≤ 1/48 := by
    unfold t
    field_simp
    nlinarith
  linarith

private theorem scale_energy {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (k : ℕ) :
    (2 * (u/(4*d)))^k * (u^2 * (1+(k:ℝ)/(48*d^2)))^(-((k:ℝ)+2)/2) =
      (1+(k:ℝ)/(48*d^2))^(-((k:ℝ)+2)/2) / ((2*d)^k * u^2) := by
  have h : (u^2)^(-((k:ℝ)+2)/2) = (u^k*u^2)⁻¹ := by
    rw [← rpow_natCast_mul hu.le]
    rw [show (↑(2:ℕ):ℝ)*(-((k:ℝ)+2)/2) = -((k:ℝ)+2) by push_cast; ring,
      rpow_neg hu.le,rpow_add hu,rpow_natCast,rpow_two]
  rw [mul_rpow (by positivity) (by positivity),h,
    show 2*(u/(4*d)) = u/(2*d) by field_simp; norm_num,div_pow]
  field_simp

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem cube_mass (B : E →ₗ[ℝ] E) (hunit : ∀ i, ‖B (EuclideanSpace.basisFun ι ℝ i)‖ = 1)
    (w : E) {u : ℝ} (hu : √(1+‖B w‖^2) = u) :
    exp (-1/96) / ((2*((Fintype.card ι:ℝ)+1))^(Fintype.card ι) * u^2) ≤
      ∫ v in ball w.ofLp (u/(4*((Fintype.card ι:ℝ)+1))), floorDensity B v := by
  let k := Fintype.card ι
  let d := (k:ℝ)+1
  let p := ((k:ℝ)+2)/2
  let R := u/(4*d)
  have hup : 0 < u := by rw [← hu]; positivity
  have hd : 0 < d := by unfold d; positivity
  have hR : 0 < R := by unfold R; positivity
  have hp : 0 < p := by unfold p; positivity
  let : IsProbabilityMeasure (law ι R) := probability _ hR
  have u2 : u^2 = 1+‖B w‖^2 := by rw [← hu,sq_sqrt (by positivity)]
  let a := u^2 * (1+(k:ℝ)/(48*d^2))
  have ha : 0 < a := by unfold a; positivity
  have e : (∫ x, energy B w x ∂law ι R) = a := by
    rw [energy_mean B hR hunit,← u2]
    unfold a R k
    field_simp
    ring
  have f (x : ι → ℝ) : energy B w x ^ (-p) = floorDensity B (w.ofLp+x) := by
    unfold p k
    rw [← neg_div]
    rfl
  have hfi : Integrable (fun x => energy B w x ^ (-p)) (law ι R) := by
    simp_rw [f]
    exact continuous_integrable hR ((continuous_floorDensity B).comp (continuous_const.add continuous_id))
  have J := jensen hp.le ha (fun x => show 0 < energy B w x by unfold energy; positivity)
    (continuous_integrable hR (energy_cont B w)) hfi e
  simp_rw [f] at J
  rw [law_integral hR,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at J
  have shift : (∫ x in ball (0:ι → ℝ) R, floorDensity B (w.ofLp+x)) =
      ∫ v in ball w.ofLp R, floorDensity B v := by
    have h := integral_add_left_eq_self (μ := volume) ((ball w.ofLp R).indicator (floorDensity B)) w.ofLp
    rw [integral_indicator measurableSet_ball] at h
    refine Eq.trans ?_ h
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    simp [Set.indicator,mem_ball,dist_eq_norm]
  rw [shift] at J
  change _ ≤ ∫ v in ball w.ofLp R, floorDensity B v
  refine le_trans ?_ J
  change exp (-1/96) / ((2*d)^k * u^2) ≤ (2*R)^k * a^(-p)
  unfold a R p
  rw [← neg_div,scale_energy hup hd]
  exact div_le_div_of_nonneg_right (price k) (by positivity)

#check jensen
#check cube_mass
#print axioms jensen
#print axioms cube_mass

end PachSelection.FloorCube
