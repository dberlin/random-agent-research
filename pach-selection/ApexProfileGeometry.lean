module

public import ApexProfile

@[expose] public section
noncomputable section
namespace PachSelection.ApexProfile
open MeasureTheory Real Set Matrix Finset ApexSlope ApexSlope.Bary
open scoped RealInnerProductSpace

variable {m k : ℕ} {X Y : ℝ}

/-- A homothety with a rank-one update in the direction of all ones. -/
def axial (k : ℕ) (a b : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (if i = j then a else 0) + b

theorem axial_det (m : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (axial (m+1) a b).det = a^m * (a + ((m:ℝ)+1)*b) := by
  let U : Matrix (Fin (m+1)) Unit ℝ := Matrix.of fun _ _ => b/a
  let V : Matrix Unit (Fin (m+1)) ℝ := Matrix.of fun _ _ => 1
  have h : axial (m+1) a b = a • (1 + U * V) := by
    ext i j
    simp only [axial,U,V,of_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,
      Matrix.one_apply,Fintype.sum_unique,mul_one,smul_eq_mul]
    split <;> field_simp
    ring
  rw [h,Matrix.det_smul,Matrix.det_one_add_mul_comm,Matrix.det_unique,Fintype.card_fin]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,U,V,Matrix.mul_apply,of_apply,one_mul,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  rw [pow_succ]
  field_simp

theorem axial_action (a b : ℝ) (u : Chart k) (i : Fin k) :
    (axial k a b).toLin' u i = a * u i + b * ∑ j, u j := by
  simp [axial,toLin'_apply,mulVec,dotProduct,add_mul,Finset.sum_add_distrib,Finset.mul_sum]

def dilation (m : ℕ) (X Y : ℝ) := exp ((X-Y)/(m:ℝ))

def side (m : ℕ) (X Y : ℝ) := scale m * dilation m X Y

def heightNorm (m : ℕ) := √((m:ℝ)+1)

def center (m : ℕ) (Y : ℝ) : Point (m+1) := WithLp.toLp 2 fun _ => (1-exp Y) / heightNorm m

def edgeMatrix (m : ℕ) (X Y : ℝ) := axial (m+1) (side m X Y)
  ((heightNorm m * exp Y - side m X Y) / ((m:ℝ)+1))

def place (X Y : ℝ) (u : Chart (m+1)) : Point (m+1) :=
  center m Y + WithLp.toLp 2 ((edgeMatrix m X Y).toLin' u)

def pyramid (m : ℕ) (X Y : ℝ) := (place X Y) '' body (m+1) 1

def overlap (m : ℕ) (X Y : ℝ) := volume.real (Metric.closedBall 0 1 ∩ pyramid m X Y)

theorem referenceJac_pos (m : ℕ) : 0 < referenceJac m := by unfold referenceJac scale; positivity

private theorem hn_pos (m : ℕ) : 0 < heightNorm m := by unfold heightNorm; positivity

private theorem hn_sq (m : ℕ) : heightNorm m ^ 2 = (m:ℝ)+1 := sq_sqrt (by positivity)

private theorem jac_eq (m : ℕ) : referenceJac m = scale m ^ m * heightNorm m := by
  have e : √((m:ℝ)+2) * scale m = heightNorm m := by
    unfold scale heightNorm
    rw [sqrt_div (by positivity),mul_div_cancel₀ _ (by positivity)]
  rw [referenceJac,pow_succ,← e]
  ring

/-- `X` is the log of the full pyramid-volume ratio. The height and the
transverse dilation are not independent Jacobian factors after reparametrizing. -/
theorem edge_det (hm : 0 < m) (X Y : ℝ) :
    (edgeMatrix m X Y).det = referenceJac m * exp X := by
  have a : 0 < side m X Y := by unfold side scale dilation; positivity
  rw [edgeMatrix,axial_det m a,mul_div_cancel₀ _ (by positivity),add_sub_cancel,
    side,mul_pow,jac_eq,dilation,← exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
  rw [mul_assoc,mul_left_comm (exp _),← exp_add,sub_add_cancel,mul_assoc]

theorem place_apply (X Y : ℝ) (u : Chart (m+1)) (i : Fin (m+1)) :
    place X Y u i = (1-exp Y + exp Y*(∑ j, u j))/heightNorm m +
      side m X Y * (u i - (∑ j, u j)/((m:ℝ)+1)) := by
  change (1-exp Y)/heightNorm m + (edgeMatrix m X Y).toLin' u i = _
  rw [edgeMatrix,axial_action]
  have h := hn_pos m
  field_simp
  linear_combination (exp Y * ∑ j, u j) * hn_sq m

/-- Inward displacement and transverse coordinate on every barycentric ray. -/
theorem place_ray (X Y t : ℝ) (u : Chart m) (i : Fin (m+1)) :
    place X Y (t • coeff u) i = (1-exp Y + exp Y*t)/heightNorm m +
      dilation m X Y * t * point u i := by
  rw [place_apply,point_apply,side]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,coeff_sum,mul_one]
  ring

private theorem centered_square (u : Chart (m+1)) (r a : ℝ) :
    (∑ i, (r/heightNorm m + a*(u i - (∑ j, u j)/((m:ℝ)+1)))^2) =
      r^2 + a^2*((∑ i, u i^2) - (∑ i, u i)^2/((m:ℝ)+1)) := by
  let b := r/heightNorm m - a*(∑ j, u j)/((m:ℝ)+1)
  have e (i : Fin (m+1)) : (r/heightNorm m + a*(u i - (∑ j, u j)/((m:ℝ)+1)))^2 =
      a^2*u i^2 + (2*a*b)*u i + b^2 := by unfold b; ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul]
  have h := hn_pos m
  rw [← hn_sq m]
  unfold b
  rw [← hn_sq m]
  field_simp
  ring

theorem place_norm (X Y : ℝ) (u : Chart (m+1)) : ‖place X Y u‖^2 = form X Y u := by
  have sc : scale m^2 = ((m:ℝ)+1)/(m+2) := sq_sqrt (by positivity)
  have g : dilation m X Y ^ 2 = stretch m X Y := by
    rw [dilation,sq,← exp_add,stretch]
    congr 1
    ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,place_apply,centered_square,side,mul_pow,sc,g,
    form,transverse,Nat.cast_succ]
  rw [show (m:ℝ)+1+1 = m+2 by ring]
  field_simp

/-- The physical ball clipped by the regular axial pyramid has precisely
the coefficient volume multiplied by its affine Jacobian. -/
theorem overlap_eq (hm : 0 < m) (X Y : ℝ) : overlap m X Y =
    referenceJac m * exp X * volume.real (sectionBody m X Y) := by
  have he : (fun y => center m Y + y) ⁻¹' (Metric.closedBall 0 1 ∩ pyramid m X Y) =
      WithLp.ofLp ⁻¹' ((edgeMatrix m X Y).toLin' '' sectionBody m X Y) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right,
      pyramid,Set.mem_image]
    constructor
    · rintro ⟨hy,u,hu,e⟩
      rw [← e] at hy
      have le : form X Y u ≤ 1 := by rw [← place_norm]; nlinarith [norm_nonneg (place X Y u)]
      exact ⟨u,⟨hu,le⟩,congrArg WithLp.ofLp (add_left_cancel e)⟩
    · rintro ⟨u,hu,e⟩
      have eq : place X Y u = center m Y + y := by rw [place,e,WithLp.toLp_ofLp]
      have le : form X Y u ≤ 1 := hu.2
      rw [← place_norm] at le
      exact ⟨by rw [← eq]; nlinarith,_,hu.1,eq⟩
  unfold overlap Measure.real
  rw [← measure_preimage_add volume (center m Y),he,
    (PiLp.volume_preserving_ofLp (Fin (m+1))).measure_preimage_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',edge_det hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (mul_pos (referenceJac_pos m) (exp_pos X))]

theorem overlap_profile (hm : 0 < m) (X Y : ℝ) (hy : exp Y < 2) :
    overlap m X Y = ballKappa (m+1) * regularSolidAngle (m+1) * profile (m+1) (law m) X Y :=
  (overlap_eq hm X Y).trans (volume_profile m X Y hy)

theorem overlap_zero (hm : 0 < m) :
    overlap m 0 0 = ballKappa (m+1) * regularSolidAngle (m+1) := by
  rw [overlap_eq hm,exp_zero,mul_one,basepoint]

#check edge_det
#check place_ray
#check place_norm
#check overlap_profile
#check overlap_zero
#print axioms edge_det
#print axioms place_ray
#print axioms place_norm
#print axioms overlap_profile
#print axioms overlap_zero

end PachSelection.ApexProfile
