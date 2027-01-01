module

public import PlanarPacking

@[expose] public section
noncomputable section
namespace PachSelection.PlanarPacking
open Real Set MeasureTheory Matrix Metric WithLp
open scoped ENNReal RealInnerProductSpace

def straighten : Matrix (Fin 2) (Fin 2) ℝ := !![√(3/2),√(3/2);-√(1/2),√(1/2)]

lemma straighten_det : |LinearMap.det straighten.toLin'| = √3 := by
  rw [LinearMap.det_toLin',Matrix.det_fin_two]
  change |√(3/2)*√(1/2) - √(3/2)*(-√(1/2))| = √3
  rw [mul_neg,sub_neg_eq_add,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2),abs_of_pos (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2*(1/2)),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma straighten_disk : straighten.toLin' '' disk ⊆
    (toLp 2 : Coord → EuclideanSpace ℝ (Fin 2)) ⁻¹' closedBall 0 1 := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_preimage,mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (√(3/2)*x 0 + √(3/2)*x 1)*(√(3/2)*x 0 + √(3/2)*x 1) +
    (-√(1/2)*x 0 + √(1/2)*x 1)*(-√(1/2)*x 0 + √(1/2)*x 1) ≤ 1^2
  change (x 0+x 1)^2+(x 0)^2+(x 1)^2 ≤ 1 at hx
  linarith only [hx,congrArg (fun z => z*(x 0+x 1)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)),
    congrArg (fun z => z*(x 0-x 1)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2))]

lemma regular_upper_two : regularSolidAngle 2 ≤ 1/6 := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hh := measure_mono (μ := volume) straighten_disk
  rw [Measure.addHaar_image_linearMap,straighten_det,
    (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet] at hh
  have hb : ENNReal.ofReal (√3) * (6 * volume (regularAngleBody 2)) ≤ volume B :=
    (mul_le_mul_of_nonneg_left six_pack (by exact bot_le)).trans hh
  have hr := ENNReal.toReal_mono (measure_closedBall_lt_top.ne) hb
  have hv : volume.real B = ballKappa 2 := by
    simp only [B,ballKappa,Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ← measureReal_def,← measureReal_def,hv] at hr
  norm_num at hr
  rw [regularSolidAngle,div_le_iff₀ (ballKappa_pos (by decide))]
  norm_num
  linarith only [hr]

end PachSelection.PlanarPacking
