module

public import PachRefineMomentRidge
public import PachNarrowDimension

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric WithLp MeasureTheory
open scoped MatrixOrder Pointwise InnerProductSpace
variable {d : ℕ} {C : Mat d}

lemma det_euclidean (A : Mat d) : LinearMap.det A.toEuclideanLin = A.det := by
  rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]

lemma inverse_image (pos : C.PosDef) (D : Set (Space d)) (ball : ∀ z ∈ D, quad C⁻¹ z ≤ 4) :
    (volume.real D)^2 ≤ C.det*(ballKappa d*2^d)^2 := by
  obtain ⟨R,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.posSemidef.inv.nonneg
  have det := congrArg Matrix.det eq
  rw [det_nonsing_inv,det_mul,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    det_transpose,← sq] at det
  have sub : R.toEuclideanLin '' D ⊆ closedBall 0 2 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
    change ‖toLp 2 (R *ᵥ z.ofLp)‖^2 ≤ _
    have h := ball z hz
    rw [quad,eq,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      ← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose] at h
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_toLp_toLp,star_trivial]
    exact h.trans_eq (by norm_num)
  have vol := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
  rw [volume_real_closedBall_eq_kappa _ (by norm_num),finrank_euclideanSpace_fin,
    measureReal_def,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    det_euclidean,← measureReal_def] at vol
  have pay := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) measureReal_nonneg) vol 2
  rw [mul_pow,sq_abs,← det,Ring.inverse_eq_inv,inv_mul_le_iff₀ pos.det_pos] at pay
  exact pay

lemma ridge_logdet {K : Set (Space d)} {H : Mat d} {x : ℝ} (hd : 0 < d)
    (hc : IsCompact K) (hn : K.Nonempty) (psd : H.PosSemidef)
    (opt : ∀ y ∈ K, quad (H + (exp (-x)^2/d) • 1)⁻¹ y ≤ (H * (H + (exp (-x)^2/d) • 1)⁻¹).trace) :
    2*d*log (enlargedRadius K x)-2*d ≤ log (ridge H (exp (-x))).det := by
  let D := K+closedBall 0 (exp (-x))
  have dp : (0:ℝ) < d := by positivity
  have kp := ballKappa_pos hd
  have vp : 0 < volume.real D := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro eq
    have p := enlargedRadius_pos hd hc hn x
    change 0 < (volume.real D/ballKappa d)^(1/(d:ℝ)) at p
    rw [← eq,zero_div,Real.zero_rpow (by positivity)] at p
    exact lt_irrefl _ p
  have pos := ridge_pos psd (exp_pos (-x))
  have cap := inverse_image pos D (ridge_image psd hd (exp_pos _) opt)
  have h := log_le_log (sq_pos_of_pos vp) cap
  rw [log_pow,log_mul pos.det_pos.ne' (by positivity),log_pow,log_mul kp.ne' (by positivity),log_pow] at h
  change 2*d*log ((volume.real D/ballKappa d)^(1/(d:ℝ)))-2*d ≤ _
  rw [log_rpow (div_pos vp kp),log_div vp.ne' kp.ne',mul_assoc 2 (d:ℝ),← mul_assoc (d:ℝ),
    mul_one_div_cancel dp.ne',one_mul]
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)) dp.le]

end PachSelection.Refine
