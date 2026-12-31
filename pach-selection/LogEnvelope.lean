module

public import LogJoint
public import ApexSectionRegular
public import ApexSectionArea

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSection ApexProfile MeasureTheory Real
open scoped Pointwise
variable {m : ℕ}

private lemma at_height (P : Pyramid m) (y : ℝ) :
    P.height (1-y/P.H) = 1-y := by
  rw [Pyramid.height,mul_sub,mul_one,mul_div_cancel₀ _ P.hH.ne']
  ring

/-- Measure a section at inward distance y, rather than at a fixed
    fraction of the total height. The apex may be outside the ball. -/
theorem inward_slice (P : Pyramid m) {y : ℝ} (hy : y ∈ Set.Icc 0 (min P.H 2)) :
    slice P.e P.clipped (1-y) = Metric.closedBall 0 (√(y*(2-y))) ∩
      simplex (P.face (1-y/P.H)) := by
  obtain ⟨lo,hi⟩ := hy
  obtain ⟨le,cap⟩ := le_min_iff.mp hi
  have ht : 1-y/P.H ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one P.hH).mpr le),sub_le_self _ (div_nonneg lo P.hH.le)⟩
  have total := P.slice_total ht
  rw [at_height] at total
  change slice P.e (Metric.closedBall 0 1) (1-y) ∩ slice P.e P.total (1-y) = _
  rw [total]
  congr 1
  ext x
  simp only [slice,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,plane_norm _ P.hz,
    ← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),sq_sqrt (mul_nonneg lo (sub_nonneg.mpr cap))]
  constructor <;> intro h <;> linarith only [h]

theorem inward_outside (P : Pyramid m) {y : ℝ} (hy : y ∉ Set.Icc 0 (min P.H 2)) :
    slice P.e P.clipped (1-y) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have h : ‖plane P.e (1-y) x‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show plane P.e (1-y) x ∈ Metric.closedBall 0 1 from hx.1)
  have hs := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
  rw [plane_norm _ P.hz] at hs
  have bound : y ≤ 2 := by nlinarith [sq_nonneg ‖x‖]
  have htotal : x ∈ slice P.e P.total (P.height (1-y/P.H)) := by
    rw [at_height]; exact hx.2
  obtain ⟨lo,hi⟩ := (P.mem_total htotal).1
  apply hy
  have pos : 0 ≤ y / P.H := by linarith only [hi]
  exact ⟨(mul_nonneg pos P.hH.le).trans_eq (div_mul_cancel₀ y P.hH.ne'),
    le_min ((div_le_one P.hH).mp (sub_nonneg.mp lo)) bound⟩

/-- Fubini with the exact truncation at the opposite pole, including
    the case H = 2. The endpoint fibers are retained as closed sets. -/
theorem inward_integral (P : Pyramid m) : volume.real P.clipped =
    ∫ y in Set.Icc 0 (min P.H 2), volume.real (Metric.closedBall 0 (√(y*(2-y))) ∩
      simplex (P.face (1-y/P.H))) := by
  rw [(slice_formula P.e P.hz P.clipped_compact).2,← integral_sub_left_eq_self _ volume 1,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    by_cases h : y ∈ Set.Icc 0 (min P.H 2)
    · rw [Set.indicator_of_mem h,inward_slice P h]
    rw [Set.indicator_of_notMem h,inward_outside P h,measureReal_empty]

def baseSection (m : ℕ) := simplex (reference m 0 0).vertex

lemma baseSection_pos (hm : 0 < m) : 0 < volume.real (baseSection m) := by
  rw [baseSection,(reference m 0 0).base_area hm]
  change 0 < |(edgeMatrix m 0 0).det| / (exp 0 * (m.factorial:ℝ))
  rw [edge_det hm]
  exact div_pos (abs_pos.mpr (mul_pos (referenceJac_pos m) (exp_pos _)).ne')
    (mul_pos (exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

lemma scaled_section (m : ℕ) (X Y t : ℝ) : simplex ((reference m X Y).face t) =
    (t*dilation m X Y) • baseSection m := by
  have e : (reference m X Y).face t = shifted (reference m 0 0).vertex 0 (t*dilation m X Y) := by
    funext i
    apply embed_injective (reference m X Y).e
    rw [reference_face,shifted,smul_zero,zero_add,embed_smul]
    have v : embed (reference m X Y).e ((reference m 0 0).vertex i) = ApexSlope.Bary.vertex i := by
      have h := reference_vertex (m:=m) 0 0 i
      simp only [dilation,sub_zero,zero_div,exp_zero,one_smul] at h
      exact h
    rw [v]
  rw [e,simplex_shift,smul_zero,zero_vadd]
  rfl

/-- The manuscript's F(A,h) in physical area and height coordinates. -/
def envelope (m : ℕ) (A h : ℝ) :=
  ∫ y in Set.Icc 0 (min h 2), volume.real (Metric.closedBall 0 (√(y*(2-y))) ∩
    ((1-y/h)*(A / volume.real (baseSection m))^(1/(m:ℝ))) • baseSection m)

theorem envelope_eq (hm : 0 < m) (a b : ℝ) : envelope m (exp a) (exp b) =
    overlap m (a - log (volume.real (baseSection m)) + b) b := by
  let X := a - log (volume.real (baseSection m)) + b
  have scale : dilation m X b = (exp a / volume.real (baseSection m))^(1/(m:ℝ)) := by
    rw [dilation,show X-b = a - log (volume.real (baseSection m)) from add_sub_cancel_right _ _,
      Real.rpow_def_of_pos (div_pos (exp_pos _) (baseSection_pos hm)),
      log_div (exp_pos _).ne' (baseSection_pos hm).ne',log_exp,mul_one_div]
  change _ = volume.real (reference m X b).clipped
  rw [inward_integral]
  simp_rw [scaled_section,scale]
  rfl

/-- Joint log-concavity of the stated integral, for all positive heights
    and areas, not just heights giving an apex strictly inside the ball. -/
theorem envelope_joint (hm : 0 < m) :
    (∀ a b, 0 < envelope m (exp a) (exp b)) ∧
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => log (envelope m (exp p.1) (exp p.2))) := by
  simp only [envelope_eq hm]
  exact ⟨fun _ _ => overlap_pos_all hm _ _,joint_marginal hm _⟩

end PachSelection.LogLift
