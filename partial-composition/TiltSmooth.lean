module

public import TiltProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Real Filter Set
open scoped Topology
variable {s b : ℝ}

lemma gain_ne (hs : 0 ≤ s) (e : s^2 = 1-b^2) (u : ℝ) : gain s u ≠ 0 := by
  have h : 0 ≤ 1-s := by nlinarith [sq_nonneg b]
  rw [gain_eq,major,minor]
  exact (add_pos_of_pos_of_nonneg (by positivity) (by positivity)).ne'

private lemma log_derivative (hs : 0 ≤ s) (e : s^2 = 1-b^2) (u : ℝ) :
    HasDerivAt (fun v => log (gain s v)) (-slope s u) u := by
  refine (((hasDerivAt_cosh u).sub ((hasDerivAt_sinh u).const_mul s)).log
    (gain_ne hs e u)).congr_deriv ?_
  unfold slope gain
  rw [Pi.sub_apply]
  ring

private lemma join {g : ℝ → ℝ} {a : ℝ} (h : HasDerivAt g 0 a) :
    HasDerivAt (fun v => g (min v a)) 0 a := by
  have l : HasDerivWithinAt (fun v => g (min v a)) 0 (Iic a) a := by
    apply h.hasDerivWithinAt.congr_of_mem _ le_rfl
    exact fun _ hv => congrArg g (min_eq_left hv)
  have r : HasDerivWithinAt (fun v => g (min v a)) 0 (Ici a) a := by
    apply (hasDerivAt_const a (g a)).hasDerivWithinAt.congr_of_mem _ le_rfl
    exact fun _ hv => congrArg g (min_eq_right hv)
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using l.union r

/-- At a kink it is the gain, not the clip, which is differentiable.
    Its first derivative vanishes on the entire saturated side. -/
theorem coordinate_derivative (hs : 0 ≤ s) (hb : 0 ≤ b) (e : s^2 = 1-b^2) (u : ℝ) :
    HasDerivAt (fun v => log (gain s (clip s b v))) (-slope s (clip s b u)) u := by
  rcases eq_or_lt_of_le hb with h|h
  · have clip_id (v : ℝ) : clip s b v = v := by
      rw [clip,ite_eq_left (by rw [active,← h,zero_div]; exact exp_pos _)]
    simp_rw [clip_id]
    exact log_derivative hs e u
  let a := log ((1+s)/b)
  have stop : slope s a = 0 := by
    have no : ¬active s b a := by
      rw [active,exp_neg,show exp a = (1+s)/b from exp_log (by positivity),inv_div]
      exact lt_irrefl _
    simpa only [a,clipping hs h,min_self] using (inactive hs e no).2
  simp_rw [clipping hs h]
  change HasDerivAt (fun v => log (gain s (min v a))) (-slope s (min u a)) u
  rcases lt_trichotomy u a with lt|eq|lt
  · rw [min_eq_left lt.le]
    apply (log_derivative hs e u).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds lt] with v hv
    rw [min_eq_left (le_of_lt (show v < a from hv))]
  · rw [eq,min_self,stop,neg_zero]
    exact join (g:=fun v => log (gain s v)) (by simpa only [stop,neg_zero] using log_derivative hs e a)
  · rw [min_eq_right lt.le,stop,neg_zero]
    apply (hasDerivAt_const u (log (gain s a))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds lt] with v hv
    rw [min_eq_right (le_of_lt (show a < v from hv))]

end PartialComposition.ProductLaw.Tilt
