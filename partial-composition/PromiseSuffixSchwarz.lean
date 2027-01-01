module

public import PromiseSuffixCap
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Metric Filter Topology
open scoped Classical ComplexConjugate

/-- Use Schwarz repeatedly instead of taking a boundary limit in Jensen's
formula. All evaluations are interior to the half-plane. -/
structure Schur (F : ℂ → ℂ) : Prop where
  analytic : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ F z
  unit : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1

def reflectDisk (p w : ℂ) := (p-w*conj p)/(1-w)
def factorDisk (p z : ℂ) := (z-p)/(z-conj p)

lemma norm_gap (p z : ℂ) : ‖z-conj p‖^2 - ‖z-p‖^2 = 4*p.im*z.im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

variable {p z w : ℂ} {F : ℂ → ℂ}

lemma disk_den (hp : 0 < p.im) (hz : 0 < z.im) : z-conj p ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  rw [Complex.sub_im,Complex.conj_im,Complex.zero_im] at h
  linarith

lemma disk_lt (hp : 0 < p.im) (hz : 0 < z.im) : ‖factorDisk p z‖ < 1 := by
  rw [factorDisk,norm_div,div_lt_one (norm_pos_iff.mpr (disk_den hp hz))]
  nlinarith only [norm_gap p z,mul_pos hp hz,norm_nonneg (z-p),norm_nonneg (z-conj p)]

lemma disk_sub (hw : ‖w‖ < 1) : 1-w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hw
  exact lt_irrefl _ hw

lemma disk_pos (hp : 0 < p.im) (hw : ‖w‖ < 1) : 0 < (reflectDisk p w).im := by
  have ne := disk_sub hw
  let x := reflectDisk p w
  have eq : x-p = w*(x-conj p) := by unfold x reflectDisk; field_simp; ring
  have nz : x-conj p ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at eq
    have contra := (sub_eq_zero.mp eq).symm.trans (sub_eq_zero.mp zero)
    have bad := congrArg Complex.im contra
    rw [Complex.conj_im] at bad
    linarith
  have small : ‖x-p‖ < ‖x-conj p‖ := by
    rw [eq,norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr nz) hw
  have gap := norm_gap p x
  have pos : 0 < 4*p.im*x.im := by
    rw [← gap]
    exact sub_pos.mpr (pow_lt_pow_left₀ small (norm_nonneg _) (by decide))
  exact pos_of_mul_pos_right pos (by positivity)

lemma disk_back (hp : 0 < p.im) (hz : 0 < z.im) : reflectDisk p (factorDisk p z) = z := by
  rw [reflectDisk,div_eq_iff (disk_sub (disk_lt hp hz))]
  have ne := disk_den hp hz
  unfold factorDisk
  field_simp
  ring

lemma schur_zero (h : Schur F) (hp : 0 < p.im) (zero : F p = 0) (hz : 0 < z.im) :
    ‖F z‖ ≤ ‖factorDisk p z‖ := by
  let G := fun w => F (reflectDisk p w)
  have idn : G 0 = 0 := by simp [G,reflectDisk,zero]
  have diff : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have ne := disk_sub (mem_ball_zero_iff.mp hw)
    exact ((h.analytic _ (disk_pos hp (mem_ball_zero_iff.mp hw))).differentiableAt.comp w
      (show DifferentiableAt ℂ (reflectDisk p) w by unfold reflectDisk; fun_prop)).differentiableWithinAt
  have maps : Set.MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    intro w hw
    rw [idn,mem_closedBall,dist_zero_right]
    exact h.unit _ (disk_pos hp (mem_ball_zero_iff.mp hw))
  have bound := Complex.dist_le_dist_of_mapsTo_ball diff maps (mem_ball_zero_iff.mpr (disk_lt hp hz))
  rw [idn,dist_zero_right,dist_zero_right] at bound
  unfold G at bound
  rwa [disk_back hp hz] at bound

def stripZero (p : ℂ) (F : ℂ → ℂ) (z : ℂ) := (z-conj p)*dslope F p z

lemma split_zero (zero : F p = 0) (hp : 0 < p.im) (hz : 0 < z.im) :
    F z = factorDisk p z * stripZero p F z := by
  rw [stripZero,factorDisk,← mul_assoc,div_mul_cancel₀ _ (disk_den hp hz)]
  exact (sub_smul_dslope_of_zero zero z).symm

lemma strip_schur (h : Schur F) (hp : 0 < p.im) (zero : F p = 0) : Schur (stripZero p F) := by
  have an (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ (stripZero p F) z :=
    (analyticAt_id.sub analyticAt_const).mul ((h.analytic z hz).dslope p)
  refine ⟨an,?_⟩
  have off (z : ℂ) (hz : 0 < z.im) (ne : z ≠ p) : ‖stripZero p F z‖ ≤ 1 := by
    have a := schur_zero h hp zero hz
    rw [split_zero zero hp hz,norm_mul] at a
    have nonzero : factorDisk p z ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (disk_den hp hz)
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr nonzero)).mp (by rw [mul_one]; exact a)
  intro z hz
  by_cases ne : z = p
  · subst z
    have cont := (an p hp).continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:={p}ᶜ))
    refine le_of_tendsto cont ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)] with x hx hpos
    exact off x hpos hx
  exact off z hz ne

end PartialComposition.Suffix
