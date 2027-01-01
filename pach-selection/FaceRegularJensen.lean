module

public import FaceTiltMass
public import FaceClippedTrial
public import PachRayRegular

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.HalfNormal
open Finset Real

def tilt (h s : ℝ) := exp (-(s^2)/(2*h))

def step (h m : ℝ) := exp (-(2*m+1)/(2*h))

lemma tilt_pos (h s : ℝ) : 0 < tilt h s := exp_pos _
lemma tilt_le {h : ℝ} (hh : 0 < h) (s : ℝ) : tilt h s ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

lemma drop_compare {h m s d : ℝ} (hh : 0 < h) (h₁ : -m ≤ s)
    (hs : s ≤ m) (hd : d ≤ 0) : tilt h s*d ≤ tilt h m*d := by
  have h₂ : s^2 ≤ m^2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨h₁,hs⟩) _
  exact mul_le_mul_of_nonpos_right
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h₂) (by positivity))) hd

lemma tilt_residual {h m s E : ℝ} (hh : 0 < h) (hm : 0 ≤ m)
    (he : ∀ z : ℝ, 2*s*z-m*z^2 ≤ E) (z : ℝ) :
    tilt h s*(2*s*z-m*z^2-m) ≤ tilt h m*(E-m) := by
  rcases le_total |s| m with hs|hs
  · have hz : 2*s*z-m*z^2-m ≤ 0 := by
      have hp := mul_le_mul_of_nonneg_right hs (abs_nonneg z)
      rw [← abs_mul] at hp
      have hu := mul_nonneg hm (sq_nonneg (|z|-1))
      rw [sub_sq,sq_abs] at hu
      linarith only [hp,hu,le_abs_self (s*z)]
    exact (drop_compare hh (abs_le.mp hs).1 (abs_le.mp hs).2 hz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (he z) le_rfl) (tilt_pos _ _).le)
  have h₂ : m^2 ≤ s^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hm hs _
  have h₃ : m ≤ E := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h] at hs; linarith only [he 1,hs]
    rw [abs_of_nonpos h] at hs; linarith only [he (-1),hs]
  have hu : tilt h s ≤ tilt h m := exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h₂) (by positivity))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (he z) le_rfl) (tilt_pos _ _).le).trans
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h₃))

lemma extended_tilt {h m s E : ℝ} (hh : 0 < h) (hm : 0 ≤ m)
    (he : ∀ z : ℝ, 2*s*z-m*z^2 ≤ E) (z : ℝ) :
    step h m*(tilt h s-(tilt h s*(m+1)*(z^2-1)+tilt h m*(E-m))/(2*h)) ≤ tilt h (s+z) := by
  let d := ((2*m+1)-(2*s*z+z^2))/(2*h)
  have h₀ : tilt h (s+z) = step h m*(tilt h s*exp d) := by
    rw [step,tilt,tilt,← exp_add,← exp_add]
    congr 1
    unfold d; ring
  rw [h₀]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp d) (tilt_pos _ _).le)
  unfold d
  field_simp
  linarith only [tilt_residual hh hm he z]

lemma sum_energy {κ : Type} [Fintype κ] (x : κ → ℝ) (z : ℝ) :
    2*(∑ i, x i)*z-(Fintype.card κ:ℝ)*z^2 ≤ ∑ i, x i^2 := by
  have he : (0:ℝ) ≤ ∑ i, (x i-z)^2 := by positivity
  simp only [sub_sq,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  linarith only [he]

end PachSelection.Orthant.HalfNormal
