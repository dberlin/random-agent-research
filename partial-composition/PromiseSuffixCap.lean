module

public import PromiseSuffixType
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Metric Set
open scoped Classical
variable {ι : Type} {rule : Finset ι → ℕ → Prop} {p : (ι → ℝ) → ℝ}
  {F : (ι → ℂ) → ℂ} {L V : ℝ} {v : ι → ℝ} {A : Finset ι} {k : ℕ}

/-- Use a disk of fixed radius in a normalized parameter. In particular
this argument also handles type zero without dividing by L. -/
theorem price_cap (h : AnalyticTest rule p L F) (unit : ∀ x, |p x| ≤ 1)
    (high : 3/8 ≤ p (fun i => (v i)⁻¹)) (req : rule A k) (kp : 0 < k)
    (vp : 0 < V) (heavy : ∀ i ∈ A, V ≤ v i) : V < 16*L := by
  by_contra! low
  let X := fun i (w : ℂ) => if i ∈ A then w / (v i:ℂ) else ((v i)⁻¹ : ℝ)
  let G := fun w => F (fun i => X i w)
  have an (w : ℂ) (i : ι) : AnalyticAt ℂ (X i) w := by
    by_cases e : i ∈ A
    · have ne : (v i:ℂ) ≠ 0 := by exact_mod_cast (vp.trans_le (heavy i e)).ne'
      simp only [X,ite_eq_left e]; fun_prop
    simp only [X,ite_eq_right e]; exact analyticAt_const
  have zero : G 0 = 0 := by
    have pos : (0:ℕ∞) < k := by exact_mod_cast kp
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (pos.trans_le (h.zeros X req (an 0)
      (fun i hi => by simp [X,hi]))).ne'
  have maps : MapsTo G (ball 0 16) (closedBall (G 0) 3) := by
    intro w hw
    rw [zero,mem_closedBall,dist_zero_right]
    change ‖F (fun i => X i w)‖ ≤ 3
    refine (sharp_type h unit _ (M:=16/V) (by positivity) ?_).trans ?_
    · intro i
      by_cases e : i ∈ A
      · have vi := vp.trans_le (heavy i e)
        simp only [X,ite_eq_left e,Complex.div_ofReal_im,abs_div,abs_of_pos vi]
        exact div_le_div₀ (by norm_num) ((Complex.abs_im_le_norm w).trans
          (mem_ball_zero_iff.mp hw).le) vp (heavy i e)
      simp only [X,ite_eq_right e,Complex.ofReal_im,abs_zero]
      positivity
    apply le_trans _ Real.exp_one_lt_three.le
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc,div_le_iff₀ vp]
    linarith
  have diff : Differentiable ℂ G := fun w => (h.analytic X (an w)).differentiableAt
  have bound := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff.differentiableOn maps
    (show (1:ℂ) ∈ ball 0 16 by norm_num [mem_ball])
  have e : G 1 = (p (fun i => (v i)⁻¹) : ℂ) := by
    unfold G; rw [← h.trace]; congr 1
    funext i; simp [X,one_div]
  rw [zero,e,dist_zero_right,dist_zero_right,norm_one,Complex.norm_real,Real.norm_eq_abs] at bound
  linarith only [high,bound,le_abs_self (p (fun i => (v i)⁻¹))]

end PartialComposition.Suffix
