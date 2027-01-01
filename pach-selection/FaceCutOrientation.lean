module

public import FaceCutTurn

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Set Real MeasureTheory Needle

structure Centered (α β A B : ℝ) : Prop where
  left : 0 < α
  right : 0 < β
  width : α+β < π
  pos : ∀ t ∈ Icc (-α) β, 0 ≤ trig A B t
  mean : (∫ t in -α..β, trig A B t*sin t) = 0

variable {α β A B : ℝ}

lemma Centered.sines (w : Centered α β A B) : 0 < sin α ∧ 0 < sin β :=
  ⟨sin_pos_of_pos_of_lt_pi w.left (by linarith only [w.right,w.width]),
    sin_pos_of_pos_of_lt_pi w.right (by linarith only [w.left,w.width])⟩

lemma Centered.zero (w : Centered α β A B) : 0 ≤ A ∧ (A = 0 → B = 0) := by
  have h : -α ≤ β := by linarith only [w.left,w.right]
  constructor
  · simpa [trig] using w.pos 0 ⟨neg_nonpos.mpr w.left.le,w.right.le⟩
  intro he
  have h₁ := w.pos (-α) (left_mem_Icc.mpr h)
  have h₂ := w.pos β (right_mem_Icc.mpr h)
  rw [trig,he,zero_mul,zero_add,sin_neg,mul_neg,neg_nonneg] at h₁
  rw [trig,he,zero_mul,zero_add] at h₂
  exact le_antisymm (nonpos_of_mul_nonpos_left h₁ w.sines.1) (nonneg_of_mul_nonneg_left h₂ w.sines.2)

lemma sin_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x+y < π) (h : x < y) :
    sin x < sin y := by
  have h₁ : 0 < cos ((y+x)/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx,hy,pi_pos],
    by linarith only [he]⟩
  have h₂ : 0 < sin ((y-x)/2) := sin_pos_of_pos_of_lt_pi (by linarith only [h])
    (by linarith only [hx,he,pi_pos])
  apply sub_pos.mp
  rw [Real.sin_sub_sin]; positivity

lemma cosine_moment (a b : ℝ) : (∫ t in a..b, cos t*sin t) = (sin b^2-sin a^2)/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => sin x^2/2) (cos t*sin t) t := by
    convert ((Real.hasDerivAt_sin t).pow 2).div_const 2 using 1
    norm_num; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => hd t)
    ((continuous_cos.mul continuous_sin).intervalIntegrable a b)
  exact h.trans (by ring)

lemma Centered.balance (w : Centered α β A B) :
    A*((sin β)^2-(sin α)^2)/2+B*(∫ t in -α..β, (sin t)^2) = 0 := by
  have h := w.mean
  have he (t : ℝ) : trig A B t*sin t = A*(cos t*sin t)+B*(sin t)^2 := by unfold trig; ring
  simp only [he] at h
  rw [intervalIntegral.integral_add ((show Continuous (fun t => A*(cos t*sin t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => B*(sin t)^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,cosine_moment,sin_neg,neg_sq] at h
  linarith only [h]

lemma Centered.energy (w : Centered α β A B) : 0 ≤ ∫ t in -α..β, (sin t)^2 :=
  intervalIntegral.integral_nonneg (by linarith only [w.left,w.right]) (fun _ _ => sq_nonneg _)

lemma Centered.favorable_order (w : Centered α β A B) (ha : 0 < A) (hb : 0 ≤ B) : β ≤ α := by
  by_contra! h
  have h₁ := sin_order w.left w.right w.width h
  have h₂ := mul_pos (sub_pos.mpr h₁) (add_pos w.sines.2 w.sines.1)
  linarith only [w.balance,mul_nonneg hb w.energy,mul_pos ha h₂]

lemma Centered.adverse_order (w : Centered α β A B) (ha : 0 < A) (hb : B < 0) :
    α ≤ β ∧ β < π/2 := by
  constructor
  · by_contra! h
    have h₁ := sin_order w.right w.left (by linarith only [w.width]) h
    have h₂ := mul_pos (sub_pos.mpr h₁) (add_pos w.sines.1 w.sines.2)
    linarith only [w.balance,mul_nonpos_of_nonpos_of_nonneg hb.le w.energy,mul_pos ha h₂]
  have h := w.pos β (right_mem_Icc.mpr (by linarith only [w.left,w.right]))
  unfold trig at h
  by_contra! hg
  have h₁ : cos β ≤ 0 := by
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hg)
      (show β-π/2 ≤ π by linarith only [w.left,w.width,pi_pos])
    rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one] at hn
    linarith only [hn]
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos ha.le h₁,mul_neg_of_neg_of_pos hb w.sines.2]

end PachSelection.Orthant.Localization
