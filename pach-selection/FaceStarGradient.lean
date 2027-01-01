module

public import FaceStarFrame

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real Disphenoid

variable {M w : ℝ}

lemma tilt_order (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M) :
    let t := w*√((1-M)/((1+M)*(1-w^2)))
    let z := (M-w^2)/(1-w^2)
    0 ≤ t ∧ t ≤ z ∧ z ≤ M := by
  have hp := hw.trans hw'
  have ha : 0 < 1-w := by linarith only [hw',hm]
  have hb : 0 < 1-w^2 := by nlinarith only [ha,hw]
  have hc : 0 < 1+M := by positivity
  have hd : 0 < 1+w := by positivity
  have he : 0 < 1-M := by linarith only [hm]
  have hk : √((1-M)/((1+M)*(1-w^2))) ≤ 1/(1+w) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ (mul_pos hc hb) (pow_pos hd 2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hw') hd.le]
  refine ⟨mul_nonneg hw (sqrt_nonneg _),?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hk hw).trans
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hd hb]
    linarith only [mul_nonneg (sub_nonneg.mpr hw') hd.le]
  rw [div_le_iff₀ hb]
  linarith only [mul_nonneg he.le (sq_nonneg w)]

structure Gradient (P : Model) : Prop where
  a : 0 < P.a
  b : 0 < P.b
  c : 0 < P.c
  first : P.M*(P.b+P.c) < P.a
  second : P.M*(P.a+P.c) < P.b
  third : P.M*(P.a+P.b) < P.c

lemma gradient (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M) : Gradient (model M w) := by
  let t := w*√((1-M)/((1+M)*(1-w^2)))
  let z := (M-w^2)/(1-w^2)
  obtain ⟨h₁,h₂,h₃⟩ := tilt_order hm hw hw'
  have h₄ : arccos z ≤ arccos t := arccos_le_arccos h₂
  have h₅ : arccos t ≤ arccos (-t) := arccos_le_arccos (neg_le_self h₁)
  have h₆ : arccos (-t)+arccos t = π := by rw [arccos_neg]; ring
  have h₇ : M*π < arccos z := by
    have he := (arccos_range (h₁.trans h₂) (h₃.trans hm) (by norm_num) (by norm_num)).1
    change _ ≤ arccos z at he
    norm_num [upperArc] at he
    linarith only [he,mul_le_mul_of_nonneg_right hm pi_pos.le,Real.pi_lt_d4]
  have hp := hw.trans hw'
  have h₈ := (mul_nonneg hp pi_pos.le).trans_lt h₇
  refine ⟨h₈.trans_le (h₄.trans h₅),h₈.trans_le h₄,h₈,?_,?_,?_⟩
  · change M*(arccos t+arccos z) < arccos (-t)
    exact (mul_le_mul_of_nonneg_left (by linarith only [h₆,h₄,h₅] : arccos t+arccos z ≤ π) hp).trans_lt
      (h₇.trans_le (h₄.trans h₅))
  · change M*(arccos (-t)+arccos z) < arccos t
    exact (mul_le_mul_of_nonneg_left (by linarith only [h₆,h₄] : arccos (-t)+arccos z ≤ π) hp).trans_lt
      (h₇.trans_le h₄)
  change M*(arccos (-t)+arccos t) < arccos z
  rwa [h₆]

end PachSelection.Orthant.Star
