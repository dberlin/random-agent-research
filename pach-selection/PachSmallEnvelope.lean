module

public import PachTriangleVariance

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

def down (x : ℝ) := max 0 (-x)

lemma down_nonneg (x : ℝ) : 0 ≤ down x := le_max_left _ _
lemma down_ge (x : ℝ) : -x ≤ down x := le_max_right _ _

lemma down_sq {x : ℝ} (h : x ≤ 0.051) : x^2 ≤ 0.051^2 + (down x)^2 := by
  rcases le_total x 0 with hx|hx
  · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr hx) (down_ge x) 2]
  · linarith only [pow_le_pow_left₀ hx h 2,sq_nonneg (down x)]

lemma product_side {x y : ℝ} (hx : x ≤ 0.051) (hy : y ≤ 0.051) :
    -(0.051*(down x+down y)) ≤ x*y ∧ x*y ≤ 0.051^2 + down x*down y := by
  have hx₀ := down_nonneg x
  have hy₀ := down_nonneg y
  have h₁ := down_ge x
  have h₂ := down_ge y
  rcases le_total x 0 with h|h <;> rcases le_total y 0 with k|k
  · exact ⟨by nlinarith,by linarith only [mul_le_mul h₁ h₂ (by linarith) hx₀]⟩
  · constructor <;> nlinarith [mul_le_mul h₁ hy k hx₀]
  · constructor <;> nlinarith [mul_le_mul h₂ hx h hy₀]
  · constructor <;> nlinarith [mul_le_mul hx hy k (by norm_num)]

lemma paired_products {x y u v t : ℝ} (hx : x ≤ 0.051) (hy : y ≤ 0.051)
    (hu : u ≤ 0.051) (hv : v ≤ 0.051) (hs : down x+down y+down u+down v ≤ 0.237*t) :
    |x*u+y*v| ≤ 2*0.051^2 + (0.237*t)^2/4 := by
  obtain ⟨h₁,h₂⟩ := product_side hx hu
  obtain ⟨h₃,h₄⟩ := product_side hy hv
  have h₅ := down_nonneg x
  have h₆ := down_nonneg y
  have h₇ := down_nonneg u
  have h₈ := down_nonneg v
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  rw [abs_le]
  constructor
  · linarith only [h₁,h₃,hs,sq_nonneg (0.237*t-2*0.051)]
  · linarith only [h₂,h₄,hsq,sq_nonneg (down x+down y-down u-down v),
      mul_nonneg h₅ h₈,mul_nonneg h₆ h₇]

def smallL (t : ℝ) := 0.007+0.074*t^2
def smallC (t : ℝ) := 0.0069+0.0185*t^2

lemma small_variance {r x y t : ℝ} (hr : |r| ≤ 0.237) (hx : x ≤ 0.051) (hy : y ≤ 0.051)
    (hs : down x+down y ≤ 0.237*t) :
    0 ≤ explained r x y ∧ explained r x y ≤ smallL t := by
  have h := down_nonneg x
  have k := down_nonneg y
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  have h₁ : |r| < 1 := by linarith
  have h₂ : 0 < 1-r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  have h₃ := abs_le.mp hr
  unfold explained
  constructor
  · apply div_nonneg _ h₂.le
    linarith only [mul_nonneg (show 0 ≤ 1+r by linarith [h₃.1]) (sq_nonneg (x+y)),
      mul_nonneg (show 0 ≤ 1-r by linarith [h₃.2]) (sq_nonneg (x-y))]
  · rw [div_le_iff₀ h₂]
    have h₄ : x^2+y^2 ≤ (1-0.237) * smallL t := by
      unfold smallL
      linarith only [down_sq hx,down_sq hy,hsq,mul_nonneg h k,sq_nonneg t]
    have h₅ : 0 ≤ smallL t := by unfold smallL; positivity
    linarith only [mul_nonneg (show 0 ≤ 0.237+r by linarith [h₃.1]) (sq_nonneg (x-y)),
      mul_nonneg (show 0 ≤ 0.237-r by linarith [h₃.2]) (sq_nonneg (x+y)),h₄,
      mul_nonneg (show 0 ≤ 0.237^2-r^2 by nlinarith [h₃.1,h₃.2]) h₅]

lemma small_correction {r x y u v t : ℝ} (hr : |r| ≤ 0.237) (hx : x ≤ 0.051) (hy : y ≤ 0.051)
    (hu : u ≤ 0.051) (hv : v ≤ 0.051) (hs : down x+down y+down u+down v ≤ 0.237*t) :
    |((x+r*y)*u+(y+r*x)*v)/(1-r^2)| ≤ smallC t := by
  have h₁ := paired_products hx hy hu hv hs
  have h₂ := paired_products (t := t) hy hx hu hv (by linarith only [hs])
  have h₃ := mul_le_mul hr h₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₃
  have h₄ : 0 ≤ 0.237^2-r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  have h₅ : 0 < 1-r^2 := by linarith
  rw [abs_div,abs_of_pos h₅,div_le_iff₀ h₅,show (x+r*y)*u+(y+r*x)*v = (x*u+y*v)+r*(y*u+x*v) by ring]
  refine (abs_add_le _ _).trans ?_
  have h₆ : 0 ≤ smallC t := by unfold smallC; positivity
  have h₇ := mul_nonneg h₄ h₆
  unfold smallC at h₇ ⊢
  linarith only [h₁,h₃,h₇,sq_nonneg t]

end PachSelection.Orthant
