module

public import ExteriorCertified

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real

/-- Positive-tail cutoff, radius and field bounds, then the three slopes
for the price, cone weight and absolute auxiliary value. -/
structure RightRow where
  cut : ℝ
  radius : ℝ
  fMin : ℝ
  hMax : ℝ
  hNeg : ℝ
  cMax : ℝ
  bMax : ℝ
  betaMax : ℝ
  priceMin : ℝ
  weightMin : ℝ
  auxMax : ℝ

def rightRow : Strip → RightRow
  | .first => ⟨2,1.415,4,0.85,0.001,0.95,0.85,0.85,1.7,14,1.5⟩
  | .second => ⟨21/8,2,4.95,2.5,0,1.05,0.93,0.75,1.51,21,1.49⟩
  | .third => ⟨13/4,2.45,8,4.5,0,1.4,1.4,0.78,2.8,31,2.1⟩

variable {s : Strip} {K x f β P J p V : ℝ}

private lemma radius_le (hk : K ≤ s.b.hi) : √K ≤ (rightRow s).radius := by
  apply sqrt_le_iff.mpr
  exact ⟨by cases s <;> norm_num [rightRow],hk.trans (by cases s <;> norm_num [Strip.b,rightRow])⟩

/-- Retain the additive one in the weight: in strip II the lower bound
at the cutoff would otherwise fall short of `21*x`. -/
theorem right_bounds (hk : K ≤ s.b.hi) (hx : (rightRow s).cut ≤ x)
    (hf : (rightRow s).fMin*x ≤ f) (hβ : β ≤ (rightRow s).betaMax)
    (hP : f-P ≤ 1.00001 + (rightRow s).hMax + (rightRow s).hNeg*0.83*√K +
      ((rightRow s).cMax+0.00001)*√K*x)
    (hp : f-p ≤ 1.01 + β*√K*(x+0.83))
    (hJ : |J| ≤ (rightRow s).cMax*√K*(0.83+s.b.theta*x) + (rightRow s).bMax + 0.005) :
    (rightRow s).priceMin*x ≤ P ∧ (rightRow s).weightMin*x ≤ 1+s.b.ap*p ∧
      |J| ≤ (rightRow s).auxMax*x := by
  have hx₀ : 0 ≤ x := le_trans (by cases s <;> norm_num [rightRow]) hx
  have hr := radius_le hk
  have hrx := mul_le_mul_of_nonneg_right hr hx₀
  have hb := mul_le_mul_of_nonneg_right hβ (show 0 ≤ √K*(x+0.83) by positivity)
  cases s <;> simp only [rightRow,Strip.b] at hx hf hP hp hJ hr hrx hb ⊢ <;>
    exact ⟨by linarith only [hx,hf,hP,hr,hrx],by linarith only [hx,hf,hp,hr,hrx,hb],
      by linarith only [hx,hJ,hr,hrx]⟩

private lemma square {a b c d u w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d^2 ≤ a*b*c) (hx : 0 ≤ x) (hu : |u| ≤ d*x) (hw : b*x ≤ w) (hP : c*x ≤ P) :
    u^2 ≤ a*w*P := by
  calc
    u^2 = |u|^2 := (sq_abs u).symm
    _ ≤ (d*x)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    _ ≤ a*b*c*x^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = a*(b*x)*(c*x) := by ring
    _ ≤ a*w*P := mul_le_mul (mul_le_mul_of_nonneg_left hw ha) hP (mul_nonneg hc hx)
      (mul_nonneg ha ((mul_nonneg hb hx).trans hw))

/-- The positive-tail part of (C4). Here `V` already includes the retained
factor `angularN / angularM`, and `J` includes subtraction of the exit value. -/
theorem right (hk : K ≤ s.b.hi) (hx : (rightRow s).cut ≤ x)
    (hf : (rightRow s).fMin*x ≤ f) (hβ : β ≤ (rightRow s).betaMax)
    (hP : f-P ≤ 1.00001 + (rightRow s).hMax + (rightRow s).hNeg*0.83*√K +
      ((rightRow s).cMax+0.00001)*√K*x)
    (hp : f-p ≤ 1.01 + β*√K*(x+0.83))
    (hJ : |J| ≤ (rightRow s).cMax*√K*(0.83+s.b.theta*x) + (rightRow s).bMax + 0.005)
    (hV : |V| ≤ √K*x) :
    0 ≤ P ∧ V^2 ≤ s.b.av*(1+s.b.ap*p)*P ∧ J^2 ≤ s.b.aj*(1+s.b.ap*p)*P := by
  obtain ⟨hP',hw,hJ'⟩ := right_bounds hk hx hf hβ hP hp hJ
  have h : 0 ≤ (rightRow s).cut ∧ 0 ≤ (rightRow s).priceMin ∧ 0 ≤ (rightRow s).weightMin ∧
      0 ≤ s.b.av ∧ 0 ≤ s.b.aj ∧
      (rightRow s).radius^2 ≤ s.b.av*(rightRow s).weightMin*(rightRow s).priceMin ∧
      (rightRow s).auxMax^2 ≤ s.b.aj*(rightRow s).weightMin*(rightRow s).priceMin := by
    cases s <;> norm_num [rightRow,Strip.b]
  obtain ⟨hx₀,hc,hb,hav,haj,hv,hj⟩ := h
  have hx' := hx₀.trans hx
  exact ⟨(mul_nonneg hc hx').trans hP',
    square hav hb hc hv hx' (hV.trans (mul_le_mul_of_nonneg_right (radius_le hk) hx')) hw hP',
    square haj hb hc hj hx' hJ' hw hP'⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone
