module

public import FaceCornerGrid

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Real

def coRate (x Z : ℝ) := arccos Z / √(1-x^2)

def coSlope (x X Z Z' : ℝ) :=
  coRate x Z*x*X/(1-x^2) - Z'/(√(1-x^2)*√(1-Z^2))

lemma coRate_deriv {x z : ℝ → ℝ} {s X Z' : ℝ} (hx : HasDerivAt x X s) (hz : HasDerivAt z Z' s)
    (ha : 0 < 1-(x s)^2) (hb : 0 < 1-(z s)^2) :
    HasDerivAt (fun t => coRate (x t) (z t)) (coSlope (x s) X (z s) Z') s := by
  have h₁ : z s ≠ -1 := by intro h; rw [h] at hb; norm_num at hb
  have h₂ : z s ≠ 1 := by intro h; rw [h] at hb; norm_num at hb
  have h₃ := (Real.hasDerivAt_arccos (x := z s) h₁ h₂).comp s hz
  have h₄ := (((hx.pow 2).const_sub 1).sqrt ha.ne')
  have hp := Real.sqrt_pos.mpr ha
  have hq := Real.sqrt_pos.mpr hb
  have hu := h₃.div h₄ hp.ne'
  convert hu using 1
  · rfl
  rw [show coSlope (x s) X (z s) Z' = arccos (z s)/√(1-x s^2)*x s*X/(√(1-x s^2))^2 -
      Z'/(√(1-x s^2)*√(1-z s^2)) by rw [Real.sq_sqrt ha.le]; rfl]
  norm_num [Pi.pow_apply]
  field_simp; ring

def slope (s v : ℝ) :=
  let X := 1+5.16*v
  let Y := 1-5.16*1.735*v
  let x := s*X
  let y := s*Y
  let H := 1-y-2*x^2
  let Z := x*(1+y)/H
  let U := y+2*x*Z
  let Z' := (X*(1+y)+x*Y+Z*(Y+4*x*X))/H
  let U' := Y+2*(X*Z+x*Z')
  2*coSlope x X Z Z' - 1.735*coSlope y Y U U'

lemma chart_deriv {s v : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 0.04) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun t => chart t v) (slope s v) s := by
  let X := 1+5.16*v
  let Y := 1-5.16*1.735*v
  let x := fun t : ℝ => t*X
  let y := fun t : ℝ => t*Y
  let H := fun t : ℝ => 1-y t-2*x t^2
  let Z := fun t : ℝ => x t*(1+y t)/H t
  let U := fun t : ℝ => y t+2*x t*Z t
  let Z' := (X*(1+y s)+x s*Y+Z s*(Y+4*x s*X))/H s
  let U' := Y+2*(X*Z s+x s*Z')
  have ha := mul_nonneg hs.1 hv.1
  have hb := mul_le_of_le_one_right hs.1 hv.2
  have hx : 0 ≤ x s ∧ x s ≤ 0.25 := by unfold x X; constructor <;> linarith only [ha,hb,hs.1,hs.2]
  have hy : -0.32 ≤ y s ∧ y s ≤ 0.04 := by unfold y Y; constructor <;> linarith only [ha,hb,hs.1,hs.2]
  have hh : 0.83 < H s := by unfold H; nlinarith only [hx.1,hx.2,hy.2]
  have hh' : 0 < H s := by linarith only [hh]
  have hz : 0 ≤ Z s ∧ Z s ≤ 0.32 := by
    unfold Z
    refine ⟨div_nonneg (mul_nonneg hx.1 (by linarith only [hy.1])) hh'.le,(div_le_iff₀ hh').mpr ?_⟩
    linarith only [hh,mul_le_mul hx.2 (show 1+y s ≤ 1.04 by linarith only [hy.2])
      (by linarith only [hy.1]) (by norm_num)]
  have hu : -0.32 ≤ U s ∧ U s ≤ 0.2 := by
    unfold U
    constructor <;> linarith only [hy.1,hy.2,mul_nonneg hx.1 hz.1,mul_le_mul hx.2 hz.2 hz.1 (by norm_num)]
  have dx : HasDerivAt x X s := by simpa only [one_mul] using (hasDerivAt_id' s).mul_const X
  have dy : HasDerivAt y Y s := by simpa only [one_mul] using (hasDerivAt_id' s).mul_const Y
  have dH := (dy.const_sub 1).sub ((dx.pow 2).const_mul 2)
  have dZ : HasDerivAt Z Z' s := by
    have h := (dx.mul (dy.const_add 1)).div dH hh'.ne'
    convert h using 1
    change Z' = ((X*(1+y s)+x s*Y)*H s - x s*(1+y s)*(-Y-2*((↑(2:ℕ):ℝ)*x s^(2-1)*X)))/(H s)^2
    have hne : H s ≠ 0 := hh'.ne'
    unfold Z' Z
    rw [div_eq_div_iff hne (pow_ne_zero 2 hne)]
    norm_num
    field_simp [hne]; ring
  have dU : HasDerivAt U U' s := by
    convert dy.add ((dx.const_mul 2).mul dZ) using 1
    unfold U'; ring
  have d₁ := coRate_deriv dx dZ (by nlinarith only [hx.1,hx.2]) (by nlinarith only [hz.1,hz.2])
  have d₂ := coRate_deriv dy dU (by nlinarith only [hy.1,hy.2]) (by nlinarith only [hu.1,hu.2])
  have he := (d₁.const_mul 2).sub (d₂.const_mul 1.735)
  have e : (fun t : ℝ => chart t v) = fun t => 2*coRate (x t) (Z t)-1.735*coRate (y t) (U t) := by
    funext t; dsimp only [chart,coRate,x,y,Z,U,H,X,Y]; ring
  rw [e]; exact he

end PachSelection.Orthant.Disphenoid
