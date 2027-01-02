module

public import SmallDimensionCount
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! On the two-sphere the normalized Schläfli recursion terminates after
one integration. The price calculation below is independent of the site
count, which supplies the extra integer step only for `K > 4/3`. -/

namespace SphericalCovering
open Real Set Module
noncomputable section

namespace SmallDimensionThree
open ChartGaussian.Moments.Mass

variable {x a : ℝ}

private lemma primitive (hx : 0 < 1+2*x) :
    HasDerivAt (fun t => arcsin (t/(1+t))) (1/((1+x)*√(1+2*x))) x := by
  have hp : 0 < 1+x := by linarith
  have hl : -1 < x/(1+x) := (lt_div_iff₀ hp).mpr (by linarith)
  have hu : x/(1+x) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) hp.ne'
  refine ((Real.hasDerivAt_arcsin hl.ne' hu.ne).comp x h).congr_deriv ?_
  rw [show 1-(x/(1+x))^2 = (1+2*x)/(1+x)^2 by field_simp; ring,
    Real.sqrt_div hx.le,Real.sqrt_sq hp.le]
  field_simp
  ring

private lemma masses (ha : a ∈ Ioo (-1/2:ℝ) 1) (j : Bool) :
    Y 3 j a = (if j then 6 else 1)/8 -
      (if j then 2 else 1)*3/(4*π)*arcsin (a/(1+a)) := by
  have hv : Valid 3 a := by norm_num [Valid,B]; constructor <;> linarith [ha.1,ha.2]
  have hi (x) (hx : x ∈ uIcc 0 a) : 0 < 1+2*x ∧ 0 < 1-x := by
    rcases mem_uIcc.mp hx with ⟨h,g⟩|⟨h,g⟩ <;> constructor <;> linarith [ha.1,ha.2]
  let c : ℝ := (if j then 2 else 1)*3/(4*π)
  have he : ∫ t in (0:ℝ)..a, kernel 1 t*Y 1 j t = c*arcsin (a/(1+a)) := by
    have hi' : IntervalIntegrable (fun t => c*(1/((1+t)*√(1+2*t)))) MeasureTheory.volume 0 a := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      have hp := (hi x hx).1
      have hq : 0 < 1+x := by linarith
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (primitive (hi x hx).1).const_mul c) hi'
    simp only [zero_div,arcsin_zero,mul_zero,sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x hx
    have hp := (hi x hx).1
    have hq : 0 < 1+x := by linarith
    dsimp only
    rw [Y_small le_rfl (hi x hx).2]
    cases j <;> norm_num [kernel,B,c] <;> field_simp
    ring
  rw [Y_integral (n := 1) hv j,he]
  norm_num [c]

private lemma ratio (ha : a ∈ Ioo (-1/2:ℝ) 1) :
    regularPrice 3 (1+2*a) = Y 3 true a / Y 3 false a ∧ 0 < Y 3 false a := by
  have he : (1+2*a-1)/((3:ℕ)-1:ℝ) = a := by norm_num
  have h₁ : 0 < 1+2*a := by linarith [ha.1]
  have h₂ : 1+2*a < (3:ℕ) := by norm_num; linarith [ha.2]
  have hp : 0 < rawMass 3 false a := by
    have h := density_mass_pos (regular_integrable (by decide : 1 < 3) h₁ h₂)
    change 0 < rawMass 3 false ((1+2*a-1)/((3:ℕ)-1:ℝ)) at h
    rwa [he] at h
  have hf : 0 < factor 3 a := by have := sub_pos.mpr ha.2; unfold factor; positivity
  have hb : 0 < B 3 a := by norm_num [B]; exact h₁
  constructor
  · change ((3:ℕ):ℝ)+rawMass 3 true ((1+2*a-1)/((3:ℕ)-1:ℝ)) /
      rawMass 3 false ((1+2*a-1)/((3:ℕ)-1:ℝ)) = _
    rw [he]
    simp only [Y,X,link,Bool.false_eq_true,ite_false,ite_true,add_zero]
    field_simp
    ring
  · simp only [Y,X,link,Bool.false_eq_true,ite_false,add_zero]
    positivity

end SmallDimensionThree

/-- Closed form throughout the positive-definite range, including `K < 1`. -/
theorem regularPrice_three {K : ℝ} (hk : K ∈ Ioo (0:ℝ) 3) :
    regularPrice 3 K = 2+4*π/(π-6*arcsin ((K-1)/(K+1))) := by
  let a := (K-1)/2
  have ha : a ∈ Ioo (-1/2:ℝ) 1 := by unfold a; constructor <;> linarith [hk.1,hk.2]
  have he : 1+2*a = K := by unfold a; ring
  have hf : a/(1+a) = (K-1)/(K+1) := by
    have h : 0 < 1+a := by linarith [ha.1]
    have h' : 0 < K+1 := by linarith [hk.1]
    rw [div_eq_div_iff h.ne' h'.ne']
    unfold a; ring
  obtain ⟨hr,hp⟩ := SmallDimensionThree.ratio ha
  rw [he,SmallDimensionThree.masses ha true,SmallDimensionThree.masses ha false,hf] at hr
  rw [SmallDimensionThree.masses ha false,hf] at hp
  simp only [Bool.false_eq_true,ite_false,ite_true] at hr hp
  have hd : 0 < π-6*arcsin ((K-1)/(K+1)) := by
    field_simp at hp
    linarith only [hp]
  rw [hr,div_eq_iff hp.ne']
  field_simp
  ring

/-- The next integer price level after the first step in dimension three. -/
def threeEightCut : ℝ := (1+sin (π/18))/(1-sin (π/18))

private lemma three_sine_bounds : 21/121 < sin (π/18) ∧ sin (π/18) < 7/40 := by
  have hp : 0 < π/18 := by positivity
  have hu : π/18 < 7/40 := by linarith only [pi_lt_d4]
  have h := (abs_le.mp (Real.abs_sub_sin_le (π/18))).2
  rw [abs_of_pos hp] at h
  refine ⟨?_,(Real.sin_le hp.le).trans_lt hu⟩
  linarith only [h,pi_gt_d4,pow_le_pow_left₀ hp.le hu.le 3]

theorem threeEightCut_bounds : threeEightCut ∈ Ioo (71/50:ℝ) (10/7) := by
  obtain ⟨hl,hu⟩ := three_sine_bounds
  have hp : 0 < 1-sin (π/18) := by linarith
  unfold threeEightCut
  rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem threeEightCut_price : regularPrice 3 threeEightCut = 8 := by
  obtain ⟨hl,hu⟩ := threeEightCut_bounds
  have he : (threeEightCut-1)/(threeEightCut+1) = sin (π/18) := by
    rw [div_eq_iff (by linarith : threeEightCut+1 ≠ 0)]
    have hp : 0 < 1-sin (π/18) := by linarith [three_sine_bounds.2]
    unfold threeEightCut
    field_simp
    ring
  rw [regularPrice_three ⟨by linarith,by linarith⟩,he,
    Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  have hp : 0 < π-6*(π/18) := by linarith [pi_pos]
  rw [show (8:ℝ) = 2+6 by norm_num,add_right_inj,div_eq_iff hp.ne']
  ring

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ}

/-- The site count alone gives at least eight centers strictly above `4/3`.
No assumption on the regular price or its endpoint enters this step. -/
theorem UnitCapCover.eight_sites (hc : UnitCapCover v r) (hd : finrank ℝ E = 3)
    (hr : r ∈ Ioo 0 (π/2)) (hk : 4/3 < capParameter 3 r) : 8 ≤ Fintype.card ι := by
  have h₇ := hc.first_count hd (by decide) hr (by linarith)
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := (hc.site_count hd (by decide) hr).1
  norm_num at h
  have h' : (7:ℝ) < Fintype.card ι := by linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast h')

theorem UnitCapCover.three_second_strict (hc : UnitCapCover v r) (hd : finrank ℝ E = 3)
    (hr : r ∈ Ioo 0 (π/2)) (hk : 4/3 < capParameter 3 r)
    (hu : capParameter 3 r < threeEightCut) :
    regularPrice 3 (capParameter 3 r) < Fintype.card ι := by
  have hi : threeEightCut ∈ Ioo (0:ℝ) (3:ℕ) := by
    obtain ⟨hl,hh⟩ := threeEightCut_bounds
    norm_num; constructor <;> linarith
  have h := regularPrice_strictMonoOn (by decide : 3 ≤ 3)
    (capParameter_bounds (by decide) hr) hi hu
  rw [threeEightCut_price] at h
  exact h.trans_le (by exact_mod_cast hc.eight_sites hd hr hk)

theorem UnitCapCover.three_second_endpoint (hc : UnitCapCover v r) (hd : finrank ℝ E = 3)
    (hr : r ∈ Ioo 0 (π/2)) (he : capParameter 3 r = threeEightCut) :
    regularPrice 3 (capParameter 3 r) ≤ Fintype.card ι ∧
      (regularPrice 3 (capParameter 3 r) = Fintype.card ι ↔ Fintype.card ι = 8) := by
  have h := hc.eight_sites hd hr (by rw [he]; linarith [threeEightCut_bounds.1])
  rw [he,threeEightCut_price]
  refine ⟨by exact_mod_cast h,?_⟩
  rw [eq_comm]
  norm_cast

end
end SphericalCovering
