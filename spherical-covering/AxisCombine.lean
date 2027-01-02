module

public import ExteriorSlope

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Axis
open Real Slope

/-! Uniform response estimates. Keep 1/n in the two largest terms of the
second derivative: separately maximizing their factors loses the bound 2.4. -/

private lemma third_lower {R b T x E A : ℝ} (hR : 2 ≤ R) (hR' : R ≤ 2.45)
    (ht : 0 ≤ T) (hx : x = b*T) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) (hxb : x ≤ b)
    (hb : R^2-1 ≤ b*R) (hb' : b*R ≤ 1.025*(R^2-1))
    (he : -0.0103 ≤ (1+0.85*x+0.4*x^2)*E)
    (ha : 0.354 ≤ (1+0.613*x+0.224*x^2)*A) :
    0.406 ≤ (R^2-1)*(A+R*T*E) := by
  have hp : 0 < R := by linarith
  have hδ := sub_nonneg.mpr hR
  have h₁ : 0 ≤ R^2-1 := by nlinarith
  have hr : R*T ≤ 4/3*x := by
    rw [hx]
    rw [← mul_assoc (4/3:ℝ)]
    apply mul_le_mul_of_nonneg_right _ ht
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hb,hR]
  have ht' : R*T*E ≥ -0.0066 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+0.85*x+0.4*x^2)
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hp.le ht),hr,sq_nonneg (x-1.54)]
  have hx' : x ≤ 1.5375+1.28125*(R-2) := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [mul_le_mul_of_nonneg_right hxb hp.le,hb',sq_nonneg (R-2)]
  have hd : 1+0.613*x+0.224*x^2 ≤ 2.473+1.84*(R-2) := by
    have he' := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x+1.5375 by positivity)
    linarith only [hx',he',hδ,mul_le_mul_of_nonneg_right hx₁ hδ]
  have hA : 0 < A := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) ha) (by positivity)
  have hA' := ha.trans (mul_le_mul_of_nonneg_right hd hA.le)
  have hv : 0.406 ≤ (R^2-1)*(A-0.0066) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2.473+1.84*(R-2) by positivity)
    linarith only [mul_le_mul_of_nonneg_left hA' h₁,hδ,sq_nonneg (R-2),
      mul_le_mul_of_nonneg_right hR' (sq_nonneg (R-2))]
  exact hv.trans (mul_le_mul_of_nonneg_left (by linarith only [ht']) h₁)

private lemma derivative {R b x r E W F : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/41)
    (hR : 0 ≤ R) (hR' : R ≤ 2.45) (hb : 0 ≤ b) (hb' : b ≤ 2.042*(1+1.025*r))
    (hx : 0 ≤ x) (hx' : x ≤ 2.1) (he : -(0.00017+0.411*r) ≤ E) (he' : E ≤ 0.0002)
    (hw : -0.00035 ≤ W ∧ W ≤ 0.01) (hf : 0 ≤ F ∧ F ≤ 0.2184-0.515*r) :
    |-b*F+R*E+R*x*W| ≤ 0.459 := by
  have h₀ := mul_le_mul hb' hf.2 hf.1 (by positivity)
  have h₁ := mul_le_mul hR' hx' hx (by norm_num)
  rw [abs_le]
  constructor
  · linarith only [h₀,hr',sq_nonneg r,mul_le_mul_of_nonneg_left he hR,
      mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ 0.00017+0.411*r),
      mul_le_mul_of_nonneg_left hw.1 (mul_nonneg hR hx),h₁]
  · linarith only [mul_nonneg hb hf.1,mul_le_mul_of_nonneg_left he' hR,hR',
      mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hR hx),h₁]

set_option maxHeartbeats 1500000 in
lemma combine {s : Strip} {n K R b T x E W F A Z : ℝ} (hs : s.Covers n K)
    (hR : R = √K) (hb : b = n*regularA n K / R) (hT : T ∈ Set.Icc (0:ℝ) 1)
    (hx : x = b*T) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1)
    (he : -(0.00017+0.411/n) ≤ E ∧ E ≤ 0.0002)
    (he' : -0.0103 ≤ (1+0.85*x+0.4*x^2)*E)
    (hw : -0.00035 ≤ W ∧ W ≤ 0.01) (hf : 0 ≤ F ∧ F ≤ 0.2184-0.515/n)
    (ha : 0.354 ≤ (1+0.613*x+0.224*x^2)*A ∧ A ≤ 0.364)
    (hz : 1-1/n-0.0005 ≤ Z ∧ Z ≤ 1.001-0.45/n) :
    let D := A+R*T*E
    let Dp := -b*F+R*E+R*T*b*W
    (row s).md ≤ Z*(1+b*R*D) ∧ |b*E*Z*(1+b*R*D)+Z*b*R*Dp| ≤ (row s).mdd ∧
      |D| ≤ (row s).D ∧ |Dp| ≤ (row s).Dd ∧ |b*R*Z/(1-1/n)*(T/R*E-D)| ≤ (row s).ld ∧
      b*R*Z/(1-1/n)*(T/R*E-D) ≤ 0 := by
  intro D Dp
  have hn := hs.1
  have hk := hs.2.1
  have hupper : K ≤ 6.0025 := hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])
  have hn' : 0 < n := by linarith only [hn]
  have hn₁ : 0 < n-1 := by linarith only [hn]
  have hr : 0 < 1/n := by positivity
  have hr' : 1/n ≤ 1/41 := one_div_le_one_div_of_le (by norm_num) hn
  have hα : 0 < 1-1/n := by linarith only [hr']
  have hsq : R^2 = K := by rw [hR,sq_sqrt (by linarith only [hk])]
  rw [show 0.411/n = 0.411*(1/n) by ring] at he
  rw [show 0.515/n = 0.515*(1/n) by ring] at hf
  rw [show 0.45/n = 0.45*(1/n) by ring] at hz
  have hR₁ : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.mpr hk.le
  have hp : 0 < R := zero_lt_one.trans_le hR₁
  have hR₂ : R ≤ 2.45 := by nlinarith only [hsq,hupper]
  have hpos : 0 < b := by rw [hb,regularA]; exact div_pos (mul_pos hn' (div_pos (sub_pos.mpr hk) hn₁)) hp
  have hid : b*R*(1-1/n) = K-1 := by
    rw [hb,regularA,div_mul_cancel₀ _ hp.ne']
    field_simp
  have hbr : K-1 ≤ b*R := by linarith only [hid,mul_nonneg (mul_pos hpos hp).le hr.le]
  have hbr' : b*R ≤ 1.025*(K-1) := by
    linarith only [hid,mul_le_mul_of_nonneg_left hr' (mul_pos hpos hp).le]
  have hu : b*R ≤ 5.128 := by linarith only [hbr',hupper]
  have hbd : b ≤ 2.042*(1+1.025*(1/n)) := by
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR₂) (show 0 ≤ R+0.408 by positivity)
    have h₁ : b*R ≤ 2.042*R*(1+1.025*(1/n)) := by
      have ht : b*R ≤ 1.025*(2.042*R) := by linarith only [hbr',h,hsq]
      linarith only [mul_le_mul_of_nonneg_right ht hr.le,hid,h,hsq]
    exact le_of_mul_le_mul_right (by linarith only [h₁]) hp
  have hb' : b ≤ 2.094 := by linarith only [hbd,hr']
  have hz₁ : 0.975 ≤ Z := by linarith only [hz.1,hr']
  have hz₂ : Z ≤ 1.001 := by linarith only [hz.2,hr]
  have hz₀ : 0 < Z := by linarith only [hz₁]
  have hzlo : 0.9994*(K-1) ≤ Z*(b*R) := by
    linarith only [hid,mul_le_mul_of_nonneg_right (show 0.9994*(1-1/n) ≤ Z by linarith only [hz.1,hr'])
      (mul_pos hpos hp).le]
  have hzhi : Z*(b*R) ≤ 1.015*(K-1) := by
    linarith only [hid,mul_le_mul_of_nonneg_right
      (show Z ≤ 1.015*(1-1/n) by linarith only [hz.2,hr']) (mul_pos hpos hp).le]
  have hzb : Z*(b*R) ≤ 5.078 := by linarith only [hzhi,hupper]
  have he₀ : |E| ≤ 0.0103 := abs_le.mpr ⟨by linarith only [he.1,hr'],by linarith only [he.2]⟩
  have hA₀ : 0 < A := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) ha.1) (by positivity)
  have hA : 0.108 ≤ A := by
    have h : 1+0.613*x+0.224*x^2 ≤ 3.276 := by nlinarith only [hx₀,hx₁]
    linarith only [ha.1,mul_le_mul_of_nonneg_right h hA₀.le]
  have hRT := mul_le_mul hR₂ hT.2 hT.1 (by norm_num)
  have hRT₀ := mul_nonneg hp.le hT.1
  have hD : 0.08 ≤ D ∧ D ≤ 0.365 := by
    unfold D
    constructor
    · linarith only [hA,hRT,mul_le_mul_of_nonneg_left (abs_le.mp he₀).1 hRT₀]
    · linarith only [ha.2,hRT,mul_le_mul_of_nonneg_left he.2 hRT₀]
  have hD₀ : 0 ≤ D := by linarith only [hD.1]
  have hDa : |D| ≤ 0.365 := by rw [abs_of_nonneg hD₀]; exact hD.2
  have hDp : |Dp| ≤ 0.459 := by
    unfold Dp
    rw [show R*T*b = R*x by rw [hx]; ring]
    exact derivative hr.le hr' hp.le hR₂ hpos.le hbd hx₀ hx₁ (by linarith only [he.1])
      he.2 hw ⟨hf.1,by linarith only [hf.2]⟩
  have hsum : |b*E*Z*(1+b*R*D)| ≤ 0.063 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hpos,abs_of_pos hz₀,
      abs_of_nonneg (show 0 ≤ 1+b*R*D by positivity)]
    have h₁ := mul_le_mul (mul_le_mul hb' he₀ (abs_nonneg E) (by norm_num)) hz₂ hz₀.le (by norm_num)
    have h₂ := mul_le_mul hu hD.2 hD₀ (by norm_num)
    apply (mul_le_mul h₁ (add_le_add (le_refl 1) h₂) (by positivity) (by norm_num)).trans
    norm_num
  have h₃ : |Z*b*R*Dp| ≤ 5.078*0.459 := by
    rw [mul_assoc Z b R,abs_mul,abs_of_pos (by positivity : 0 < Z*(b*R))]
    exact mul_le_mul hzb hDp (abs_nonneg _) (by norm_num)
  have htr : 0 ≤ T/R := div_nonneg hT.1 hp.le
  have htr' : T/R ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hT.2,hR₁])
  have hte : |T/R*E| ≤ 0.0103 := by
    rw [abs_mul,abs_of_nonneg htr]
    exact (mul_le_of_le_one_left (abs_nonneg E) htr').trans he₀
  have hcol : T/R*E-D ≤ 0 := by linarith only [hD.1,(abs_le.mp hte).2]
  have hc : |T/R*E-D| ≤ 0.376 := (abs_sub _ _).trans (by linarith only [hDa,hte])
  have hfrac : 0 ≤ b*R*Z/(1-1/n) := by positivity
  have hf' : b*R*Z/(1-1/n) ≤ 5.21 := (div_le_iff₀ hα).mpr (by linarith only [hr',hzb])
  have hmd : 0.975 ≤ Z*(1+b*R*D) := by linarith only [hz₁,mul_nonneg (mul_pos hz₀ (mul_pos hpos hp)).le hD₀]
  refine ⟨?_,(abs_add_le _ _).trans ?_,hDa.trans ?_,hDp.trans ?_,?_,mul_nonpos_of_nonneg_of_nonpos hfrac hcol⟩
  · cases s with
    | first | second => norm_num [row]; linarith only [hmd]
    | third =>
      have hl : 4 ≤ K := hs.2.2.1
      have h₂ : 2 ≤ R := by nlinarith only [hl,hsq,hp]
      have h₄ : 0.406 ≤ (K-1)*D := by
        rw [← hsq]
        exact third_lower h₂ hR₂ hT.1 hx hx₀ hx₁ (hx.le.trans (mul_le_of_le_one_right hpos.le hT.2))
          (by rwa [hsq]) (by rwa [hsq]) he' ha.1
      norm_num [row]
      linarith only [hz₁,h₄,mul_le_mul_of_nonneg_right hzlo hD₀]
  · cases s with
    | first =>
      have ht : K ≤ (1415/1000)^2 := hs.2.2.2
      have hl : Z*(b*R) ≤ 1.02 := by linarith only [hzhi,ht]
      have hu' : |Z*b*R*Dp| ≤ 1.02*0.459 := by
        rw [mul_assoc Z b R,abs_mul,abs_of_pos (by positivity : 0 < Z*(b*R))]
        exact mul_le_mul hl hDp (abs_nonneg _) (by norm_num)
      change _ ≤ (1.6:ℝ)
      linarith only [hsum,hu']
    | second | third =>
      exact (add_le_add hsum h₃).trans (by norm_num [row])
  · cases s <;> norm_num [row]
  · cases s <;> norm_num [row]
  · rw [abs_mul,abs_of_nonneg hfrac]
    cases s with
    | first =>
      have ht : K ≤ (1415/1000)^2 := hs.2.2.2
      have hl : b*R*Z/(1-1/n) ≤ 1.05 := (div_le_iff₀ hα).mpr (by linarith only [hzhi,ht,hr'])
      exact (mul_le_mul hl hc (abs_nonneg _) (by norm_num)).trans (by norm_num [row])
    | second | third => exact (mul_le_mul hf' hc (abs_nonneg _) (by norm_num)).trans (by norm_num [row])

end SphericalCovering.AngularLoss.Exterior.Axis
