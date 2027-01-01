module

public import FaceCubicAdverse
public import FaceCutLocalized

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real Set MeasureTheory Needle

lemma sum_short {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume) (u b : ℝ)
    (he : -(∫ x, skew (u*x)*(p x-q x)) ≤ b*((∫ x, p x)+(∫ x, q x))) :
    (∫ x, short b u (-x)*q x)+(∫ x, short b u x*p x) ≤ 0 := by
  have eq (x : ℝ) : short b u (-x)*q x = -b*q x+skew (u*x)*q x := by
    rw [short,mul_neg,skew_odd]; ring
  have ep (x : ℝ) : short b u x*p x = -b*p x-skew (u*x)*p x := by unfold short; ring
  have hs (x : ℝ) : skew (u*x)*(p x-q x) = skew (u*x)*p x-skew (u*x)*q x := mul_sub _ _ _
  simp only [eq,ep]
  simp only [hs] at he
  rw [integral_sub (skew_bounded hp u) (skew_bounded hq u)] at he
  rw [integral_add (hq.const_mul _) (skew_bounded hq u),integral_sub (hp.const_mul _) (skew_bounded hp u),
    integral_const_mul,integral_const_mul]
  linarith only [he]

lemma Centered.cubic {α β A B u b : ℝ} (w : Centered α β A B) (ha : 0 < A) (hb : B < 0)
    (hu : 0 ≤ u) (hbudget : 0.017*u^3 ≤ b) :
    (∫ t in -α..β, trig A B t*short b u (sin t)) ≤ 0 := by
  obtain ⟨hab,hπ⟩ := w.adverse_order ha hb
  obtain ⟨h₁,h₂⟩ := sin_half w.left (hab.trans_lt hπ)
  have h₃ := (sin_half w.right hπ).2
  have h₄ := increasing_sine w.left.le w.right hab w.width
  have h₅ : 0 ≤ -B/A := div_nonneg (neg_nonneg.mpr hb.le) ha.le
  have h₆ : (-B/A)*sin β ≤ √(1-(sin β)^2) := by
    have hp := w.pos β (right_mem_Icc.mpr (by linarith only [w.left,w.right]))
    unfold trig at hp
    rw [sine_root w.right.le hπ,div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith only [hp]
  have h₀ := w.negative_centering ha hb
  have hneg : -(-B/A) = B/A := by ring
  have hh := cubic_adverse h₁ h₄ h₃ h₅ hu h₆ (by rw [hneg]; exact h₀)
  have hm := (support_bounds h₁ h₄ h₃ h₆ (by rw [hneg]; exact h₀)).2
  rw [hneg] at hh hm
  have hp := h₁.trans_le h₄
  have he := hh.trans (mul_le_mul_of_nonneg_right hbudget
    (le_trans (by positivity : 0 ≤ sin β*(1+sin α/sin β)^2/2) hm))
  rw [w.sine_substitution ha hb (short_cont b u)]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (sum_short (density_integrable h₃ (B/A)).1
    (density_integrable h₂ (-B/A)).1 u b he)

end PachSelection.Orthant.Localization
