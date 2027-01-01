module

public import FaceCutSine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Set Real MeasureTheory Needle

lemma skew_bounded {p : ℝ → ℝ} (hp : Integrable p volume) (u : ℝ) :
    Integrable (fun x => skew (u*x)*p x) volume := by
  have hc : Continuous (fun x => skew (u*x)) := by unfold skew; fun_prop (disch := intros; positivity)
  apply hp.bdd_mul hc.aestronglyMeasurable (c := 1/2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_le]
  have hh := skew_le_half (-(u*x))
  rw [skew_odd] at hh
  exact ⟨by linarith only [hh],skew_le_half _⟩

lemma combined_penalty {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume) (u : ℝ)
    (he : 4/9*((∫ x, p x)+(∫ x, q x)) ≤ 1/2*((∫ x, p x)+(∫ x, q x))+
      ∫ x, skew (u*x)*(p x-q x)) :
    (∫ x, penalty u (-x)*q x)+(∫ x, penalty u x*p x) ≤ 0 := by
  have eq (x : ℝ) : penalty u (-x)*q x = (4/9-1/2)*q x+skew (u*x)*q x := by
    rw [penalty,mul_neg,skew_odd]; ring
  have ep (x : ℝ) : penalty u x*p x = (4/9-1/2)*p x-skew (u*x)*p x := by unfold penalty; ring
  have hs (x : ℝ) : skew (u*x)*(p x-q x) = skew (u*x)*p x-skew (u*x)*q x := mul_sub _ _ _
  simp only [eq,ep]
  simp only [hs] at he
  rw [integral_sub (skew_bounded hp u) (skew_bounded hq u)] at he
  rw [integral_add (hq.const_mul _) (skew_bounded hq u),integral_sub (hp.const_mul _) (skew_bounded hp u),
    integral_const_mul,integral_const_mul]
  linarith only [he]

lemma Centered.adverse {α β A B u : ℝ} (w : Centered α β A B) (ha : 0 < A) (hb : B < 0) (hu : 0 ≤ u) :
    (∫ t in -α..β, trig A B t*penalty u (sin t)) ≤ 0 := by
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
  have hh := Needle.adverse h₁ h₄ h₃ h₅ hu h₆ (by rw [hneg]; exact h₀)
  rw [hneg] at hh
  rw [w.sine_substitution ha hb (penalty_continuous u)]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (combined_penalty (density_integrable h₃ (B/A)).1
    (density_integrable h₂ (-B/A)).1 u hh)

theorem sine_needles : SineNeedles := by
  intro α β A B u h₁ h₂ hw hu hp hm
  have h : Centered α β A B := ⟨h₁,h₂,hw,hp,hm⟩
  rcases h.zero.1.eq_or_lt with ha|ha
  · have hb := h.zero.2 ha.symm
    rw [← ha,hb]; simp [trig]
  rcases lt_or_ge B 0 with hb|hb
  · exact h.adverse ha hb hu
  exact h.favorable ha hb hu

/-- Only the two published geometric principles remain in this implication;
the planar loss is for the actual gnomonic weight and covector. -/
theorem planar_cut (fg : FradeliziGuedon) (bm : PlanarBrunn) {K : Set Plane}
    (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (L : Plane →L[ℝ] ℝ) (c : ℝ) {u : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ ∫ z in K, moment L c z) :
    (∫ z in K, loss L c u z) ≤ 0 :=
  gnomonic_loss fg bm (angular_of_sine sine_needles) hk hv hp L c hu hm

end PachSelection.Orthant.Localization
