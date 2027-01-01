module

public import FaceFGBracket

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Filter Real

abbrev baseLaw := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)

variable (w : Profile)

lemma profile_weighted {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Ioo 0 1)) (hb : ∀ t, 0 ≤ d t ∧ d t ≤ w.val t) :
    Integrable (fun t => d t*g t) baseLaw := by
  have hi : IntegrableOn g (Icc (0:ℝ) 1) volume := hg.continuousOn.integrableOn_compact isCompact_Icc
  apply (hi.mono_set Ioo_subset_Icc_self).bdd_mul (hd.aestronglyMeasurable measurableSet_Ioo) (c := 2)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]
  exact (hb t).2.trans (w.property.1 t).2

lemma lower_int {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    Integrable (fun t => lower w a b t*g t) baseLaw :=
  profile_weighted w hg (lower_cont w a b) (fun t => ⟨lower_nonneg w a b t,min_le_left _ _⟩)

lemma upper_int {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    Integrable (fun t => upper w a b t*g t) baseLaw :=
  profile_weighted w hg (upper_cont w a b) (fun t => ⟨upper_nonneg w a b t,
    sub_le_self _ (lower_nonneg w a b t)⟩)

lemma cap_continuous {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun r => ∫ t, lower w (a r) (b r) t*g t ∂baseLaw := by
  have hi := profile_weighted w hg (profile_inside w) (fun t => ⟨(w.property.1 t).1,le_rfl⟩)
  refine continuous_iff_continuousAt.mpr fun r => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖w.val t*g t‖)
    (.of_forall fun s => (lower_int w hg (a s) (b s)).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun t => ?_) hi.norm ?_
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg (lower_nonneg w _ _ _),Real.norm_of_nonneg (w.property.1 t).1]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  filter_upwards with t
  exact (show Continuous (fun s => lower w (a s) (b s) t*g t) by unfold lower sliceLine; fun_prop).continuousAt

lemma cap_exists {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, (t-c)*g t ≥ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ sliceLine a b c = w.val c/2 ∧
      (∫ t, lower w a b t*g t ∂baseLaw) = integralProfile w g/2 := by
  let A := leftCap w c
  let B := rightCap w c
  have hA : 0 ≤ A := div_nonneg (w.property.1 c).1 (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.2.le))
  have hB : 0 ≤ B := div_nonneg (w.property.1 c).1 (mul_nonneg (by norm_num) hc.1.le)
  have hi := profile_weighted w hg (profile_inside w) (fun t => ⟨(w.property.1 t).1,le_rfl⟩)
  have he : (∫ t, w.val t*g t/2 ∂baseLaw) = integralProfile w g/2 := integral_div _ _
  have h₁ : (∫ t, lower w A 0 t*g t ∂baseLaw) ≤ integralProfile w g/2 := by
    rw [← he]
    refine integral_mono_ae (lower_int w hg A 0) (hi.div_const 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rcases eq_or_ne t c with h|h
    · subst t
      have he' : lower w A 0 c = w.val c/2 := by
        rw [lower_eq w hA le_rfl (Ioo_subset_Icc_self hc),show sliceLine A 0 c = w.val c/2 by
          unfold sliceLine A leftCap; have h₀ := sub_pos.mpr hc.2; field_simp; ring]
        exact min_eq_right (half_le_self (w.property.1 c).1)
      rw [he']; exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    have h₀ : (t-c)*(lower w A 0 t-w.val t/2) ≤ 0 := (cap_bracket w hc ht).1
    linarith only [mul_nonpos_of_nonpos_of_nonneg h₀ (hs t ht)]
  have h₂ : integralProfile w g/2 ≤ ∫ t, lower w 0 B t*g t ∂baseLaw := by
    rw [← he]
    refine integral_mono_ae (hi.div_const 2) (lower_int w hg 0 B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rcases eq_or_ne t c with h|h
    · subst t
      have he' : lower w 0 B c = w.val c/2 := by
        rw [lower_eq w le_rfl hB (Ioo_subset_Icc_self hc),show sliceLine 0 B c = w.val c/2 by
          unfold sliceLine B rightCap; have h₀ := hc.1; field_simp; ring]
        exact min_eq_right (half_le_self (w.property.1 c).1)
      rw [he']; exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    have h₀ : 0 ≤ (t-c)*(lower w 0 B t-w.val t/2) := (cap_bracket w hc ht).2
    linarith only [mul_nonneg h₀ (hs t ht)]
  let F := fun r => ∫ t, lower w ((1-r)*A) (r*B) t*g t ∂baseLaw
  have hF : Continuous F := cap_continuous w hg (by fun_prop) (by fun_prop)
  have he' : integralProfile w g/2 ∈ Icc (F 0) (F 1) := by
    simp only [F,sub_zero,one_mul,zero_mul,sub_self]; exact ⟨h₁,h₂⟩
  obtain ⟨r,hr,hh⟩ := intermediate_value_Icc zero_le_one hF.continuousOn he'
  refine ⟨_,_,mul_nonneg (sub_nonneg.mpr hr.2) hA,mul_nonneg hr.1 hB,?_,hh⟩
  unfold sliceLine A B leftCap rightCap
  have h₀ := sub_pos.mpr hc.2
  have h₃ := hc.1
  field_simp; ring

end PachSelection.Orthant.NeedleSelection
