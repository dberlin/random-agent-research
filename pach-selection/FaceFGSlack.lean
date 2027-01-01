module

public import FaceCutAngular

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real MeasureTheory Set

lemma along_prefix (x y : Plane) (a b r : ℝ) (g : Plane → ℝ) :
    (∫ t in (0:ℝ)..r, along x y a b g t) = r*(∫ t in (0:ℝ)..1, along x (line x y r) a (density a b r) g t) := by
  have he (t : ℝ) : along x y a b g (r*t) = along x (line x y r) a (density a b r) g t := by
    rw [along,along,show line x y (r*t) = line x (line x y r) t by unfold line; module]
    unfold density; ring
  have hh := intervalIntegral.smul_integral_comp_mul_left (along x y a b g) (a := 0) (b := 1) r
  simp only [mul_zero,mul_one,smul_eq_mul,he] at hh
  exact hh.symm

lemma along_continuous (x y : Plane) (a b : ℝ) {g : Plane → ℝ} (hg : Continuous g) :
    Continuous (along x y a b g) := by unfold along line density; fun_prop

lemma slack_of_segments {L : Plane →L[ℝ] ℝ} {c : ℝ} {G : Plane → ℝ} (hg : Continuous G)
    (hatom : ∀ z, 0 ≤ moment L c z → G z ≤ 0)
    (segments : ∀ {p q : Plane}, p ≠ q → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∫ t in (0:ℝ)..1, along p q a b (moment L c) t) = 0 →
      (∫ t in (0:ℝ)..1, along p q a b G t) ≤ 0)
    {x y : Plane} (hne : x ≠ y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (h₁ : ∀ t ∈ Icc (0:ℝ) s, moment L c (line x y t) ≤ 0)
    (h₂ : ∀ t ∈ Icc s (1:ℝ), 0 ≤ moment L c (line x y t))
    (hm : 0 ≤ ∫ t in (0:ℝ)..1, along x y a b (moment L c) t) :
    (∫ t in (0:ℝ)..1, along x y a b G t) ≤ 0 := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ density a b t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)
  let F (r : ℝ) := ∫ t in (0:ℝ)..r, along x y a b (moment L c) t
  have hc : Continuous F := intervalIntegral.continuous_primitive
    (fun p q => (along_continuous x y a b (moment_cont L c)).intervalIntegrable p q) _
  have h₀ : F s ≤ 0 := by
    unfold F
    rw [intervalIntegral.integral_of_le hs.1.le]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hd t ⟨ht.1.le,ht.2.trans hs.2.le⟩) (h₁ _ (Ioc_subset_Icc_self ht))
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hs.2.le hc.continuousOn (show 0 ∈ Icc (F s) (F 1) from ⟨h₀,hm⟩)
  have hp := hs.1.trans_le hr.1
  have hne' : x ≠ line x y r := by
    intro he
    have hz : r • (y-x) = 0 := by
      rw [show r • (y-x) = line x y r-x by unfold line; module,← he,sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hp.ne')).symm
  unfold F at hr'
  rw [along_prefix] at hr'
  have h₃ := segments hne' ha (hd r ⟨hp.le,hr.2⟩) ((mul_eq_zero.mp hr').resolve_left hp.ne')
  have hi (p q : ℝ) := (along_continuous x y a b hg).intervalIntegrable (μ := volume) p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r 1),along_prefix x y a b r]
  apply add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le h₃)
  rw [intervalIntegral.integral_of_le hr.2]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos (hd _ ⟨(hp.trans ht.1).le,ht.2⟩)
    (hatom _ (h₂ t ⟨hr.1.trans ht.1.le,ht.2⟩))

lemma slack_loss (law : AngularNeedles) {L : Plane →L[ℝ] ℝ} {c u : ℝ} (hu : 0 ≤ u)
    {x y : Plane} (hne : x ≠ y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (h₁ : ∀ t ∈ Icc (0:ℝ) s, moment L c (line x y t) ≤ 0)
    (h₂ : ∀ t ∈ Icc s (1:ℝ), 0 ≤ moment L c (line x y t))
    (hm : 0 ≤ ∫ t in (0:ℝ)..1, along x y a b (moment L c) t) :
    (∫ t in (0:ℝ)..1, along x y a b (loss L c u) t) ≤ 0 :=
  slack_of_segments (loss_cont L c u) (atom hu) (segment_loss law hu) hne ha hb hs h₁ h₂ hm

end PachSelection.Orthant.Localization
