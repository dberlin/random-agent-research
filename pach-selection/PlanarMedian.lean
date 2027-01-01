module

public import PlanarLaw

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set Filter Topology
variable {μ ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma RegularLaw.strict (H : RegularLaw μ) {A B U : Set Plane} (hab : A ⊆ B)
    (hu : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ B) (hd : Disjoint A U) :
    μ.real A < μ.real B := by
  have he := measureReal_mono (μ := μ) (union_subset hab hsub)
  rw [measureReal_union hd hu.measurableSet] at he
  exact (lt_add_of_pos_right _ (H.positive U hu hne)).trans_le he

lemma RegularLaw.upper_anti (H : RegularLaw μ) (θ : ℝ) : StrictAnti (upper μ θ) := by
  intro a b hab
  have h := height_continuous (f := fun _ : Plane => θ) continuous_const continuous_id
  obtain ⟨t,hat,htb⟩ := exists_between hab
  refine H.strict (U := {x | a < height θ x} ∩ {x | height θ x < b})
    (fun _ hx => hab.le.trans hx) ((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const))
    ⟨point θ t 0,?_,?_⟩ (fun x hx => (show a < height θ x from hx.1).le) (Set.disjoint_left.mpr fun x hx hu =>
      (show height θ x < b from hu.2).not_ge hx)
  · change a < height θ (point θ t 0); rwa [height_base]
  · change height θ (point θ t 0) < b; rwa [height_base]

lemma large_compact {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ K : Set Ω, IsCompact K ∧ c < ρ.real K := by
  have h : ENNReal.ofReal c < ρ univ := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ρ _),ENNReal.toReal_ofReal hc]
    exact hc'.trans_eq (probReal_univ (μ := ρ)).symm
  have hu : MeasurableSet (univ : Set Ω) := MeasurableSet.univ
  obtain ⟨K,_,hk,ht⟩ := hu.exists_lt_isCompact h
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ρ K),ENNReal.toReal_ofReal hc] at ht
  exact ⟨K,hk,ht⟩

lemma small_tail (μ : Measure Plane) [IsProbabilityMeasure μ] (θ : ℝ) {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) : ∃ h : ℝ, upper μ θ h < c := by
  obtain ⟨K,hK,hμ⟩ := large_compact μ (sub_nonneg.mpr hc') (by linarith only [hc])
  have ht : Continuous (height θ) := height_continuous continuous_const continuous_id
  obtain ⟨b,hb⟩ := (hK.image ht).bddAbove
  have hs : {x | b+1 ≤ height θ x} ⊆ Kᶜ := by
    intro x hx hk
    exact (lt_add_one b).not_ge (le_trans hx (hb ⟨x,hk,rfl⟩))
  refine ⟨b+1,(measureReal_mono hs).trans_lt ?_⟩
  rw [probReal_compl_eq_one_sub hK.measurableSet]
  linarith only [hμ]

lemma RegularLaw.quantile (H : RegularLaw μ) (θ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ h, upper μ θ h = c := by
  obtain ⟨r,hr⟩ := small_tail μ θ hc hc'.le
  obtain ⟨l,hl⟩ := small_tail μ (θ+π) (sub_pos.mpr hc') (by linarith only [hc])
  have hh := H.upper_add θ (-l)
  rw [neg_neg] at hh
  have h₁ : c < upper μ θ (-l) := by linarith only [hh,hl]
  have h₂ : -l < r := (H.upper_anti θ).lt_iff_gt.mp (hr.trans h₁)
  have hu : Continuous (upper μ θ) := H.continuous_upper.comp (show Continuous
    (fun t : ℝ => (θ,t)) by fun_prop)
  obtain ⟨h,_,he⟩ := intermediate_value_Icc' h₂.le hu.continuousOn (show c ∈
    Icc (upper μ θ r) (upper μ θ (-l)) from ⟨hr.le,h₁.le⟩)
  exact ⟨h,he⟩

lemma RegularLaw.median (H : RegularLaw μ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ θ, upper μ θ (f θ) = 1/2) ∧ ∀ θ, f (θ+π) = -f θ := by
  choose f hf using fun θ => H.quantile θ (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨f,?_,hf,?_⟩
  · have hc (a : ℝ) : Continuous (fun θ => upper μ θ a) := H.continuous_upper.comp
      (show Continuous (fun θ : ℝ => (θ,a)) by fun_prop)
    refine continuous_iff_continuousAt.mpr fun θ => tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      have hh : 1/2 < upper μ θ a := (hf θ).symm.trans_lt (H.upper_anti θ ha)
      filter_upwards [(isOpen_lt continuous_const (hc a)).mem_nhds hh] with φ hφ
      exact (H.upper_anti φ).lt_iff_gt.mp ((hf φ).trans_lt hφ)
    · intro a ha
      have hh : upper μ θ a < 1/2 := (H.upper_anti θ ha).trans_eq (hf θ)
      filter_upwards [(isOpen_lt (hc a) continuous_const).mem_nhds hh] with φ hφ
      exact (H.upper_anti φ).lt_iff_gt.mp (lt_of_lt_of_eq hφ (hf φ).symm)
  · intro θ
    apply (H.upper_anti (θ+π)).injective
    linarith only [hf θ,hf (θ+π),H.upper_add θ (f θ)]

/-- Simultaneous bisection of the two colors, not the third law. -/
theorem bisector (H : RegularLaw μ) (K : RegularLaw ν) :
    ∃ θ h, upper μ θ h = 1/2 ∧ upper ν θ h = 1/2 := by
  obtain ⟨f,hf,h₁,h₂⟩ := H.median
  obtain ⟨g,hg,h₃,h₄⟩ := K.median
  have he : (f-g) π = -(f-g) 0 := by
    have h := h₂ 0
    have h' := h₄ 0
    rw [zero_add] at h h'
    simp only [Pi.sub_apply,h,h']; ring
  have hz : ∃ θ, (f-g) θ = 0 := by
    rcases le_total ((f-g) 0) 0 with h | h
    · obtain ⟨θ,_,e⟩ := intermediate_value_Icc pi_pos.le (hf.sub hg).continuousOn
        (show (0:ℝ) ∈ Icc ((f-g) 0) ((f-g) π) from ⟨h,by linarith only [he,h]⟩)
      exact ⟨θ,e⟩
    · obtain ⟨θ,_,e⟩ := intermediate_value_Icc' pi_pos.le (hf.sub hg).continuousOn
        (show (0:ℝ) ∈ Icc ((f-g) π) ((f-g) 0) from ⟨by linarith only [he,h],h⟩)
      exact ⟨θ,e⟩
  obtain ⟨θ,hθ⟩ := hz
  have hfg : f θ = g θ := sub_eq_zero.mp hθ
  exact ⟨θ,f θ,h₁ θ,by rw [hfg,h₃]⟩

end PachSelection.OppositeThirds
