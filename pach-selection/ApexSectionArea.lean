module

public import ApexSectionSlice

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection.Pyramid
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile
open scoped RealInnerProductSpace Classical

variable {m : ℕ} (P : Pyramid m)

theorem clipped_compact : IsCompact P.clipped :=
  (actual_compact _ _).inter_left Metric.isClosed_closedBall

theorem clip_subset (t : ℝ) : slice P.e P.clipped (P.height t) ⊆ slice P.e P.total (P.height t) :=
  fun _ h => h.2

theorem apex_slice : slice P.e P.total (P.height 0) = {P.foot} := by
  rw [P.slice_total (Set.left_mem_Icc.mpr zero_le_one)]
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    dsimp only
    rw [face,shifted_sum _ _ _ hc,zero_smul,sub_zero,one_smul,add_zero]
    exact Set.mem_singleton _
  · rintro rfl
    refine ⟨unit 0,unit_mem 0,?_⟩
    dsimp only
    rw [face,shifted_sum _ _ _ (unit_mem _),zero_smul,sub_zero,one_smul,add_zero]

theorem clip_endpoints (hm : 0 < m) (hH : P.H < 2) {t : ℝ} (ht : t ∉ Set.Ioo (0:ℝ) 1) :
    volume.real (slice P.e P.clipped (P.height t)) = 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [Measure.real]
  suffices h : volume (slice P.e P.clipped (P.height t)) = 0 by rw [h,ENNReal.toReal_zero]
  by_cases hi : t ∈ Set.Icc (0:ℝ) 1
  · have ht' : t = 0 ∨ t = 1 := by simp only [Set.mem_Icc] at hi; simp only [Set.mem_Ioo] at ht; grind
    rcases ht' with rfl|rfl
    · exact measure_mono_null ((P.clip_subset 0).trans_eq P.apex_slice) (measure_singleton _)
    · rw [P.slice_clipped hH hi,radius,sub_self,mul_zero,zero_mul,sqrt_zero,Metric.closedBall_zero]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  · exact measure_mono_null ((P.clip_subset t).trans_eq (P.slice_outside hi)) measure_empty

theorem area_function (hm : 0 < m) (t : ℝ) : volume.real (slice P.e P.total (P.height t)) =
    (Set.Icc (0:ℝ) 1).indicator (fun u => u^m * volume.real (simplex P.vertex)) t := by
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem ht]
    rcases ht.1.eq_or_lt with e|p
    · let : NeZero m := ⟨hm.ne'⟩
      subst t
      rw [P.apex_slice,Measure.real,measure_singleton,ENNReal.toReal_zero,zero_pow hm.ne',zero_mul]
    · rw [P.slice_total ht,face,shifted_area _ _ p]
  · rw [Set.indicator_of_notMem ht,P.slice_outside ht,measureReal_empty]

/-- The true transverse volume is obtained by integrating the uncut sections
in the same orthonormal coordinates used below for the ball sections. -/
theorem base_area (hm : 0 < m) : volume.real (simplex P.vertex) =
    |P.M.det| / (P.H * (m.factorial:ℝ)) := by
  let f := fun s => volume.real (slice P.e P.total s)
  have hs : volume.real P.total = ∫ s, f s :=
    (slice_formula P.e P.hz (actual_compact P.p P.M)).2
  have h : (∫ t, f (P.height t)) = P.H⁻¹ * volume.real P.total := by
    let g := fun u : ℝ => f (1-P.H + u)
    change (∫ t : ℝ, g (P.H • t)) = _
    rw [← (measurableEmbedding_const_smul₀ P.hH.ne').integral_map,
      Measure.map_addHaar_smul volume P.hH.ne',integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
      abs_inv,abs_pow,abs_of_pos P.hH,Module.finrank_self,pow_one,smul_eq_mul]
    unfold g
    rw [integral_add_left_eq_self,← hs]
  simp_rw [f,P.area_function hm] at h
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_mul_const,
    integral_pow,one_pow,zero_pow (Nat.succ_ne_zero m),sub_zero,total,actual_volume,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  have p := P.hH
  have q : 0 < (m.factorial:ℝ) := by positivity
  field_simp at h ⊢
  linarith only [h]

theorem face_area (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    volume.real (simplex (P.face t)) = t^m * (|P.M.det| / (P.H * (m.factorial:ℝ))) := by
  rw [face,shifted_area _ _ ht,P.base_area hm]

theorem compare (Q : Pyramid m) (hm : 0 < m) (hH : P.H < 2) (eq : P.H = Q.H)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      volume.real (Metric.closedBall 0 (P.radius t) ∩ simplex (P.face t)) ≤
        volume.real (Metric.closedBall 0 (P.radius t) ∩ simplex (Q.face t))) :
    volume.real P.clipped ≤ volume.real Q.clipped := by
  obtain ⟨hi,he⟩ := slice_formula P.e P.hz P.clipped_compact
  obtain ⟨hi',he'⟩ := slice_formula Q.e Q.hz Q.clipped_compact
  rw [he,he']
  apply integral_mono hi hi'
  intro s
  dsimp only
  let t := (s - (1-P.H))/P.H
  have a : s = P.height t := by rw [height,show P.H*t = s-(1-P.H) from mul_div_cancel₀ _ P.hH.ne',add_sub_cancel]
  have b : P.height t = Q.height t := by rw [height,height,eq]
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · have hi := Set.Ioo_subset_Icc_self ht
    have r : Q.radius t = P.radius t := by rw [radius,radius,eq]
    rw [a,P.slice_clipped hH hi,b,Q.slice_clipped (eq ▸ hH) hi,r]
    exact h t ht
  · rw [a,P.clip_endpoints hm hH ht]
    exact measureReal_nonneg

#check base_area
#check compare
#print axioms base_area
#print axioms compare

end PachSelection.ApexSection.Pyramid
