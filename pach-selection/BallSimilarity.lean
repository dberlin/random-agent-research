module

public import BallCongruence

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Finset Metric
variable {m : ℕ} {v w : Tuple m}

lemma transport (u : V m ≃ₗᵢ[ℝ] V m) (h : ∀ i, u (v i) = w i) :
    simplex v = u ⁻¹' simplex w := by
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨c,hc,?_⟩
    simp only [map_sum,map_smul,h]
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,u.injective ?_⟩
    simpa only [map_sum,map_smul,h] using he

lemma capture_eq (u : V m ≃ₗᵢ[ℝ] V m) (h : ∀ i, u (v i) = w i) (r : ℝ) :
    captured r v = captured r w := by
  have e : closedBall 0 r ∩ simplex v = u ⁻¹' (closedBall 0 r ∩ simplex w) := by
    rw [transport u h,Set.preimage_inter]
    have hb : u ⁻¹' closedBall 0 r = closedBall 0 r := by
      ext x
      simp only [Set.mem_preimage,mem_closedBall,dist_zero_right,u.norm_map]
    rw [hb]
  rw [captured,captured,e,u.measurePreserving.measure_preimage_emb u.toHomeomorph.measurableEmbedding]

lemma similar (hv : Regular v) (hw : Regular w) :
    ∃ (t : ℝ) (u : V m ≃ₗᵢ[ℝ] V m), 0 < t ∧ ∀ i, u (shifted v 0 t i) = w i := by
  obtain ⟨sv,d,hd,ed⟩ := hv
  obtain ⟨sw,b,hb,eb⟩ := hw
  let t := Real.sqrt (b/d)
  have ht : 0 < t := by unfold t; positivity
  have eq (i) : shifted v 0 t i = t • v i := by simp [shifted]
  have center : (∑ i, shifted v 0 t i) = 0 := by simp only [eq,← smul_sum,sv,smul_zero]
  have edges (i j) : dist (shifted v 0 t i) (shifted v 0 t j)^2 = dist (w i) (w j)^2 := by
    by_cases h : i = j
    · simp [h]
    rw [eq,eq,eb i j h,dist_eq_norm,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      ← dist_eq_norm,ed i j h,show t^2 = b/d from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']
  obtain ⟨u,hu⟩ := match_vertices center sw edges
  exact ⟨t,u,ht,hu⟩

lemma equal_size (hm : 0 < m) (hv : Regular v) (hw : Regular w)
    (pos : 0 < volume.real (simplex v)) (he : volume.real (simplex v) = volume.real (simplex w)) :
    ∃ u : V m ≃ₗᵢ[ℝ] V m, ∀ i, u (v i) = w i := by
  obtain ⟨t,u,ht,h⟩ := similar hv hw
  have e : volume.real (simplex (shifted v 0 t)) = volume.real (simplex w) := by
    rw [transport u h,Measure.real,u.measurePreserving.measure_preimage_emb u.toHomeomorph.measurableEmbedding]
    rfl
  rw [shifted_area _ _ ht,← he] at e
  have one := (pow_eq_one_iff_of_nonneg ht.le hm.ne').mp
    (mul_right_cancel₀ pos.ne' (e.trans (one_mul _).symm))
  exact ⟨u,by simpa only [shifted,one,smul_zero,zero_add,one_smul] using h⟩

end PachSelection.BallSection
