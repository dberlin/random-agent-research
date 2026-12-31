module

public import PachPolarRadius

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real Metric MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ} {z z' : V (m+1)} {e : Frame z} {f : Frame z'}
  {L M : Change m} {C D : Cone m}

lemma slice_nonneg (L : Change m) : 0 ≤ sliceMass L := by
  intro t
  change 0 ≤ sliceMass L t
  rw [sliceMass]
  split
  · next ht => exact mul_nonneg (pow_nonneg ht.1.le _) measureReal_nonneg
  · exact le_rfl

lemma shape_bound (L : Change m) : ∃ R : ℝ, 0 ≤ R ∧ simplex (shape L) ⊆ closedBall 0 R := by
  obtain ⟨R,hR⟩ := (shape_compact L).isBounded.subset_closedBall 0
  exact ⟨|R|,abs_nonneg _,hR.trans (closedBall_subset_closedBall (le_abs_self _))⟩

lemma full_slice {R : ℝ} (h : simplex (shape L) ⊆ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hr : R ≤ radius t) :
    sliceMass L t = t^m * volume.real (simplex (shape L)) := by
  rw [sliceMass,ite_eq_left ht,intersect,Set.inter_eq_right.mpr (h.trans (closedBall_subset_closedBall hr))]

theorem angle_positive (h : Chart C e L) : 0 < angle C := by
  obtain ⟨hi,he⟩ := angle_formula h
  rw [he]
  apply div_pos _ (ballKappa_pos (Nat.succ_pos m))
  refine lt_of_le_of_ne (integral_nonneg (slice_nonneg L)) ?_
  intro h₀
  have ha := (integral_eq_zero_iff_of_nonneg (slice_nonneg L) hi).mp h₀.symm
  obtain ⟨R,hr,hs⟩ := shape_bound L
  obtain ⟨t,ht,hR,_,heq⟩ := radius_between hr (lt_add_one R) ha
  change sliceMass L t = 0 at heq
  rw [full_slice hs ht hR.le] at heq
  exact (mul_pos (pow_pos ht.1 m) (shape_positive L)).ne' heq

lemma slice_mono (h : simplex (shape L) ⊆ simplex (shape M)) : sliceMass L ≤ sliceMass M := by
  intro t
  rw [sliceMass,sliceMass]
  split
  · rename_i ht
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1.le _)
    refine measureReal_mono (fun _ hx => ⟨hx.1,h hx.2⟩) ?_
    exact measure_ne_top_of_subset Set.inter_subset_right (shape_compact M).measure_lt_top.ne
  · exact le_rfl

lemma angle_mono (h : Chart C e L) (h' : Chart D f M) (hs : simplex (shape L) ⊆ simplex (shape M)) :
    angle C ≤ angle D := by
  obtain ⟨i,a⟩ := angle_formula h
  obtain ⟨j,b⟩ := angle_formula h'
  rw [a,b]
  exact div_le_div_of_nonneg_right (integral_mono i j (slice_mono hs)) (ballKappa_pos (Nat.succ_pos _)).le

lemma angle_strict (h : Chart C e L) (h' : Chart D f M) (hs : simplex (shape L) ⊆ simplex (shape M))
    (hv : volume.real (simplex (shape L)) < volume.real (simplex (shape M))) : angle C < angle D := by
  refine (angle_mono h h' hs).lt_of_ne ?_
  intro heq
  obtain ⟨i,a⟩ := angle_formula h
  obtain ⟨j,b⟩ := angle_formula h'
  rw [a,b,div_left_inj₀ (ballKappa_pos (Nat.succ_pos m)).ne'] at heq
  have hae := (integral_eq_iff_of_ae_le i j (Eventually.of_forall (slice_mono hs))).mp heq
  obtain ⟨R,hr,hR⟩ := shape_bound M
  obtain ⟨t,ht,ht',_,he⟩ := radius_between hr (lt_add_one R) hae
  rw [full_slice (hs.trans hR) ht ht'.le,full_slice hR ht ht'.le] at he
  exact hv.ne (mul_left_cancel₀ (pow_ne_zero _ ht.1.ne') he)

lemma scale_nested {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≤ s) :
    simplex (shape (scale m r hr)) ⊆ simplex (shape (scale m s hs)) := by
  rw [shape_image,shape_image]
  rintro _ ⟨x,hx,rfl⟩
  have hc : Convex ℝ (model m) := by rw [model,simplex_hull]; exact convex_convexHull _ _
  refine ⟨(r/s) • x,?_,?_⟩
  · have he := hc hx (interior_subset (model_interior m)) (div_pos hr hs).le
      (sub_nonneg.mpr ((div_le_one hs).mpr h)) (by ring)
    simpa only [smul_zero,add_zero] using he
  · rw [scale_apply,scale_apply,smul_smul,mul_div_cancel₀ _ hs.ne']

lemma scale_volume {r : ℝ} (hr : 0 < r) : volume.real (simplex (shape (scale m r hr))) =
    r^m * volume.real (model m) := by rw [shape_volume,scale_det]

end PachSelection.PolarComparison
