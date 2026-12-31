module

public import PachPolarSector

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real Metric MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ} {z z' : V (m+1)} {e : Frame z} {f : Frame z'}
  {L M : Change m} {C D : Cone m}

/-- Radius of the slice in height-one coordinates. -/
def radius (t : ℝ) := √(1-t^2)/t

def intersect (L : Change m) (r : ℝ) := closedBall (0 : V m) r ∩ simplex (shape L)

def sliceMass (L : Change m) (t : ℝ) :=
  if t ∈ Set.Ioo (0:ℝ) 1 then t^m * volume.real (intersect L (radius t)) else 0

lemma radius_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < radius t :=
  div_pos (sqrt_pos_of_pos (by nlinarith [ht.1,ht.2])) ht.1

lemma slice_eq (h : Chart C e L) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    slice e (clipped C) t = t • intersect L (radius t) := by
  have hh : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  have he (x : V m) : plane e t (t • x) ∈ closedBall 0 1 ↔ x ∈ closedBall 0 (radius t) := by
    simp only [mem_closedBall,dist_zero_right,radius,le_div_iff₀ ht.1]
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,plane_norm _ h.unit,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht.1,mul_comm ‖x‖ t,← sq_le_sq₀ (mul_nonneg ht.1.le (norm_nonneg _)) (sqrt_nonneg _),
      sq_sqrt hh]
    constructor <;> intro a <;> linarith only [a]
  change slice e (closedBall 0 1) t ∩ slice e (C : Set (V (m+1))) t = _
  rw [h.slice_positive ht.1]
  ext x
  constructor
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨(he _).mp hx,hy⟩,rfl⟩
  · rintro ⟨y,⟨hy,hv⟩,rfl⟩
    exact ⟨(he _).mpr hy,y,hv,rfl⟩

lemma slice_empty (h : Chart C e L) {t : ℝ} (ht : t < 0 ∨ 1 < t) : slice e (clipped C) t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : plane e t x ∈ clipped C := hx
  have hh := h.nonneg _ hx'.2
  have hu := real_inner_le_norm z (plane e t x)
  rw [plane_inner e h.unit] at hh hu
  rw [h.unit,one_mul] at hu
  have hle := hx'.1
  rw [mem_closedBall,dist_zero_right] at hle
  exact ht.elim hh.not_gt (hu.trans hle).not_gt

lemma slice_ae (h : Chart C e L) : (fun t => volume.real (slice e (clipped C) t)) =ᵐ[volume] sliceMass L := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ)] with t h₀ h₁
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · rw [slice_eq h ht,sliceMass,ite_eq_left ht,Measure.real,Measure.addHaar_smul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),abs_pow,abs_of_pos ht.1,finrank_euclideanSpace_fin]
    rfl
  · have h' : t < 0 ∨ 1 < t := by simp only [Set.mem_Ioo] at ht; grind
    rw [slice_empty h h',sliceMass,ite_eq_right ht,measureReal_empty]

lemma angle_formula (h : Chart C e L) : Integrable (sliceMass L) ∧
    angle C = (∫ t, sliceMass L t)/ballKappa (m+1) := by
  obtain ⟨hi,he⟩ := slice_formula e h.unit h.clipped_compact
  exact ⟨hi.congr (slice_ae h),by rw [angle,he,integral_congr_ae (slice_ae h)]⟩

lemma weak_sections (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) : FejesToth m := by
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h|h
  · subst m; exact interval_comparison
  · exact ft h

lemma slice_le (hm : 0 < m) (ft : 2 ≤ m → FejesToth m)
    (hM : Regular (shape M)) (hv : volume.real (simplex (shape L)) = volume.real (simplex (shape M))) :
    sliceMass L ≤ sliceMass M := by
  intro t
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · rw [sliceMass,sliceMass,ite_eq_left ht,ite_eq_left ht]
    exact mul_le_mul_of_nonneg_left (weak_sections hm ft _ _ _ (radius_pos ht) hM (shape_positive L) hv)
      (pow_nonneg ht.1.le _)
  · simp only [sliceMass,ite_eq_right ht,le_refl]

lemma angle_le (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) (h : Chart C e L) (h' : Chart D f M)
    (hM : Regular (shape M)) (hv : volume.real (simplex (shape L)) = volume.real (simplex (shape M))) :
    angle C ≤ angle D := by
  obtain ⟨i,a⟩ := angle_formula h
  obtain ⟨j,b⟩ := angle_formula h'
  rw [a,b]
  exact div_le_div_of_nonneg_right (integral_mono i j (slice_le hm ft hM hv))
    (ballKappa_pos (Nat.succ_pos _)).le

end PachSelection.PolarComparison
