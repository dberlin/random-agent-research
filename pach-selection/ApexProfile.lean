module

public import ApexProfileRadial
import all PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.ApexProfile
open MeasureTheory Real Set Finset ApexSlope ApexSlope.Bary Matrix

variable {m k : ℕ} {X Y : ℝ}

def transverse (u : Chart k) := ((k:ℝ)*(∑ i, u i^2) - (∑ i, u i)^2)/(k+1)

def stretch (m : ℕ) (X Y : ℝ) := exp (2*(X-Y)/(m:ℝ))

def form (X Y : ℝ) (u : Chart (m+1)) :=
  (1-exp Y + exp Y * (∑ i, u i))^2 + stretch m X Y * transverse u

/-- Intersection in coefficient space of the reference pyramid and the
unit ball. The full pyramid has coefficients `u ≥ 0`, `sum u ≤ 1`. -/
def sectionBody (m : ℕ) (X Y : ℝ) :=
  body (m+1) 1 ∩ {u | form X Y u ≤ 1}

theorem section_compact (m : ℕ) (X Y : ℝ) : IsCompact (sectionBody m X Y) := by
  have hc : Continuous (fun u : Chart (m+1) => form X Y u) := by
    unfold form transverse
    fun_prop
  exact (coeffBody_compact (m+1) 1).inter_right (isClosed_le hc continuous_const)

theorem transverse_nonneg (u : Chart k) : 0 ≤ transverse u := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) u
  simp only [one_mul,one_pow,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

private theorem exit_iff {H G : ℝ} (hh : 0 < H) (hh' : H < 2) (hg : 0 < G) (b : Radius)
    {t : ℝ} (ht : 0 < t) : (1-H+H*t)^2 + G*t^2*b.val ≤ 1 ↔ t ≤ root H G b := by
  let L := root H G b
  obtain ⟨hl,_,eq⟩ := root_spec hh hh' hg b
  let c := H^2 + G*b.val
  have hc : 0 < c := by unfold c; have := b.property.1; positivity
  have h : 0 < c*L + 2*H*(1-H) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ L from hl.le)
    have e : (c*L + 2*H*(1-H))*L = H*(2-H) := by
      unfold c L
      linear_combination eq
    rw [mul_comm,e]
    exact mul_pos hh (sub_pos.mpr hh')
  have a : 0 < c*t + (c*L + 2*H*(1-H)) := add_pos (mul_pos hc ht) h
  have f : (1-H+H*t)^2 + G*t^2*b.val - 1 = (t-L)*(c*t+(c*L + 2*H*(1-H))) := by
    unfold c L
    linear_combination eq
  rw [← sub_nonpos,f]
  exact ⟨fun h => by
    by_contra! e
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr e) a),
    fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) a.le⟩

private theorem transverse_ray {u : Chart m} (hu : u ∈ body m 1) (t : ℝ) :
    transverse (t • coeff u) = t^2 * (radius u).val := by
  rw [radius_eq hu,norm_sq]
  simp only [transverse,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,coeff_sum,Nat.cast_succ]
  ring

theorem ray_mem (hy : exp Y < 2) {u : Chart m} (hu : u ∈ body m 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    t • coeff u ∈ sectionBody m X Y ↔ t ≤ root (exp Y) (stretch m X Y) (radius u) := by
  have e : ∑ j, (t • coeff u) j = t := by simp [← Finset.mul_sum,coeff_sum]
  have sub : t • coeff u ∈ body (m+1) 1 :=
    ⟨fun i => mul_nonneg ht.1.le (coeff_nonneg hu i),e.trans_le ht.2⟩
  rw [sectionBody,Set.mem_inter_iff,and_iff_right sub,Set.mem_ofPred_eq,form,e,
    transverse_ray hu,← mul_assoc]
  exact exit_iff (exp_pos _) hy (show 0 < stretch m X Y from exp_pos _) _ ht.1

theorem coefficient_volume (m : ℕ) (X Y : ℝ) (hy : exp Y < 2) :
    volume.real (sectionBody m X Y) = (∫ b, ray (m+1) X Y b ∂law m) / ((m+1).factorial:ℝ) := by
  let L := fun u : Chart m => root (exp Y) (stretch m X Y) (radius u)
  have h (u : Chart m) (_ : u ∈ body m 1) : L u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hp,hl,_⟩ := root_spec (exp_pos _) hy (show 0 < stretch m X Y from exp_pos _) (radius u)
    exact ⟨hp.le,hl⟩
  rw [radial_volume (section_compact m X Y) (fun _ hu => hu.1) L h
    (fun _ hu _ ht => ray_mem hy hu ht),law,integral_map radius_cont.measurable.aemeasurable]
  · simp only [ray,L,stretch,Nat.cast_succ,add_sub_cancel_right]
  · exact (show Measurable (ray (m+1) X Y) by unfold ray root den rad; fun_prop).aestronglyMeasurable

theorem form_zero (u : Chart (m+1)) : form 0 0 u =
    (∑ i, scale m * u i)^2 + ∑ i, (scale m * u i)^2 := by
  have h : scale m ^ 2 = ((m:ℝ)+1)/(m+2) := sq_sqrt (by positivity)
  simp only [form,stretch,transverse,exp_zero,mul_zero,zero_div,sub_self,zero_add,
    one_mul,← Finset.mul_sum,mul_pow,h,Nat.cast_succ]
  rw [show (m:ℝ)+1+1 = m+2 by ring]
  field_simp
  ring

private theorem sum_le (X Y : ℝ) (u : Chart (m+1)) (hu : form X Y u ≤ 1) : ∑ i, u i ≤ 1 := by
  by_contra! h
  have gt : 1 < 1-exp Y + exp Y * (∑ i, u i) := by
    nlinarith [mul_pos (exp_pos Y) (sub_pos.mpr h)]
  unfold form at hu
  have ht := mul_nonneg (show 0 ≤ stretch m X Y from (exp_pos _).le) (transverse_nonneg u)
  nlinarith

theorem section_iff (X Y : ℝ) (u : Chart (m+1)) :
    u ∈ sectionBody m X Y ↔ (∀ j, 0 ≤ u j) ∧ form X Y u ≤ 1 :=
  ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sum_le X Y u h.2⟩,h.2⟩⟩

/-- Absolute determinant at the reference point. -/
def referenceJac (m : ℕ) := √((m:ℝ)+2) * scale m^(m+1)

theorem basepoint (m : ℕ) : referenceJac m * volume.real (sectionBody m 0 0) =
    ballKappa (m+1) * regularSolidAngle (m+1) := by
  let L := (diagonal fun _ : Fin (m+1) => scale m).toLin'
  have hp : 0 < scale m := by unfold scale; positivity
  have act (u : Chart (m+1)) (i) : L u i = scale m * u i := by simp [L,toLin'_apply,mulVec_diagonal]
  have he (u : Chart (m+1)) : u ∈ sectionBody m 0 0 ↔ L u ∈ regularAngleBody (m+1) := by
    simp only [section_iff,form_zero,regularAngleBody,Set.mem_ofPred_eq,act,mul_nonneg_iff_of_pos_left hp]
  have image : L '' sectionBody m 0 0 = regularAngleBody (m+1) := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩; exact (he u).mp hu
    · intro hv
      have e : L (fun i => v i / scale m) = v := funext fun i => by rw [act,mul_div_cancel₀ _ hp.ne']
      exact ⟨_,(he _).mpr (e.symm ▸ hv),e⟩
  have hv : volume.real (regularAngleBody (m+1)) = scale m^(m+1)*volume.real (sectionBody m 0 0) := by
    unfold Measure.real
    rw [← image,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),show LinearMap.det L = scale m^(m+1) by
        unfold L; rw [LinearMap.det_toLin',det_diagonal,prod_const,card_univ,Fintype.card_fin],
      abs_of_pos (pow_pos hp _)]
  rw [regularSolidAngle,mul_div_cancel₀ _ (ballKappa_pos (Nat.succ_pos m)).ne',hv,
    referenceJac,Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring,mul_assoc]

theorem volume_profile (m : ℕ) (X Y : ℝ) (hy : exp Y < 2) :
    referenceJac m * exp X * volume.real (sectionBody m X Y) =
      ballKappa (m+1) * regularSolidAngle (m+1) * profile (m+1) (law m) X Y := by
  have hz : ray (m+1) 0 0 = weight (m+1) := by funext b; simp [ray,weight,root_zero]
  rw [← basepoint,coefficient_volume _ _ _ hy,coefficient_volume m 0 0 (by norm_num),hz,profile]
  have h := (mass_pos (m+1) (law m)).ne'
  unfold mass at h ⊢
  field_simp

#check coefficient_volume
#check basepoint
#check volume_profile
#print axioms coefficient_volume
#print axioms basepoint
#print axioms volume_profile

end PachSelection.ApexProfile
