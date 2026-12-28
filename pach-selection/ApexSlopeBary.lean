module

public import ApexSlopeSupport
import all PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope.Bary
open MeasureTheory Real Set Finset
open scoped ENNReal RealInnerProductSpace

/-- Omit coordinate zero, thus using ordinary product Lebesgue measure in
`m` independent coordinates for the `m+1` vertices of the transverse base. -/
abbrev Chart (m : ℕ) := Fin m → ℝ

def body (m : ℕ) (r : ℝ) : Set (Chart m) := {u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ r}

def uniform (m : ℕ) : Measure (Chart m) :=
  (volume (body m 1))⁻¹ • volume.restrict (body m 1)

variable {m : ℕ}

private theorem compact (m : ℕ) (r : ℝ) : IsCompact (body m r) := coeffBody_compact m r

private theorem volume_pos (m : ℕ) : volume (body m 1) ≠ 0 := by
  have h : 0 < volume.real (body m 1) := (coeff_simplex_volume m).symm ▸ (by positivity :
    0 < 1/(m.factorial:ℝ))
  intro e
  simp [Measure.real,e] at h

instance (m : ℕ) : IsProbabilityMeasure (uniform m) where
  measure_univ := by
    rw [uniform,smul_apply,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel (volume_pos _) (compact _ _).measure_lt_top.ne]

theorem uniform_ae (m : ℕ) : ∀ᵐ u ∂uniform m, u ∈ body m 1 := by
  unfold uniform
  exact (ae_restrict_mem (compact m 1).measurableSet).filter_mono
    (Measure.ae_smul_measure_le _)

theorem uniform_real {A : Set (Chart m)} (ha : MeasurableSet A) :
    (uniform m).real A = (m.factorial:ℝ) * volume.real (A ∩ body m 1) := by
  have hv : volume.real (body m 1) = 1/(m.factorial:ℝ) := coeff_simplex_volume m
  unfold Measure.real at hv ⊢
  rw [uniform,smul_apply,Measure.restrict_apply ha,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,hv,one_div,inv_inv]

def coeff (u : Chart m) : Fin (m+1) → ℝ := Fin.cons (1 - ∑ j, u j) u

theorem coeff_sum (u : Chart m) : ∑ i, coeff u i = 1 := by
  simp [coeff,Fin.sum_univ_succ]

theorem coeff_nonneg {u : Chart m} (hu : u ∈ body m 1) (i : Fin (m+1)) : 0 ≤ coeff u i := by
  cases i using Fin.cases with
  | zero => simpa [coeff] using sub_nonneg.mpr hu.2
  | succ i => simpa [coeff] using hu.1 i

theorem coeff_mem {u : Chart m} (hu : u ∈ body m 1) (i : Fin (m+1)) : coeff u i ∈ Icc (0:ℝ) 1 :=
  ⟨coeff_nonneg hu i,(single_le_sum (f := coeff u) (fun j _ => coeff_nonneg hu j)
    (mem_univ i)).trans_eq (coeff_sum u)⟩

/-- The chart covers exactly the barycentric simplex, including its boundary. -/
theorem image_coeff (m : ℕ) : coeff '' body m 1 =
    {v : Fin (m+1) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨coeff_nonneg hu,coeff_sum _⟩
  · rintro ⟨hv,hs⟩
    rw [Fin.sum_univ_succ] at hs
    have h0 := hv 0
    refine ⟨fun j => v j.succ,⟨fun j => hv _,by linarith⟩,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp only [coeff,Fin.cons_zero]; linarith
    | succ j => simp [coeff]

theorem coeff_cont (i : Fin (m+1)) : Continuous (fun u : Chart m => coeff u i) := by
  cases i using Fin.cases <;> simp only [coeff,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

def clip (x : ℝ) : Radius := ⟨max 0 (min 1 x),le_max_left _ _,
  max_le zero_le_one (min_le_left ..)⟩

private theorem clip_cont : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clip_val {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : (clip x).val = x := by
  simp only [clip,min_eq_right h.2,max_eq_right h.1]

/-- A total measurable coordinate with the prescribed values on the body. -/
def coordinate (i : Fin (m+1)) (u : Chart m) := clip (coeff u i)

theorem coordinate_cont (i : Fin (m+1)) : Continuous (coordinate i) :=
  clip_cont.comp (coeff_cont i)

theorem coordinate_eq {u : Chart m} (hu : u ∈ body m 1) (i : Fin (m+1)) :
    (coordinate i u).val = coeff u i := clip_val (coeff_mem hu i)

private theorem cap_chart (i : Fin (m+1)) {t : ℝ} (ht : 0 ≤ t) :
    {u | t ≤ (coordinate i u).val} ∩ body m 1 =
      (fun u => u + (fun j : Fin m => if j.succ = i then -t else 0)) ⁻¹' body m (1-t) := by
  ext u
  change (t ≤ (coordinate i u).val ∧ u ∈ body m 1) ↔ _
  have left : (t ≤ (coordinate i u).val ∧ u ∈ body m 1) ↔ t ≤ coeff u i ∧ u ∈ body m 1 := by
    exact ⟨fun ⟨h,l⟩ => ⟨by rwa [← coordinate_eq l],l⟩,fun ⟨h,l⟩ => ⟨by rwa [coordinate_eq l],l⟩⟩
  rw [left]
  cases i using Fin.cases with
  | zero =>
    simp only [coeff,Fin.cons_zero,Set.mem_preimage,body,Set.mem_ofPred_eq,Pi.add_apply,
      Fin.succ_ne_zero,ite_false,add_zero]
    constructor
    · rintro ⟨h,a,_⟩; exact ⟨a,by linarith⟩
    · rintro ⟨a,h⟩; exact ⟨by linarith,a,by linarith⟩
  | succ i =>
    simp only [coeff,Fin.cons_succ,Set.mem_preimage,body,Set.mem_ofPred_eq,Pi.add_apply,
      Fin.succ_inj,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    constructor
    · rintro ⟨h,a,l⟩
      refine ⟨fun j => ?_,by linarith⟩
      by_cases e : j = i
      · subst j; simp only [ite_true]; linarith
      · simpa [e] using a j
    · rintro ⟨a,l⟩
      have hi := a i
      simp only [ite_true] at hi
      refine ⟨by linarith,fun j => ?_,by linarith⟩
      by_cases e : j = i
      · subst j; linarith
      · simpa [e] using a j

/-- Uniform barycentric cap law, including the omitted coordinate and `t=1`. -/
theorem cap (i : Fin (m+1)) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    (uniform m).real {u | t ≤ (coordinate i u).val} = (1-t)^m := by
  have h : MeasurableSet {u | t ≤ (coordinate i u).val} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp (coordinate_cont i).measurable)
  rw [uniform_real h,cap_chart i ht.1.le]
  have he : volume.real (body m (1-t)) = (1-t)^m / (m.factorial:ℝ) :=
    coeff_simplex_volume_scaled m _ (sub_nonneg.mpr ht.2)
  unfold Measure.real at he ⊢
  rw [measure_preimage_add_right,he,mul_div_cancel₀ _ (by positivity)]

/-- Explicit vertex vectors in the sum-zero hyperplane of `ℝ^(m+1)`. -/
def scale (m : ℕ) := √(((m:ℝ)+1)/(m+2))

def vertex (i : Fin (m+1)) : Point (m+1) := WithLp.toLp 2 fun j =>
  scale m * ((if i = j then 1 else 0) - 1/((m:ℝ)+1))

theorem vertex_centered (i : Fin (m+1)) : ∑ j, vertex i j = 0 := by
  simp only [vertex,WithLp.ofLp_toLp,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_succ]
  field_simp
  ring

/-- Gram matrix: diagonal `m/(m+2)` and off-diagonal `-1/(m+2)`. -/
theorem vertex_gram (i j : Fin (m+1)) : ⟪vertex i,vertex j⟫ =
    (if i = j then (m:ℝ) else -1)/(m+2) := by
  have e : ⟪vertex i,vertex j⟫ = ∑ l, vertex j l * vertex i l := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  rw [e]
  have p (l : Fin (m+1)) : vertex j l * vertex i l =
      (if j = l then scale m * vertex i l else 0) - scale m / ((m:ℝ)+1) * vertex i l := by
    change scale m * ((if j = l then 1 else 0) - 1/((m:ℝ)+1)) * vertex i l = _
    split <;> ring
  simp only [p,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum,vertex_centered,mul_zero,sub_zero]
  change scale m * (scale m * ((if i = j then 1 else 0) - 1/((m:ℝ)+1))) = _
  rw [← mul_assoc,← sq,show scale m ^ 2 = ((m:ℝ)+1)/(m+2) from sq_sqrt (by positivity)]
  split <;> field_simp <;> ring

def point (u : Chart m) : Point (m+1) := ∑ i, coeff u i • vertex i

theorem point_apply (u : Chart m) (j : Fin (m+1)) :
    point u j = scale m * (coeff u j - 1/((m:ℝ)+1)) := by
  let e : Point (m+1) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have v (i : Fin (m+1)) : e (vertex i) =
      scale m * ((if i = j then 1 else 0) - 1/((m:ℝ)+1)) := rfl
  change e (∑ i, coeff u i • vertex i) = _
  simp only [map_sum,map_smul,v,smul_eq_mul]
  calc
    _ = scale m * ∑ i, (if i = j then coeff u i else 0) -
        scale m / ((m:ℝ)+1) * ∑ i, coeff u i := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by simp [coeff_sum]; ring

theorem point_injective (m : ℕ) : Function.Injective (point (m := m)) := by
  intro u v e
  have h : 0 < scale m := by unfold scale; positivity
  funext i
  have eq := congrArg (fun w : Point (m+1) => w i.succ) e
  simp only [point_apply,coeff,Fin.cons_succ] at eq
  exact sub_left_inj.mp (mul_left_cancel₀ h.ne' eq)

theorem point_centered (u : Chart m) : ∑ j, point u j = 0 := by
  simp only [point_apply,← Finset.mul_sum,Finset.sum_sub_distrib,coeff_sum,
    Finset.sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul]
  field_simp
  ring

theorem norm_sq (u : Chart m) : ‖point u‖^2 =
    (((m:ℝ)+1) * ∑ i, (coeff u i)^2 - 1) / (m+2) := by
  have e : scale m ^ 2 = ((m:ℝ)+1)/(m+2) := sq_sqrt (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [point_apply,Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum,e]
  have he (i) : (coeff u i - 1/((m:ℝ)+1))^2 = (coeff u i)^2 -
      (2/((m:ℝ)+1))*coeff u i + (1/((m:ℝ)+1))^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,coeff_sum,
    Finset.sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul]
  field_simp
  ring

theorem point_cont : Continuous (point (m := m)) :=
  continuous_finsetSum _ fun i _ => (coeff_cont i).smul continuous_const

theorem norm_bound {u : Chart m} (hu : u ∈ body m 1) : ‖point u‖^2 ≤ m / ((m:ℝ)+2) := by
  have h : ∑ i, coeff u i ^ 2 ≤ 1 := by
    rw [← coeff_sum u]
    apply sum_le_sum
    intro i _
    have t := coeff_mem hu i
    nlinarith [t.1,t.2]
  rw [norm_sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)+1)]

def radius (u : Chart m) := clip (‖point u‖^2)

theorem radius_cont : Continuous (radius (m := m)) := clip_cont.comp (point_cont.norm.pow 2)

theorem radius_eq {u : Chart m} (hu : u ∈ body m 1) :
    (radius u).val = ‖point u‖^2 := by
  refine clip_val ⟨sq_nonneg _,(norm_bound hu).trans ?_⟩
  rw [div_le_one (by positivity)]
  linarith

theorem radius_ae (m : ℕ) : ∀ᵐ u ∂uniform m,
    (radius u).val = ((↑(m+1 : ℕ) : ℝ) * ∑ i, (coordinate i u).val^2 - 1) / (↑(m+1 : ℕ) + (1:ℝ)) := by
  filter_upwards [uniform_ae m] with u hu
  simp only [radius_eq hu,norm_sq,coordinate_eq hu,Nat.cast_succ]
  ring

def law (m : ℕ) := (uniform m).map radius

instance (m : ℕ) : IsProbabilityMeasure (law m) := ⟨by
  rw [law,Measure.map_apply radius_cont.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem law_mean (hm : 0 < m) : (∫ b, b.val ∂law m) = mean (m+1) :=
  coordinate_mean (by omega : 2 ≤ m+1) coordinate (fun i => (coordinate_cont i).measurable)
    (cap (m := m)) radius radius_cont.measurable (radius_ae m)

theorem apex_of_regular_law (hm : 0 < m) (hc : RayConcavity (m+1) (law m))
    (hs : SectionComparison (m+1) (law m)) (x : Vertices (m+1)) (p : Point (m+1))
    (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa (m+1) * regularSolidAngle (m+1) ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ = ballKappa (m+1) * regularSolidAngle (m+1) ↔
        p = 0 ∧ ApexRegular x) :=
  apex_of_caps (by omega : 2 ≤ m+1) coordinate (fun i => (coordinate_cont i).measurable)
    (cap (m := m)) radius radius_cont.measurable (radius_ae m) hc hs x p hx

#check image_coeff
#check vertex_gram
#check point_injective
#print axioms image_coeff
#print axioms vertex_gram
#print axioms point_injective
#check cap
#check norm_sq
#check radius_ae
#check law_mean
#check apex_of_regular_law
#print axioms cap
#print axioms norm_sq
#print axioms radius_ae
#print axioms law_mean
#print axioms apex_of_regular_law

end PachSelection.ApexSlope.Bary
