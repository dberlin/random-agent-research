module

public import ApexGapJacobian

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile
open scoped Classical

variable {m k : ℕ}

def reorder (σ : Equiv.Perm (Fin k)) : Chart k →ₗ[ℝ] Chart k where
  toFun u := u ∘ σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reorder_cube (σ : Equiv.Perm (Fin k)) :
    reorder σ '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  have h (σ : Equiv.Perm (Fin k)) (u : Chart k) (hu : u ∈ Metric.closedBall 0 1) :
      reorder σ u ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hu ⊢
    exact fun i => hu (σ i)
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩; exact h σ v hv
  · intro hu
    exact ⟨_,h σ.symm u hu,by ext i; exact congrArg u (σ.symm_apply_apply i)⟩

theorem reorder_volume (σ : Equiv.Perm (Fin k)) (A : Set (Chart k)) :
    volume (reorder σ '' A) = volume A := by
  let B : Set (Chart k) := Metric.closedBall 0 1
  have hb : 0 < volume.real B := ENNReal.toReal_pos
    ((Metric.measure_ball_pos _ _ zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  have h : volume.real (reorder σ '' B) = |(reorder σ).det| * volume.real B := by
    rw [Measure.real,Measure.real,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [show reorder σ '' B = B from reorder_cube σ] at h
  have d : |(reorder σ).det| = 1 := mul_right_cancel₀ hb.ne' (by rw [← h,one_mul])
  rw [Measure.addHaar_image_linearMap,d,ENNReal.ofReal_one,one_mul]

theorem chamber_compact (m : ℕ) (X Y : ℝ) : IsCompact (chamber m X Y) := by
  have h : IsClosed {u : Chart (m+1) | Antitone u} := by
    have e : {u : Chart (m+1) | Antitone u} = ⋂ i : Fin m, {u | u i.succ ≤ u i.castSucc} := by
      ext u; simp only [Set.mem_ofPred_eq,Set.mem_iInter,Fin.antitone_iff_succ_le]
    rw [e]
    exact isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
  exact (section_compact m X Y).inter_right h

private theorem reorder_section (σ : Equiv.Perm (Fin (m+1))) {u : Chart (m+1)} {X Y : ℝ}
    (hu : u ∈ sectionBody m X Y) : reorder σ u ∈ sectionBody m X Y := by
  have e : ∑ i, reorder σ u i = ∑ i, u i := Equiv.sum_comp σ u
  have e' : ∑ i, (reorder σ u i)^2 = ∑ i, (u i)^2 := Equiv.sum_comp σ fun i => (u i)^2
  refine ⟨⟨fun i => hu.1.1 (σ i),e.trans_le hu.1.2⟩,?_⟩
  change form X Y (reorder σ u) ≤ 1
  rw [form,transverse,e,e']
  exact hu.2

theorem chambers (m : ℕ) (X Y : ℝ) :
    sectionBody m X Y = ⋃ σ : Equiv.Perm (Fin (m+1)), reorder σ '' chamber m X Y := by
  ext u
  rw [Set.mem_iUnion]
  constructor
  · intro hu
    let σ := Tuple.sort (fun i => -u i)
    have a : Antitone (reorder σ u) := by
      intro i j le
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -u i) le)
    exact ⟨σ.symm,_,⟨reorder_section σ hu,a⟩,by ext i; exact congrArg u (σ.apply_symm_apply i)⟩
  · rintro ⟨σ,v,hv,rfl⟩; exact reorder_section σ hv.1

private theorem tie_null (k : ℕ) : ∀ᵐ u : Chart k, Function.Injective u := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact ae_of_all _ fun _ _ => h
  let f : Chart k →ₗ[ℝ] ℝ := (LinearMap.proj i : Chart k →ₗ[ℝ] ℝ) - LinearMap.proj j
  have hf : LinearMap.ker f ≠ ⊤ := by
    intro t
    have mem : (fun l => if i = l then (1:ℝ) else 0) ∈ LinearMap.ker f := by rw [t]; trivial
    simp [LinearMap.mem_ker,f,h] at mem
  rw [ae_iff]
  exact measure_mono_null (fun u hu => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (not_imp.mp hu).1))
    (Measure.addHaar_submodule volume _ hf)

private theorem ordered_unique (σ : Equiv.Perm (Fin k)) {u : Chart k} (hu : Function.Injective u)
    (a : Antitone u) (b : Antitone (reorder σ u)) : ∀ i, σ i = i := by
  have t : StrictMono σ := by
    intro i j lt
    by_contra! h
    exact lt.ne (σ.injective (hu (le_antisymm (a h) (b lt.le))))
  have rank (i : Fin k) : i ≤ σ i := by
    have h := card_le_card (show (Finset.Iio i).image σ ⊆ Finset.Iio (σ i) from by
      rintro _ he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_Iio.mpr (t (Finset.mem_Iio.mp hj)))
    rw [card_image_of_injective _ σ.injective,Fin.card_Iio,Fin.card_Iio] at h
    exact h
  have s : (∑ i : Fin k, i.val) = ∑ i, (σ i).val := (Equiv.sum_comp σ Fin.val).symm
  intro i
  apply Fin.ext
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => show j.val ≤ (σ j).val from rank j)).mp s i
    (Finset.mem_univ i)).symm

theorem section_volume (m : ℕ) (X Y : ℝ) :
    volume.real (sectionBody m X Y) = ((m+1).factorial:ℝ) * volume.real (chamber m X Y) := by
  let A := fun σ : Equiv.Perm (Fin (m+1)) => reorder σ '' chamber m X Y
  have hd : Pairwise (Function.onFun (AEDisjoint volume) A) := by
    intro σ τ h
    change volume (A σ ∩ A τ) = 0
    suffices h : ∀ᵐ u ∂volume, u ∉ A σ ∩ A τ by simpa [ae_iff] using h
    filter_upwards [tie_null (m+1)] with u hu
    rintro ⟨⟨v,hv,rfl⟩,w,hw,e⟩
    have ident : Function.Injective v := by
      intro i j he
      have h : reorder σ v (σ.symm i) = reorder σ v (σ.symm j) := by
        change v (σ (σ.symm i)) = v (σ (σ.symm j))
        rwa [σ.apply_symm_apply,σ.apply_symm_apply]
      exact σ.symm.injective (hu h)
    have ew : reorder (τ.symm.trans σ) v = w := by
      ext i
      have hi := congrFun e (τ.symm i)
      change w (τ (τ.symm i)) = v (σ (τ.symm i)) at hi
      rwa [τ.apply_symm_apply,eq_comm] at hi
    have eq := ordered_unique (τ.symm.trans σ) ident hv.2 (by rw [ew]; exact hw.2)
    apply h
    apply Equiv.ext
    intro i
    simpa using eq (τ i)
  have meas (σ) : NullMeasurableSet (A σ) volume :=
    ((chamber_compact m X Y).image (reorder σ).continuous_of_finiteDimensional).measurableSet.nullMeasurableSet
  rw [Measure.real,chambers,measure_iUnion₀ hd meas,tsum_fintype]
  simp only [A,reorder_volume,Finset.sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,Measure.real]

#check section_volume
#print axioms section_volume

end PachSelection.ApexGap
