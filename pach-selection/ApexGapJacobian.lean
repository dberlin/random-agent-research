module

public import ApexGap

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset Matrix ApexSlope.Bary ApexProfile
open scoped Classical

variable {m : ℕ}

def column (m : ℕ) : Edge (m+1) := Matrix.of fun i j => if i ≤ j then 1 else 0

def diff (m : ℕ) (X Y : ℝ) : Edge (m+1) := Matrix.of <| Fin.snoc
  (fun i : Fin m => fun j => (if j = i.castSucc then dilation m X Y else 0) -
    (if j = i.succ then dilation m X Y else 0)) (fun _ => -exp Y)

def offset (m : ℕ) (Y : ℝ) : Chart (m+1) := Fin.snoc (fun _ => 0) (exp Y)

theorem gap_affine (X Y : ℝ) (u : Chart (m+1)) :
    gap X Y u = offset m Y + (diff m X Y).toLin' u := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [gap_last,Pi.add_apply,offset,Fin.snoc_last,toLin'_apply,mulVec,dotProduct,
      diff,of_apply,← Finset.mul_sum]
    ring
  | cast i =>
    simp only [gap_cast,Pi.add_apply,offset,Fin.snoc_castSucc,toLin'_apply,mulVec,dotProduct,
      diff,of_apply,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,zero_add,mul_sub]

theorem diff_column (m : ℕ) (X Y : ℝ) (i : Fin m) (j : Fin (m+1)) :
    (diff m X Y * column m) i.castSucc j = if i.castSucc = j then dilation m X Y else 0 := by
  simp only [Matrix.mul_apply,diff,column,of_apply,Fin.snoc_castSucc,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h : i.castSucc.val + 1 = i.succ.val := rfl
  split_ifs <;> first | omega | simp

theorem diff_det (m : ℕ) (X Y : ℝ) :
    (diff m X Y).det = dilation m X Y ^ m * (-((m:ℝ)+1)*exp Y) := by
  have h : Matrix.BlockTriangular (column m) id := by
    intro i j lt
    exact ite_eq_right (not_le.mpr lt)
  have d : (column m).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular h]
    simp [column]
  have hl : Matrix.BlockTriangular (diff m X Y * column m) OrderDual.toDual := by
    intro i j lt
    have a : i < j := lt
    cases i using Fin.lastCases with
    | last => exact absurd a (not_lt.mpr (Fin.le_last j))
    | cast i => rw [diff_column,ite_eq_right a.ne]
  have e : (diff m X Y * column m) (Fin.last m) (Fin.last m) = -((m:ℝ)+1)*exp Y := by
    simp [Matrix.mul_apply,diff,column,Fin.le_last]
    ring
  have det : (diff m X Y).det = (diff m X Y * column m).det := by rw [det_mul,d,mul_one]
  rw [det,Matrix.det_of_isLowerTriangular _ hl,
    Fin.prod_univ_castSucc,e]
  simp [diff_column]

theorem jacobian (hm : 0 < m) (X Y : ℝ) :
    |(diff m X Y).det| = ((m:ℝ)+1) * exp X := by
  have h : 0 < (m:ℝ) := by positivity
  rw [diff_det,dilation,← exp_nat_mul,mul_div_cancel₀ _ h.ne',abs_mul,abs_mul,
    abs_neg,abs_of_pos (by positivity : 0 < (m:ℝ)+1),abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _),mul_left_comm,← exp_add,sub_add_cancel]

theorem gap_image (hm : 0 < m) (X Y : ℝ) : gap X Y '' chamber m X Y = region m X Y := by
  have h : LinearMap.det (diff m X Y).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin',← abs_ne_zero,jacobian hm]; positivity
  let e := (diff m X Y).toLin'.equivOfDetNeZero h
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩; exact (gap_iff X Y u).mpr hu
  · intro hv
    obtain ⟨u,he⟩ := e.surjective (v - offset m Y)
    have t : gap X Y u = v := by
      rw [gap_affine,show (diff m X Y).toLin' u = v - offset m Y from he,add_sub_cancel]
    exact ⟨u,(gap_iff X Y u).mp (t.symm ▸ hv),t⟩

theorem region_volume (hm : 0 < m) (X Y : ℝ) :
    volume.real (region m X Y) = ((m:ℝ)+1) * exp X * volume.real (chamber m X Y) := by
  have e : (fun u => u + offset m Y) ⁻¹' region m X Y =
      (diff m X Y).toLin' '' chamber m X Y := by
    ext u
    rw [← gap_image hm,Set.mem_preimage,Set.mem_image,Set.mem_image]
    apply exists_congr
    intro v
    rw [gap_affine,add_comm (offset m Y),add_left_inj]
  unfold Measure.real
  rw [← measure_preimage_add_right volume (offset m Y),e,Measure.addHaar_image_linearMap,
    LinearMap.det_toLin',ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),jacobian hm]

#check jacobian
#check region_volume
#print axioms jacobian
#print axioms region_volume

end PachSelection.ApexGap
