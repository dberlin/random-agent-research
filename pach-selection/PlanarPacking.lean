module

public import ApexProductRegular

@[expose] public section
noncomputable section
namespace PachSelection.PlanarPacking
open Real Set Finset MeasureTheory Matrix
open scoped ENNReal
abbrev Coord := Fin 2 → ℝ

def disk : Set Coord := {u | (u 0+u 1)^2+(u 0)^2+(u 1)^2 ≤ 1}
def wedge : Set Coord := {u | 0 < u 0 ∧ 0 < u 1} ∩ disk

lemma wedge_volume : volume wedge = volume (regularAngleBody 2) := by
  have null (i : Fin 2) : volume {x : Coord | x i = 0} = 0 := by
    let L := (LinearMap.proj i : Coord →ₗ[ℝ] ℝ)
    have h : LinearMap.ker L ≠ ⊤ := by
      intro e
      have hz : (1:Coord) ∈ LinearMap.ker L := by rw [e]; exact Submodule.mem_top
      exact one_ne_zero (show (1:ℝ) = 0 from hz)
    exact Measure.addHaar_submodule volume (LinearMap.ker L) h
  have hn (i : Fin 2) : ∀ᵐ x : Coord ∂volume, x i ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq,not_not]; exact null i
  apply measure_congr
  filter_upwards [hn 0,hn 1] with x hx hy
  change x ∈ wedge ↔ x ∈ regularAngleBody 2
  simp only [wedge,disk,mem_inter_iff,mem_ofPred_eq,regularAngleBody,Fin.sum_univ_two,
    Fin.forall_fin_two,← add_assoc]
  have h₁ : 0 ≤ x 0 ↔ 0 < x 0 := ⟨fun h => h.lt_of_ne hx.symm,le_of_lt⟩
  have h₂ : 0 ≤ x 1 ↔ 0 < x 1 := ⟨fun h => h.lt_of_ne hy.symm,le_of_lt⟩
  rw [h₁,h₂]

/-- Put the two positive coordinates in any two of the three places in
`(u,v,-u-v)` and also allow a simultaneous change of sign. -/
def piece : Fin 6 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1,0;0,1],!![1,0;-1,-1],!![1,1;0,-1],!![-1,0;0,-1],!![-1,0;1,1],!![-1,-1;0,1]]

def label (x : Coord) : Fin 6 :=
  if 0 < x 0 then
    if 0 < x 1 then 0 else if 0 < x 0+x 1 then 2 else 1
  else if 0 < x 1 then if 0 < x 0+x 1 then 4 else 5 else 3

lemma piece_det (i : Fin 6) : |LinearMap.det (piece i).toLin'| = 1 := by
  rw [LinearMap.det_toLin',Matrix.det_fin_two]
  fin_cases i <;> norm_num [piece]

lemma piece_label (i : Fin 6) {x : Coord} (hx : x ∈ wedge) :
    label ((piece i).toLin' x) = i := by
  have h := hx.1.1
  have k := hx.1.2
  fin_cases i <;> norm_num [label,piece,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two] <;> split_ifs <;> first | rfl | linarith

lemma piece_disk (i : Fin 6) {x : Coord} (hx : x ∈ wedge) : (piece i).toLin' x ∈ disk := by
  have e : (x 0+x 1)^2+(x 0)^2+(x 1)^2 ≤ 1 := hx.2
  fin_cases i <;> simp [disk,piece,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_two] <;>
    linarith only [e]

lemma piece_meas (i : Fin 6) : MeasurableSet ((piece i).toLin' '' wedge) := by
  have hd : LinearMap.det (piece i).toLin' ≠ 0 := by
    intro e; have h := piece_det i; rw [e,abs_zero] at h; exact zero_ne_one h
  have hi : Function.Injective (piece i).toLin' := ((piece i).toLin'.equivOfDetNeZero hd).injective
  apply ((piece i).toLin'.continuous_of_finiteDimensional.measurableEmbedding hi).measurableSet_image'
  unfold wedge disk
  exact ((isOpen_lt continuous_const (continuous_apply (0:Fin 2))).inter
    (isOpen_lt continuous_const (continuous_apply (1:Fin 2)))).measurableSet.inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma piece_volume (i : Fin 6) : volume ((piece i).toLin' '' wedge) = volume (regularAngleBody 2) := by
  rw [Measure.addHaar_image_linearMap,piece_det,ENNReal.ofReal_one,one_mul,wedge_volume]

lemma six_pack : (6:ℝ≥0∞)*volume (regularAngleBody 2) ≤ volume disk := by
  let P := fun i : Fin 6 => (piece i).toLin' '' wedge
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hij ((piece_label i hx).symm.trans ((congrArg label he.symm).trans (piece_label j hy)))
  have hs : (⋃ i, P i) ⊆ disk := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨x,hx,rfl⟩; exact piece_disk i hx
  have hm := measure_mono (μ := volume) hs
  rw [measure_iUnion hd piece_meas,tsum_fintype] at hm
  simp only [P,piece_volume] at hm
  simpa using hm

end PachSelection.PlanarPacking
