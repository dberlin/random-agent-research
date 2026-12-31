module

public import PachTetraSecant

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Filter Topology Finset Orthant
variable {u : Frame} {t : ℝ}

def perimeterSum (d : Table) (i : Index) :=
  d (i.succAbove 0) (i.succAbove 1) + d (i.succAbove 0) (i.succAbove 2) +
    d (i.succAbove 1) (i.succAbove 2)

def velocity (A d : Table) : Table := fun i j => -√(pairDet A i j)*d i j

def angleTable (A : Table) : Table := fun i j => arccos (A i j)

lemma velocity_diag (hu : IsUnitFrame u) (d : Table) (i : Index) : velocity (gram u) d i i = 0 := by
  simp [velocity,pairDet,hu i]

lemma velocity_symm (u : Frame) {d : Table} (hs : ∀ i j, d i j = d j i) (i j : Index) :
    velocity (gram u) d i j = velocity (gram u) d j i := by
  unfold velocity pairDet
  rw [hs i j,gram_symmetric u i j,mul_comm (gram u i i)]

lemma angle_deriv (hu : IsUnitFrame u) (h : Essential u) (d : Table) {i j : Index} (hij : i ≠ j) :
    HasDerivAt (fun s => angleTable (line (gram u) (velocity (gram u) d) s) i j) (d i j) 0 := by
  let f (s : ℝ) := line (gram u) (velocity (gram u) d) s i j
  have h0 : f 0 = gram u i j := by simp [f,line]
  have hd : HasDerivAt f (velocity (gram u) d i j) 0 := by
    have ha := ((hasDerivAt_id' (0:ℝ)).mul_const (velocity (gram u) d i j)).const_add
      (gram u i j)
    rw [one_mul] at ha
    exact ha
  have hp := pair_positive h hij
  rw [pairDet,hu,hu,one_mul] at hp
  have h₁ : f 0 ≠ -1 := by rw [h0]; intro he; rw [he] at hp; norm_num at hp
  have h₂ : f 0 ≠ 1 := by rw [h0]; intro he; rw [he] at hp; norm_num at hp
  have he := (hasDerivAt_arccos h₁ h₂).comp 0 hd
  rw [h0,velocity,pairDet,hu,hu,one_mul] at he
  have cancel (x y : ℝ) (hx : 0 < x) : -(1/√x) * (-√x * y) = y := by
    rw [← mul_assoc,neg_mul_neg,div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne',one_mul]
  rw [cancel _ _ hp] at he
  exact he

lemma perimeter_deriv (hu : IsUnitFrame u) (h : Essential u) (d : Table) (i : Index) :
    HasDerivAt (fun s => perimeterSum (angleTable (line (gram u) (velocity (gram u) d) s)) i)
      (perimeterSum d i) 0 := by
  have hi : Function.Injective i.succAbove := Fin.succAbove_right_injective
  exact ((angle_deriv hu h d (hi.ne (by decide : (0:Fin 3) ≠ 1))).add
    (angle_deriv hu h d (hi.ne (by decide : (0:Fin 3) ≠ 2)))).add
    (angle_deriv hu h d (hi.ne (by decide : (1:Fin 3) ≠ 2)))

lemma below_of_deriv {f : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d 0) (hle : f 0 ≤ c)
    (hstrict : f 0 = c → d < 0) : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≤ c := by
  rcases hle.eq_or_lt with he|hl
  · have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [self_mem_nhdsWithin,ht.eventually (Iio_mem_nhds (hstrict he))] with s hs hs'
    rw [slope_def_field,sub_zero,div_neg_iff] at hs'
    rcases hs' with h|h <;> linarith [show 0 < s from hs,h.1,h.2]
  · filter_upwards [hf.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds hl)] with s hs
    exact le_of_lt hs

theorem feasible_line (ha : u ∈ admissible t) (h : Essential u) (d : Table)
    (hd : ∀ i, perimeter u i = 3*t → perimeterSum d i < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, perimeterSum (angleTable (line (gram u) (velocity (gram u) d) s)) i ≤ 3*t := by
  have h₀ : line (gram u) (velocity (gram u) d) 0 = gram u := by funext i j; simp [line]
  refine eventually_all.mpr fun i => below_of_deriv (perimeter_deriv ha.1 h d i) ?_ ?_
  · rw [h₀]; exact ha.2 i
  · rw [h₀]; exact hd i

end PachSelection.Spherical.Tetra
