module

public import PachFiber
public import PachShift

/-! Coordinates of shifted nonunit rows. The transverse coordinate is a determinant ratio. -/

@[expose] public section
namespace PachSelection

open Matrix Finset MeasureTheory WithLp
noncomputable section

variable {d : ℕ}

/-- Insert a zero at the omitted position. -/
def lightPad (i : Fin d) : ShiftSpace i →ₗ[ℝ] (Fin d → ℝ) where
  toFun z j := if h : j ≠ i then z ⟨j,h⟩ else 0
  map_add' z w := by ext j; by_cases h : j = i <;> simp [h]
  map_smul' r z := by ext j; by_cases h : j ≠ i <;> simp [h]

@[simp] theorem lightPad_self (i : Fin d) (z : ShiftSpace i) : lightPad i z i = 0 := by
  simp [lightPad]

@[simp] theorem lightPad_other (i : Fin d) (z : ShiftSpace i) (j : {l // l ≠ i}) :
    lightPad i z j = z j := by simp [lightPad, j.property]

theorem lightPad_sum (i : Fin d) (z : ShiftSpace i) : ∑ j, lightPad i z j = ∑ j, z j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, lightPad_self, zero_add]
  simp

/-- Linear image of the coefficient body in the ambient space. -/
def lightRows (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ShiftSpace i →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (D.vecMulLinear.comp (lightPad i))

theorem lightRows_apply (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (z : ShiftSpace i) :
    lightRows D i z = ∑ j : {l // l ≠ i}, z j • toLp 2 (D j) := by
  apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
  rw [map_sum]
  change lightPad i z ᵥ* D = _
  rw [vecMul_eq_sum, ← add_sum_erase univ _ (mem_univ i), lightPad_self, zero_smul, zero_add,
    sum_subtype _ (p := fun l => l ≠ i) (by simp)]
  exact sum_congr rfl fun j _ => by rw [lightPad_other, map_smul]; rfl

theorem lightRows_update (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ) :
    lightRows (D.updateRow i y) i = lightRows D i := by
  ext z : 1
  rw [lightRows_apply, lightRows_apply]
  exact sum_congr rfl fun j _ => by rw [updateRow_ne j.property]

/-- Center direction, not normalized: equal *positive* rays identify the same center. -/
def lightDir (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (z : ShiftSpace i) :=
  toLp 2 (D i) - lightRows D i z

theorem lightDir_eq (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (z : ShiftSpace i) :
    (lightDir D i z).ofLp = (Pi.single i 1 - lightPad i z) ᵥ* D := by
  rw [sub_vecMul, single_one_vecMul]
  rfl

theorem lightDir_det (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (z : ShiftSpace i) (s : ℝ) :
    (D.updateRow i (s • lightDir D i z).ofLp).det = s * D.det := by
  change (D.updateRow i (s • (lightDir D i z).ofLp)).det = _
  rw [det_updateRow_smul, lightDir_eq, vecMul_eq_sum, det_updateRow_sum]
  simp

def lightBox (i : Fin d) (a b : ℝ) (u : Fin d → ℝ) : Prop :=
  u i = 0 ∧ (∀ j, |u j| ≤ a ∧ u j ≤ b) ∧ -b ≤ ∑ j, u j

theorem lightBox_pad {i : Fin d} {z : ShiftSpace i} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : (∀ j, |z j| ≤ a ∧ z j ≤ b) ∧ -b ≤ ∑ j, z j) : lightBox i a b (lightPad i z) := by
  refine ⟨lightPad_self _ _, fun j => ?_, by rw [lightPad_sum]; exact hz.2⟩
  by_cases h : j = i
  · subst j; simp [ha, hb]
  · exact (lightPad_other i z ⟨j,h⟩).symm ▸ hz.1 ⟨j,h⟩

theorem lightBox_smul {i : Fin d} {u : Fin d → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : lightBox i a b u) (hs : s ∈ Set.Icc (0 : ℝ) 1) : lightBox i a b (s • u) := by
  refine ⟨by simp [hu.1], fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1]
    exact ⟨(mul_le_mul_of_nonneg_left (hu.2.1 j).1 hs.1).trans (mul_le_of_le_one_left ha hs.2),
      (mul_le_mul_of_nonneg_left (hu.2.1 j).2 hs.1).trans (mul_le_of_le_one_left hb hs.2)⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact (show -b ≤ s * -b by rw [mul_neg, neg_le_neg_iff]; exact mul_le_of_le_one_left hb hs.2).trans
      (mul_le_mul_of_nonneg_left hu.2.2 hs.1)

theorem isClosed_lightBox (i : Fin d) (a b : ℝ) : IsClosed {u | lightBox i a b u} := by
  simp only [lightBox, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (continuous_apply i) continuous_const).inter ((isClosed_iInter fun j =>
    (isClosed_le (continuous_apply j).abs continuous_const).inter
      (isClosed_le (continuous_apply j) continuous_const)).inter
    (isClosed_le continuous_const (continuous_finsetSum univ fun j _ => continuous_apply j)))

/-- Height matching fixes the multiplier uniquely, including in the presence of atoms. -/
def lightRatio (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ) :=
  D.det / (D.updateRow i y).det

def lightCandidate (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ)
    (z : ShiftSpace i) : Fin d → ℝ :=
  ((lightRatio D i y • y) ᵥ* D⁻¹) - (Pi.single i 1 - lightPad i z)

theorem lightCandidate_replace {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.det ≠ 0)
    (i : Fin d) (y : Fin d → ℝ) (z : ShiftSpace i) :
    (Pi.single i 1 - lightPad i z + lightCandidate D i y z) ᵥ* D = lightRatio D i y • y := by
  rw [lightCandidate, add_sub_cancel, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD),
    vecMul_one]

/-- Ordering the two radial coordinates is exactly the contraction test in the cell. -/
theorem lightCandidate_of_ray {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.det ≠ 0)
    {i : Fin d} {y : Fin d → ℝ} {z w : ShiftSpace i} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hle : t ≤ s)
    (he : s • lightDir D i z = t • lightDir (D.updateRow i y) i w) :
    0 < lightRatio D i y ∧ lightRatio D i y ≤ 1 ∧
      lightCandidate D i y z = lightRatio D i y • lightPad i w := by
  have hd := lightDir_det D i z s
  rw [he, ← updateRow_idem D i y, lightDir_det] at hd
  have hy : (D.updateRow i y).det ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at hd
    exact (mul_ne_zero hs.ne' hD) hd.symm
  have hr : lightRatio D i y = t / s := (div_eq_div_iff hy hs.ne').mpr (by linarith)
  refine ⟨hr.symm ▸ div_pos ht hs, hr.trans_le ((div_le_one hs).mpr hle), ?_⟩
  have h : (lightDir D i z).ofLp = lightRatio D i y • (y - lightPad i w ᵥ* D) := by
    have hh : lightDir D i z = (t / s) • lightDir (D.updateRow i y) i w := by
      rw [div_eq_inv_mul, mul_smul, ← he, inv_smul_smul₀ hs.ne']
    rw [hh, lightDir, lightRows_update, updateRow_self, hr]
    rfl
  apply add_left_cancel (a := Pi.single i 1 - lightPad i z)
  apply vecMul_injective_of_isUnit ((D.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hD))
  change (_ + _) ᵥ* D = (_ + _) ᵥ* D
  rw [lightCandidate_replace hD, add_vecMul, ← lightDir_eq, h, smul_vecMul, smul_sub, sub_add_cancel]

end
end PachSelection
