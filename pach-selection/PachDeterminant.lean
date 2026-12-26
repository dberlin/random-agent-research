module

public import PachExtraction
public import PachData
public import PachPencilStable
public import PachBasis

@[expose] public section

namespace PachSelection

open Matrix Finset
open scoped MatrixOrder

variable {d : ℕ}

private theorem pairedDet_complex (y : Fin d → Fin d → ℝ) (G : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d ⊕ Fin d → ℂ) :
    complexAt z (pairedDet y G) =
      (∑ i, (z (Sum.inl i) • (vecMulVec (y i) (y i)).map (algebraMap ℝ ℂ) +
        z (Sum.inr i) • (G i).map (algebraMap ℝ ℂ))).det := by
  rw [pairedDet, RingHom.map_det]
  congr 1
  ext i j
  simp [complexAt, Matrix.sum_apply, vecMulVec_apply]

theorem pairedDet_stability (y : Fin d → Fin d → ℝ) {G : Fin d → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ i, (G i).PosSemidef) : UpperStable (pairedDet y G) ∨ pairedDet y G = 0 := by
  rcases det_rankOnePencil_stable_or_zero y hG with h | h
  · left
    intro z hz
    rw [pairedDet_complex]
    exact h _ _ (fun _ => hz _) (fun _ => hz _)
  · right
    apply MvPolynomial.funext
    intro z
    apply (algebraMap ℝ ℂ).injective
    rw [map_zero, MvPolynomial.eval₂_comp]
    change complexAt ((algebraMap ℝ ℂ) ∘ z) (pairedDet y G) = 0
    rw [pairedDet_complex]
    exact h _ _

private theorem pairedDet_coeff_nonneg (y : Fin d → Fin d → ℝ)
    {G : Fin d → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ i, (G i).PosSemidef) :
    ∀ m, 0 ≤ (pairedDet y G).coeff m := by
  choose V hV using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hG i).nonneg
  let w := fun (_ _ : Fin d) => (1 : ℝ)
  have he : G = rowMoment w (fun i a => V i a) := by
    funext i
    rw [hV i]
    ext j k
    simp [rowMoment, w, Matrix.sum_apply, Matrix.mul_apply, star_eq_conjTranspose,
      vecMulVec_apply]
  rw [he]
  exact pairedDet_nonneg _ _ _ (fun _ _ => zero_le_one)

/-- Every extraction of a rank-one/PSD determinant has the required slice
structure, including singular pencils and zero intermediate polynomials. -/
theorem pairedDet_groupedSlices (y : Fin d → Fin d → ℝ)
    {G : Fin d → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ i, (G i).PosSemidef) :
    GroupedSlices (pairedDet y G) :=
  groupedSlices_of_stable (pairedDet_stability y hG) (pairedDet_coeff_nonneg y hG)
    (pairedDet_leftAffine y G)

/-- The grouped coefficient inequality for arbitrary real rows and PSD
perturbations. No stability, capacity attainment or invertibility is assumed. -/
theorem pairedDet_capacity (y : Fin d → Fin d → ℝ)
    {G : Fin d → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ i, (G i).PosSemidef)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    Real.exp (-(q * d)) * sInf (groupedRatios (pairedDet y G) q) ≤
      (groupedDiagonal (pairedDet y G)).coeff (groupedExponent d) :=
  grouped_capacity_le_coefficient (pairedDet_groupedSlices y hG) hq hq₁

private theorem rowMoment_psd {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    {w : ∀ i, ι i → ℝ} (v : ∀ i, ι i → Fin d → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (i : Fin d) : (rowMoment w v i).PosSemidef := by
  apply posSemidef_sum
  intro a _
  have hvv : (vecMulVec (v i a) (v i a)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i a)
  exact hvv.smul (hw i a)

/-- Without distinguished rows the subprobabilities cost no mass factor. The
aggregate trace deficit suffices even if individual moments are singular. -/
theorem exists_large_row_determinant {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hmass : ∀ i, ∑ a, w i a ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    {ε : ℝ} (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε < 1) :
    ∃ a : ∀ i, ι i, (∀ i, 0 < w i (a i)) ∧
      Real.exp (-(d : ℝ)) * (1 - ε)^d ≤ (Matrix.of fun i => v i (a i)).det ^ 2 := by
  classical
  have hB := rowMoment_psd v hw
  have hdiag : groupedDiagonal (pairedDet 0 (rowMoment w v)) = momentPencil (rowMoment w v) := by
    apply MvPolynomial.funext
    intro z
    rw [groupedDiagonal_eval, pairedDet_eval, momentPencil_eval]
    simp
  have h := grouped_coefficient_lower_bound (pairedDet_groupedSlices 0 hB)
    (q := 1) (L := (1 - ε)^d) zero_lt_one le_rfl (by
      intro z hz
      rw [pairedDet_eval]
      simpa using weighted_det_lower_bound hB hsum htr htotal hε hz)
  rw [hdiag, momentPencil_coefficient, one_mul] at h
  let b := Real.exp (-(d : ℝ)) * (1 - ε)^d
  have hb : 0 < b := mul_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr hε) _)
  let mass := fun a : ∀ i, ι i => ∏ i, w i (a i)
  have hmass' : ∑ a, mass a ≤ 1 := by
    have ht : (∏ i, ∑ a, w i a) ≤ ∏ _i : Fin d, (1 : ℝ) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => hw i a) (fun i _ => hmass i)
    simpa only [prod_univ_sum, Fintype.piFinset_univ, prod_const_one] using ht
  by_contra! he
  have lt (a : ∀ i, ι i) (ha : 0 < mass a) :
      mass a * (Matrix.of fun i => v i (a i)).det ^ 2 < mass a * b := by
    apply mul_lt_mul_of_pos_left _ ha
    apply he a
    intro i
    exact lt_of_le_of_ne (hw i _) (fun h0 =>
      ha.ne' (prod_eq_zero (mem_univ i) h0.symm))
  obtain ⟨a, ha, ha'⟩ := exists_ne_zero_of_sum_ne_zero (hb.trans_le h).ne'
  have hma : 0 < mass a :=
    lt_of_le_of_ne (prod_nonneg fun i _ => hw i _) (left_ne_zero_of_mul ha').symm
  have hu := (mul_le_mul_of_nonneg_right hmass' hb.le)
  rw [sum_mul, one_mul] at hu
  apply (not_lt_of_ge (hu.trans h))
  refine sum_lt_sum (fun a _ => ?_) ⟨a, ha, lt a hma⟩
  rcases (show 0 ≤ mass a from prod_nonneg fun i _ => hw i _).eq_or_lt with h0 | hp
  · change mass a * _ ≤ mass a * _
    rw [← h0, zero_mul, zero_mul]
  · exact (lt a hp).le

/-- Finite-law form with a supplied geometric lower bound on the perturbed
pencil. Only the determinant bound on the hulls and the mass budget are used. -/
theorem determinant_recovery {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (y : Fin d → Fin d → ℝ) (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (K : Fin d → Set (Fin d → ℝ)) (hy : ∀ i, y i ∈ K i)
    (hw : ∀ i a, 0 ≤ w i a) (hv : ∀ i a, 0 < w i a → v i a ∈ K i)
    {q L M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hmass : ∀ i, ∑ a, w i a ≤ 2*q)
    (hM : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, Y i ∈ K i) → |Y.det| ≤ M)
    (hcap : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → L * (∏ i, z i) ≤
      (∑ i, z i • (vecMulVec (y i) (y i) + q • rowMoment w v i)).det) :
    Real.exp (-(q * d)) * L ≤ (1 + 2*q)^d * M^2 := by
  exact pairedDet_recovery y w v K hy hw hv hq hq₁ hmass hM
    (pairedDet_groupedSlices y (rowMoment_psd v hw)) hcap

end PachSelection
