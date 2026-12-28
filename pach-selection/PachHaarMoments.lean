module

public import PachHaarTransversal
public import PachScaling

/-! # Prescribed second moments from independent Haar frames

The moment and probability identities hold for every orthogonal frame. Only
simultaneous nonsingularity requires the product measure across colors.
-/

@[expose] public section

namespace PachSelection

open Matrix MeasureTheory
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive square root is an invertible symmetric factor. -/
theorem mixedFrame_sqrt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef ∧ CFC.sqrt A * CFC.sqrt A = A := by
  have hs : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have he := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨hs.posDef_iff_det_ne_zero.mpr ?_, he⟩
  intro hz
  apply hA.det_pos.ne'
  rw [← he, det_mul, hz, zero_mul]

variable (A : Matrix ι ι ℝ) (Q : orthogonalGroup ι ℝ)

/-- Column of the square root times the sampled orthogonal matrix. -/
noncomputable def mixedFrameColumn (j : ι) : ι → ℝ := CFC.sqrt A *ᵥ Q.val.col j

noncomputable def mixedFrameProb (j : ι) : ℝ :=
  mixedFrameColumn A Q j ⬝ᵥ mixedFrameColumn A Q j

noncomputable def mixedFrameRow (j : ι) : ι → ℝ :=
  (√(mixedFrameProb A Q j))⁻¹ • mixedFrameColumn A Q j

theorem mixedFrameColumn_eq (j : ι) : mixedFrameColumn A Q j =
    (CFC.sqrt A * Q.val) *ᵥ Pi.single j 1 := by
  rw [← mulVec_mulVec, mulVec_single_one]
  rfl

theorem mixedFrameProb_eq (j : ι) : mixedFrameProb A Q j =
    ‖WithLp.toLp 2 (mixedFrameColumn A Q j)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [mixedFrameProb, dotProduct, sq]

variable {A}

theorem mixedFrameProb_pos (hA : A.PosDef) (j : ι) : 0 < mixedFrameProb A Q j := by
  have hu := (mixedFrame_sqrt hA).1.isUnit
  have hn : mixedFrameColumn A Q j ≠ 0 := by
    rw [mixedFrameColumn_eq, ← mulVec_mulVec]
    intro he
    have hq : Q.val *ᵥ Pi.single j 1 = 0 := mulVec_injective_of_isUnit hu
      (he.trans (mulVec_zero _).symm)
    have hz : (Pi.single j 1 : ι → ℝ) = 0 :=
      (Matrix.UnitaryGroup.toLinearEquiv Q).injective
        (hq.trans (mulVec_zero Q.val).symm)
    simpa using congrFun hz j
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun he => hn (dotProduct_self_eq_zero.mp he.symm))

theorem mixedFrameRow_unit (hA : A.PosDef) (j : ι) :
    mixedFrameRow A Q j ⬝ᵥ mixedFrameRow A Q j = 1 ∧
    ‖WithLp.toLp 2 (mixedFrameRow A Q j)‖ = 1 := by
  have hp := mixedFrameProb_pos Q hA j
  have he : mixedFrameRow A Q j ⬝ᵥ mixedFrameRow A Q j = 1 := by
    rw [mixedFrameRow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨he, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simpa only [dotProduct, sq, WithLp.ofLp_toLp, he, Real.sqrt_one] using
    congrArg Real.sqrt he

/-- The probabilities cancel the squared normalizers before summing the
outer products, leaving `B Q Qᵀ Bᵀ = A`. -/
theorem mixedFrame_moment (hA : A.PosDef) :
    frameMoment (mixedFrameProb A Q) (mixedFrameRow A Q) = A := by
  obtain ⟨hb, hs⟩ := mixedFrame_sqrt hA
  have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hb.isHermitian
  have hq := (mem_orthogonalGroup_iff ι ℝ).mp Q.property
  calc
    _ = (CFC.sqrt A * Q.val) * (CFC.sqrt A * Q.val)ᵀ := by
      ext k l
      rw [frameMoment, Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := mixedFrameProb_pos Q hA j
      rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, transpose_apply]
      change mixedFrameProb A Q j * ((√(mixedFrameProb A Q j))⁻¹ * mixedFrameColumn A Q j k *
        ((√(mixedFrameProb A Q j))⁻¹ * mixedFrameColumn A Q j l)) =
        mixedFrameColumn A Q j k * mixedFrameColumn A Q j l
      rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt hp.le, ← mul_assoc,
        mul_inv_cancel₀ hp.ne', one_mul]
    _ = A := by
      rw [transpose_mul, ht, Matrix.mul_assoc, ← Matrix.mul_assoc Q.val, hq, one_mul, hs]

theorem mixedFrameProb_sum (hA : A.PosDef) (htr : A.trace = 1) :
    ∑ j, mixedFrameProb A Q j = 1 := by
  have h := congrArg Matrix.trace (mixedFrame_moment Q hA)
  simpa only [frameMoment, trace_sum, trace_smul, trace_vecMulVec,
    fun j => (mixedFrameRow_unit Q hA j).1, smul_eq_mul, mul_one, htr] using h

/-- One orthogonal draw per color suffices for all choices of columns at once. -/
theorem haar_mixed_frames (μ : ι → Measure (orthogonalGroup ι ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsMulLeftInvariant]
    (M : ι → Matrix ι ι ℝ) (hM : ∀ i, (M i).PosDef) (htr : ∀ i, (M i).trace = 1) :
    ∀ᵐ R ∂Measure.pi μ,
      let p := fun i => mixedFrameProb (M i) (R i)
      let X := fun i => mixedFrameRow (M i) (R i)
      (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧
      (∀ i j, ‖WithLp.toLp 2 (X i j)‖ = 1) ∧
      (∀ i, frameMoment (p i) (X i) = M i) ∧
      ∀ J : ι → ι, (Matrix.of fun i => X i (J i)).det ≠ 0 := by
  let T := fun i => Matrix.toLinearEquiv' (CFC.sqrt (M i))
    (mixedFrame_sqrt (hM i)).1.isUnit.invertible
  filter_upwards [haar_normalized_transversals μ T] with R hR
  exact ⟨fun i => mixedFrameProb_pos (R i) (hM i),
    fun i => mixedFrameProb_sum (R i) (hM i) (htr i),
    fun i j => (mixedFrameRow_unit (R i) (hM i) j).2,
    fun i => mixedFrame_moment (R i) (hM i), hR⟩

#print axioms mixedFrame_sqrt
#print axioms mixedFrameColumn_eq
#print axioms mixedFrameProb_eq
#print axioms mixedFrameProb_pos
#print axioms mixedFrameRow_unit
#print axioms mixedFrame_moment
#print axioms mixedFrameProb_sum
#print axioms haar_mixed_frames

end PachSelection

end
