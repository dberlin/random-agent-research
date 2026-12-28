module

public import Mathlib

/-! # Avoidance by a column of a Haar orthogonal frame

Average over an auxiliary vector with Lebesgue measure. Fubini gives one vector
whose image misses the subspace for almost every frame. Right translation by a
reflection turns that vector into a multiple of the designated coordinate axis.
No independence of columns is needed.
-/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rotate_to_axis (j : ι) (x : ι → ℝ) :
    ∃ (R : orthogonalGroup ι ℝ) (c : ℝ), R.val *ᵥ x = c • Pi.single j 1 := by
  let b := EuclideanSpace.basisFun ι ℝ
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let w := ‖v‖ • b j
  have hn : ‖v‖ = ‖w‖ := by
    rw [show w = ‖v‖ • b j from rfl, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      b.orthonormal.1 j, mul_one]
  let f := (ℝ ∙ (v - w))ᗮ.reflection
  have hf : f v = w := Submodule.reflection_sub hn
  refine ⟨⟨_, f.toMatrix_mem_unitaryGroup b b⟩, ‖v‖, ?_⟩
  have hr (z : EuclideanSpace ℝ ι) : (⇑(b.toBasis.repr z)) = z.ofLp := by
    funext i
    exact b.coe_toBasis_repr_apply z i
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap v
  rw [hr, hr] at h
  change _ = (f v).ofLp at h
  rw [hf, show w = ‖v‖ • b j from rfl, EuclideanSpace.basisFun_apply] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
private theorem proper_pullback (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {S : Submodule ℝ (ι → ℝ)} (hS : S ≠ ⊤) : S.comap T.toLinearMap ≠ ⊤ := by
  intro h
  apply hS
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  obtain ⟨x, rfl⟩ := T.surjective y
  change x ∈ S.comap T.toLinearMap
  rw [h]
  exact Submodule.mem_top

variable (μ : Measure (orthogonalGroup ι ℝ)) [SFinite μ] [μ.IsMulLeftInvariant]

/-- For any normalization of Haar measure, a designated column almost surely
misses any fixed proper linear subspace. -/
theorem haar_column_avoid (j : ι) {S : Submodule ℝ (ι → ℝ)} (hS : S ≠ ⊤) :
    ∀ᵐ Q ∂μ, Q.val.col j ∉ S := by
  have hc : Continuous (fun p : orthogonalGroup ι ℝ × (ι → ℝ) => p.1.val *ᵥ p.2) :=
    (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd
  have hm : MeasurableSet {p : orthogonalGroup ι ℝ × (ι → ℝ) | p.1.val *ᵥ p.2 ∉ S} :=
    (S.isClosed_of_finiteDimensional.preimage hc).measurableSet.compl
  have ha : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), ∀ᵐ Q ∂μ, Q.val *ᵥ x ∉ S := by
    refine (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (ι → ℝ)))
      (p := fun Q x => Q.val *ᵥ x ∉ S) hm).mp ?_
    refine Filter.Eventually.of_forall fun Q => ?_
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume _
      (proper_pullback (Matrix.UnitaryGroup.toLinearEquiv Q) hS)
  obtain ⟨x, hx⟩ := ha.exists
  obtain ⟨R, c, hR⟩ := rotate_to_axis j x
  let : BorelSpace (Matrix ι ι ℝ) := inferInstanceAs (BorelSpace (ι → ι → ℝ))
  let : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  let : MeasurableMul₂ (orthogonalGroup ι ℝ) := by
    have hmul : Measurable (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 * p.2) :=
      continuous_mul.measurable
    have hval : Measurable (fun Q : orthogonalGroup ι ℝ => Q.val) := measurable_subtype_coe
    exact ⟨(hmul.comp ((hval.comp measurable_fst).prodMk
      (hval.comp measurable_snd))).subtype_mk⟩
  let : MeasurableInv (orthogonalGroup ι ℝ) := ⟨continuous_inv.measurable⟩
  filter_upwards [(quasiMeasurePreserving_mul_right μ R).ae hx] with Q hQ
  change (Q.val * R.val) *ᵥ x ∉ S at hQ
  rw [← mulVec_mulVec, hR, mulVec_smul, mulVec_single_one] at hQ
  exact fun h => hQ (S.smul_mem c h)

/-- The avoidance conclusion persists after an arbitrary fixed invertible
linear transformation of the column. -/
theorem haar_transformed_column_avoid (j : ι) (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {S : Submodule ℝ (ι → ℝ)} (hS : S ≠ ⊤) :
    ∀ᵐ Q ∂μ, T (Q.val.col j) ∉ S :=
  haar_column_avoid μ j (proper_pullback T hS)

#print axioms haar_column_avoid
#print axioms haar_transformed_column_avoid

end PachSelection

end
