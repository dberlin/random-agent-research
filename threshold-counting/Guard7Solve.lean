module

public import Guard7Poly
public import GuardPanel
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Rational elimination on the selected rows

The projection equations of an independent row set are solved once over the
rationals. Independence over the reals of the supplied rational rows is
independence over the rationals, so the Gram system is nonsingular there and
its solution operator is a rational linear map. The diagonal of the inverse is
positive, which is what makes every selected multiplier's own perturbation
visible in its first nonzero coefficient.
-/

namespace ThresholdCounting.Guard7
open Finset ThresholdCounting.ProjectionGuard

variable {ι D : Type}

/-- Coordinatewise inclusion of rational vectors in real vectors. -/
def castVec : (D → ℚ) →ₗ[ℚ] (D → ℝ) where
  toFun v := fun j => (v j : ℝ)
  map_add' u v := by funext j; simp
  map_smul' q v := by
    funext j
    simp [Rat.smul_def, Rat.cast_mul]

theorem castVec_apply (v : D → ℚ) (j : D) : castVec v j = (v j : ℝ) := rfl

/-- The supplied rows are rationally independent whenever they are
independent over the reals. -/
theorem indep_rat {L : ι → D → ℚ} {I : Finset ι}
    (h : LinearIndependent ℝ (fun i : I => GuardPanel.realRows L i)) :
    LinearIndependent ℚ (fun i : I => L i) := by
  refine LinearIndependent.of_comp castVec ?_
  have he : (castVec ∘ fun i : I => L i) = fun i : I => GuardPanel.realRows L i := by
    funext i j
    rfl
  rw [he]
  exact h.restrict_scalars' ℚ

section Gram
variable [Fintype D] [DecidableEq ι] (L : ι → D → ℚ) (I : Finset ι)

/-- The Gram operator of the selected rows, over the rationals. -/
def gram : (↥I → ℚ) →ₗ[ℚ] (↥I → ℚ) where
  toFun a i := L i ⬝ᵥ (∑ j : I, a j • L j)
  map_add' a d := by
    funext i
    simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add]
  map_smul' r a := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
      ← smul_sum, dotProduct_smul]

omit [DecidableEq ι] in
theorem gram_apply (a : ↥I → ℚ) (i : ↥I) :
    gram L I a i = ∑ j : I, a j * (L i ⬝ᵥ L j) := by
  change L i ⬝ᵥ (∑ j : I, a j • L j) = _
  rw [dotProduct_sum]
  exact sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]

variable {L I}

omit [DecidableEq ι] in
theorem gram_injective (ind : LinearIndependent ℚ (fun i : I => L i)) :
    Function.Injective (gram L I) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun a ha => ?_
  have hz : (∑ j : I, a j • L j) = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [sum_dotProduct]
    refine sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct]
    change a i • gram L I a i = 0
    rw [ha, Pi.zero_apply, smul_zero]
  exact funext (Fintype.linearIndependent_iff.mp ind a hz)

variable (L I)

/-- The Gram matrix of the selected rows. -/
def gramM : Matrix ↥I ↥I ℚ := Matrix.of fun i j => L i ⬝ᵥ L j

omit [DecidableEq ι] in
theorem gramM_mulVec (a : ↥I → ℚ) : (gramM L I).mulVec a = gram L I a := by
  funext i
  rw [gram_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- Elimination by minors: the solution of the Gram system is a ratio of
determinants of the selected rows. -/
def solve (v : ↥I → ℚ) : ↥I → ℚ := fun i => (gramM L I).cramer v i / (gramM L I).det

variable {L I}

theorem gramM_det_ne_zero (ind : LinearIndependent ℚ (fun i : I => L i)) :
    (gramM L I).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (gram_injective ind (by rw [← gramM_mulVec, hz]; simp))

theorem solve_spec (ind : LinearIndependent ℚ (fun i : I => L i)) (v : ↥I → ℚ) (i : ↥I) :
    ∑ j : I, solve L I v j * (L i ⬝ᵥ L j) = v i := by
  have hdet := gramM_det_ne_zero ind
  have key : (gramM L I).mulVec ((gramM L I).cramer v) = (gramM L I).det • v :=
    Matrix.mulVec_cramer _ _
  have h : ∑ j : I, (gramM L I).cramer v j * (L i ⬝ᵥ L j) = (gramM L I).det * v i := by
    have h2 := congrFun key i
    rw [Matrix.mulVec, dotProduct] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact sum_congr rfl fun j _ => mul_comm _ _
  unfold solve
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, h]
  field_simp

/-- Positive definiteness of the inverse at one selected row. The multiplier
of a row's own perturbation therefore never vanishes. -/
theorem solve_single_pos (ind : LinearIndependent ℚ (fun i : I => L i)) (i : ↥I) :
    0 < solve L I (Pi.single i 1) i := by
  set v := solve L I (Pi.single i 1) with hv
  have hgram : ∀ i' : ↥I, ∑ j : I, v j * (L i' ⬝ᵥ L j) = (Pi.single i (1 : ℚ) : ↥I → ℚ) i' := by
    intro i'
    rw [hv]
    exact solve_spec ind _ i'
  have hvi : v i = (∑ j : I, v j • L j) ⬝ᵥ (∑ j : I, v j • L j) := by
    rw [sum_dotProduct]
    have h : ∀ i' : ↥I, (v i' • L i') ⬝ᵥ (∑ j : I, v j • L j) =
        v i' * (Pi.single i (1 : ℚ) : ↥I → ℚ) i' := by
      intro i'
      rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]
      have : (∑ j : I, L i' ⬝ᵥ (v j • L j)) = ∑ j : I, v j * (L i' ⬝ᵥ L j) :=
        sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
      rw [this, hgram i']
    rw [sum_congr rfl fun i' _ => h i']
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun i' _ hne => by simp [hne])]
    simp
  have hne : v ≠ 0 := by
    intro h
    have := hgram i
    rw [h] at this
    simp at this
  have hzero : (∑ j : I, v j • L j) ≠ 0 := by
    intro h
    exact hne (funext (Fintype.linearIndependent_iff.mp ind v h))
  have hnn : 0 ≤ (∑ j : I, v j • L j) ⬝ᵥ (∑ j : I, v j • L j) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [hvi]
  exact hnn.lt_of_ne fun h => hzero (dotProduct_self_eq_zero.mp h.symm)

end Gram
end ThresholdCounting.Guard7
