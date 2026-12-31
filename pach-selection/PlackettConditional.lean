module

public import PlackettPivots

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

private def principal (A : ArrayOn ι) (i j : ↥I) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A i i,A i j;A j i,A j j]

private def post (A : ArrayOn ι) (i j : ↥I) : Matrix (Fin 2) ↥(remaining i j) ℝ :=
  Matrix.of fun a k => A (leftIndex i j a) k

private def prior (A : ArrayOn ι) (i j : ↥I) : Matrix ↥(remaining i j) (Fin 2) ℝ :=
  Matrix.of fun k a => A k (leftIndex i j a)

private lemma decompose (A : ArrayOn ι) (i j : ↥I) (ne : i ≠ j) :
    (block I A).submatrix (pivot i j ne) (pivot i j ne) =
      fromBlocks (principal A i j) (post A i j) (prior A i j) (block (remaining i j) A) := by
  ext (a|a) (b|b)
  · fin_cases a <;> fin_cases b <;> rfl
  · rfl
  · rfl
  · rfl

private lemma cross_entry {τ : Type} (a b d : ℝ) (B : Matrix (Fin 2) τ ℝ)
    (C : Matrix τ (Fin 2) ℝ) (k l : τ) :
    (C * (!![a,b;b,d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * B) k l =
      ((d*C k 0-b*C k 1)*B 0 l+(a*C k 1-b*C k 0)*B 1 l)/(a*d-b^2) := by
  rw [Matrix.inv_def,det_fin_two_of,adjugate_fin_two_of,Ring.inverse_eq_inv]
  simp [Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,sq]
  ring

private lemma subtract (p : Positive I A) (i j : ↥I) :
    block (remaining i j) A - prior A i j * (principal A i j)⁻¹ * post A i j =
      block (remaining i j) (conditional A i j) := by
  ext k l
  have hij := p.1 j j.property i i.property
  have hl := rest_subset _ _ _ l.property
  change A k l - (prior A i j * (principal A i j)⁻¹ * post A i j) k l = conditional A i j k l
  rw [principal,hij,cross_entry]
  change A k l - ((A j j * A k i - A i j * A k j) * A i l +
    (A i i * A k j - A i j * A k i) * A j l) / pairDet A i j = conditional A i j k l
  rw [p.1 i i.property l hl,p.1 j j.property l hl]
  rfl

/-- The zero face carries exactly the Gaussian precision of the public
    Schur complement. No bound on off-diagonal entries is needed. -/
theorem conditioning (p : Positive I A) (i j : ↥I) (ne : i ≠ j) :
    0 < pairDet A i j ∧ (block (remaining i j) (conditional A i j)).PosDef ∧
    (block I A).det = pairDet A i j * (block (remaining i j) (conditional A i j)).det ∧
    ∀ k l, (block I A)⁻¹ (pivot i j ne (.inr k)) (pivot i j ne (.inr l)) =
      (block (remaining i j) (conditional A i j))⁻¹ k l := by
  obtain ⟨pa,ps,e,h⟩ := reindexed_schur (block_posDef p) (pivot i j ne) _ _ _ _ _
    (decompose A i j ne) (subtract p i j)
  have det : (principal A i j).det = pairDet A i j := by
    rw [principal,det_fin_two_of,p.1 j j.property i i.property,pairDet,sq]
  rw [det] at e
  exact ⟨pa.det_pos.trans_eq det,ps,e,h⟩

end PachSelection.Orthant.Flux
