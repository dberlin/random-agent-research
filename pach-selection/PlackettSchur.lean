module

public import PlackettPath

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix
variable {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]

lemma schur_blocks (A : Matrix κ κ ℝ) (B : Matrix κ τ ℝ) (C : Matrix τ κ ℝ)
    (D : Matrix τ τ ℝ) (pd : (fromBlocks A B C D).PosDef) :
    A.PosDef ∧ (D - C * A⁻¹ * B).PosDef ∧
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det ∧
    (fromBlocks A B C D)⁻¹.toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
  have pa : A.PosDef := pd.submatrix Sum.inl_injective
  let _ := pa.isUnit.invertible
  let _ := pd.isUnit.invertible
  have hs : IsUnit (D - C * ⅟A * B) := isUnit_fromBlocks_iff_of_invertible₁₁.mp pd.isUnit
  let _ := hs.invertible
  have low : (fromBlocks A B C D)⁻¹.toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
    rw [← invOf_eq_nonsing_inv (fromBlocks A B C D),invOf_fromBlocks₁₁_eq,
      toBlocks_fromBlocks₂₂,invOf_eq_nonsing_inv,invOf_eq_nonsing_inv A]
  have p : (fromBlocks A B C D)⁻¹.toBlocks₂₂.PosDef := pd.inv.submatrix Sum.inr_injective
  rw [low] at p
  rw [invOf_eq_nonsing_inv] at hs
  have pc := p.inv
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)] at pc
  exact ⟨pa,pc,by rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv],low⟩

lemma reindexed_schur {«λ'» : Type} [Fintype «λ'»] [DecidableEq «λ'»]
    {M : Matrix «λ'» «λ'» ℝ} (pd : M.PosDef) (e : κ ⊕ τ ≃ «λ'»)
    (A : Matrix κ κ ℝ) (B : Matrix κ τ ℝ) (C : Matrix τ κ ℝ) (D S : Matrix τ τ ℝ)
    (h : M.submatrix e e = fromBlocks A B C D) (eq : D - C * A⁻¹ * B = S) :
    A.PosDef ∧ S.PosDef ∧ M.det = A.det * S.det ∧
    (∀ i j, M⁻¹ (e (.inr i)) (e (.inr j)) = S⁻¹ i j) := by
  have pos := pd.submatrix e.injective
  rw [h] at pos
  have data := schur_blocks A B C D pos
  rw [eq,← h,det_submatrix_equiv_self,inv_submatrix_equiv] at data
  exact ⟨data.1,data.2.1,data.2.2.1,fun i j => congrArg (fun N : Matrix τ τ ℝ => N i j) data.2.2.2⟩

end PachSelection.Orthant.Flux
