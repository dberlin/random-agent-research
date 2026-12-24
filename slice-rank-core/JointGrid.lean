module

public import JointRestricted
public import GenericGrid

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y J : Type} [Field F] {q : ℕ}

/-- Read the specified entries of a compressed matrix. -/
def sample (S : Finset (Fin q × Fin q)) :
    (Fin q → Fin q → F) →ₗ[F] (↥S → F) :=
  LinearMap.pi fun p : ↥S => coord p.val

/-- A single pair of maps over the prescribed subfield maximizes every sampled
image dimension, even against pairs over the full field. The same space may
occur with different sample sets. -/
theorem common_sample_rank [Finite X] [Finite Y] [Finite J]
    (B : Subfield F) [Infinite B] (W : J → Submodule F (X → Y → F))
    (S : J → Finset (Fin q × Fin q)) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      (∀ u : X → F, (∀ x, u x ∈ B) → ∀ i, P u i ∈ B) ∧
      (∀ v : Y → F, (∀ y, v y ∈ B) → ∀ i, Q v i ∈ B) ∧
      ∀ j (P' : (X → F) →ₗ[F] (Fin q → F)) (Q' : (Y → F) →ₗ[F] (Fin q → F)),
        finrank F ((W j).map ((sample (S j)).comp (compressPair P' Q'))) ≤
          finrank F ((W j).map ((sample (S j)).comp (compressPair P Q))) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let σ := (Fin q × X) ⊕ (Fin q × Y)
  let A (z : σ → F) := Matrix.toLin' (Matrix.of fun i x => z (.inl (i,x)))
  let D (z : σ → F) := Matrix.toLin' (Matrix.of fun i y => z (.inr (i,y)))
  let b j := finBasis F (W j)
  let M (j : J) : Matrix (↥(S j)) (Fin (finrank F (W j))) (MvPolynomial σ F) :=
    Matrix.of fun p k => ∑ y, MvPolynomial.X (.inr (p.val.2,y)) *
      ∑ x, MvPolynomial.X (.inl (p.val.1,x)) * MvPolynomial.C ((b j k).val x y)
  have specialize (j : J) (z : σ → F) :
      ((M j).map (MvPolynomial.eval z)).rank =
        finrank F ((W j).map ((sample (S j)).comp (compressPair (A z) (D z)))) := by
    let L := ((sample (S j)).comp (compressPair (A z) (D z))).domRestrict (W j)
    have cols : ((M j).map (MvPolynomial.eval z)).col = L ∘ b j := by
      funext k p
      change MvPolynomial.eval z (M j p k) =
        ∑ y, z (.inr (p.val.2,y)) * ∑ x, z (.inl (p.val.1,x)) * (b j k).val x y
      simp only [M, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [Matrix.rank_eq_finrank_span_cols, cols, Set.range_comp, ← Submodule.map_span,
      (b j).span_eq, Submodule.map_top, LinearMap.range_domRestrict]
  obtain ⟨u,hu⟩ := generic_grid B (R := fun j => ↥(S j))
    (C := fun j => Fin (finrank F (W j))) M
  let z : σ → F := fun i => u i
  refine ⟨A z, D z, fun v hv i => ?_, fun v hv i => ?_, fun j P' Q' => ?_⟩
  · exact B.sum_mem fun x _ => B.mul_mem (u (.inl (i,x))).property (hv x)
  · exact B.sum_mem fun y _ => B.mul_mem (u (.inr (i,y))).property (hv y)
  · let w : σ → F := Sum.elim (Function.uncurry (LinearMap.toMatrix' P'))
      (Function.uncurry (LinearMap.toMatrix' Q'))
    have left : A w = P' := Matrix.toLin'_toMatrix' P'
    have right : D w = Q' := Matrix.toLin'_toMatrix' Q'
    have h := hu j w
    rw [specialize, specialize, left, right] at h
    exact h

#check common_sample_rank
#print axioms common_sample_rank
end SliceCore.Block.JointKernel
