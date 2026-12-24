module

public import JointRatio
public import JointDescent

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule MvPolynomial
open scoped MonomialOrder

variable {k X I J σ : Type} [Field k] [Fintype I]
local notation "E" => FractionRing (MvPolynomial σ k)

/-- Constant matrices act on the common top coefficients even when the top
term cancels in some or all output coordinates. -/
private theorem initial_map (m : MonomialOrder σ) (A : Matrix X I k)
    (U : Submodule E (I → E)) (B : Submodule E (X → E))
    (sub : U.map (A.map (algebraMap k E)).mulVecLin ≤ B) :
    (initialSpace m U).map A.mulVecLin ≤ initialSpace m B := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro v ⟨p, d, hp, dp, cp⟩
  change A.mulVecLin v ∈ initialSpace m B
  apply subset_span (s := tops m B)
  refine ⟨fun x => ∑ i, A x i • p i, d, ?_, ?_, ?_⟩
  · apply sub
    refine ⟨_, hp, ?_⟩
    funext x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      smul_eq_C_mul, map_sum, map_mul, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) E,
      MvPolynomial.algebraMap_eq]
  · intro x
    exact m.degree_sum_le.trans (Finset.sup_le fun i _ => m.degree_smul_le.trans (dp i))
  · intro x
    simp only [coeff_sum, smul_eq_C_mul, coeff_C_mul, cp, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct]

theorem pencil_price [Fintype X] (m : MonomialOrder σ) (A : J → Matrix X I k) (e : ℕ)
    (price : Price (fun j => (A j).mulVecLin) e) :
    Price (fun j => ((A j).map (algebraMap k E)).mulVecLin) e := by
  intro U B sub
  rw [← finrank_initialSpace m U, ← finrank_initialSpace m B]
  exact price _ _ fun j => initial_map m (A j) U B (sub j)

variable [Fintype X] [Fintype J]

/-- One coefficient per supplied matrix, over a rational function field. -/
def pencil (A : J → Matrix X I k) : Matrix X I (MvPolynomial J k) :=
  Matrix.of fun x i => ∑ j, MvPolynomial.X j * C (A j x i)

def genericRank (A : J → Matrix X I k) : ℕ :=
  ((pencil A).map (algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)))).rank

def evaluatePencil {F : Type} [Field F] [Algebra k F] (A : J → Matrix X I k) (c : J → F) :
    Matrix X I F := Matrix.of fun x i => ∑ j, c j * algebraMap k F (A j x i)

/-- A surviving minor after evaluation was nonzero before evaluation. -/
theorem rank_evaluate_le {F : Type} [Field F] [Algebra k F] (A : J → Matrix X I k) (c : J → F) :
    (evaluatePencil A c).rank ≤ genericRank A := by
  let f : MvPolynomial J k →+* F := (aeval c).toRingHom
  have eq : evaluatePencil A c = (pencil A).map f := by
    ext x i
    simp [evaluatePencil, pencil, f]
  rw [eq]
  unfold genericRank
  apply Paired.rank_le_of_minors
  intro L _ _ u v h
  rw [← RingHom.map_det_submatrix] at h ⊢
  intro hz
  have zero := IsFractionRing.injective (MvPolynomial J k) (FractionRing (MvPolynomial J k))
    (hz.trans (map_zero _).symm)
  exact h (by rw [zero, map_zero])

#check pencil_price
#print axioms pencil_price
#check rank_evaluate_le
#print axioms rank_evaluate_le
end SliceCore.Block.JointKernel
