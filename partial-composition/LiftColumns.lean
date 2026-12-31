module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset
open scoped Classical

/-- Coordinate functions of an orthonormal basis of the column span.
    The column coordinates preserve energy exactly, including rank zero. -/
theorem columns {X Y : Type} [Fintype X] [Fintype Y] (R : Matrix X Y ℝ) :
    ∃ n : ℕ, n = R.rank ∧ ∃ (U : Fin n → X → ℝ) (W : Fin n → Y → ℝ),
      (∀ x y, R x y = ∑ t, U t x * W t y) ∧
      (∀ t, ∑ x, (U t x)^2 = 1) ∧ ∀ y, ∑ t, (W t y)^2 = ∑ x, (R x y)^2 := by
  let e := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  let S := Submodule.span ℝ (Set.range R.col)
  let T : Submodule ℝ (EuclideanSpace ℝ X) := S.map e.toLinearMap
  let v (y : Y) : T := ⟨e (R.col y),Submodule.mem_map.mpr
    ⟨R.col y,Submodule.subset_span (Set.mem_range_self y),rfl⟩⟩
  have val (x y) : (v y).val x = R x y := rfl
  let b := stdOrthonormalBasis ℝ T
  refine ⟨Module.finrank ℝ T,(e.finrank_map_eq S).trans (Matrix.rank_eq_finrank_span_cols R).symm,
    fun t x => (b t).val x,fun t y => b.repr (v y) t,?_,?_,?_⟩
  · intro x y
    let coord : T →ₗ[ℝ] ℝ := (LinearMap.proj x).comp (e.symm.toLinearMap.comp T.subtype)
    have h := congrArg coord (b.sum_repr (v y))
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    exact h.symm.trans (sum_congr rfl fun t _ => mul_comm (b.repr (v y) t) (coord (b t)))
  · intro t
    have h : ‖(b t).val‖ = 1 := b.orthonormal.1 t
    have h2 := congrArg (fun a : ℝ => a^2) h
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,one_pow] using h2
  · intro y
    have h : ‖b.repr (v y)‖ ^ 2 = ‖(v y).val‖ ^ 2 := by rw [b.repr.norm_map]; rfl
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,val] using h

end PartialComposition.Pattern
