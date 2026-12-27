module

public import MarginLeverage
public import MarginProjection

@[expose] public section

namespace MixedMargin.Matrix

variable {ι : Type*} [Fintype ι]

theorem matrix (U : Submodule ℝ (EuclideanSpace ℝ ι)) (w : ι → ℝ) :
    ∃ Q : ι → ι → ℝ, Projection.IsProjection Q ∧ (∀ i, Q i i = Leverage.p U w i) ∧
      ∀ x : U, ∀ k, ∑ i, Q k i * (w i * x.val i) = w k * x.val k := by
  let V := Leverage.image U w
  let b (i : ι) := V.orthogonalProjectionOnto (EuclideanSpace.basisFun ι ℝ i)
  let Q (i j : ι) := (b j).val i
  have coord (y : V) (i : ι) : inner ℝ y (b i) = y.val i := by
    unfold b
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm,
      EuclideanSpace.basisFun_inner]
  have symm (i j : ι) : Q i j = Q j i := by
    unfold Q
    rw [← coord, real_inner_comm, coord]
  have fixed (y : V) (k : ι) : ∑ i, Q k i * y.val i = y.val k := by
    rw [← coord y k, real_inner_comm]
    change _ = inner ℝ (b k).val y.val
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [symm k i, Real.inner_apply]
  refine ⟨Q, ⟨symm, fun i k => fixed (b k) i⟩, ?_, ?_⟩
  · exact fun i => (coord (b i) i).symm.trans (real_inner_self_eq_norm_sq (b i))
  · exact fun x k => fixed ⟨Leverage.scale w x.val, x.val, x.property, rfl⟩ k

end MixedMargin.Matrix
