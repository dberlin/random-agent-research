module

public import MarginLeverage
public import MarginGram

@[expose] public section

namespace MixedMargin.Frame

variable {ι : Type*} [Fintype ι]

theorem basis (U : Submodule ℝ (EuclideanSpace ℝ ι)) (w : ι → ℝ) :
    ∃ P : ι → Fin (Module.finrank ℝ (Leverage.image U w)) → ℝ,
      Gram.Ortho P ∧ (∀ i, ∑ u, P i u ^ 2 = Leverage.p U w i) ∧
      ∀ x : U, ∃ c : Fin (Module.finrank ℝ (Leverage.image U w)) → ℝ,
        ∀ i, w i * x.val i = ∑ u, P i u * c u := by
  let V := Leverage.image U w
  let b := stdOrthonormalBasis ℝ V
  let e := EuclideanSpace.basisFun ι ℝ
  let z := fun i => V.orthogonalProjectionOnto (e i)
  have coord (i : ι) (y : V) : inner ℝ (z i) y = y.val i := by
    rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm, EuclideanSpace.basisFun_inner]
  refine ⟨fun i u => inner ℝ (z i) (b u), ?_, fun i => b.sum_sq_inner_left (z i), ?_⟩
  · intro u v
    rw [← orthonormal_iff_ite.mp b.orthonormal u v, Submodule.coe_inner,
      ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (e i)]
    simp only [coord, e, EuclideanSpace.basisFun_inner]
  · intro x
    let y : V := ⟨Leverage.scale w x.val, x.val, x.property, rfl⟩
    refine ⟨fun u => inner ℝ (b u) y, fun i => ?_⟩
    rw [b.sum_inner_mul_inner, coord]
    rfl

end MixedMargin.Frame
