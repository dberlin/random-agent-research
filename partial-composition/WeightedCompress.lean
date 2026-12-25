module
public import WeightedSpan
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace PartialComposition.Weighted
noncomputable section

/-- Take orthonormal coordinates on the image of the dual evaluation map,
then pad with zero functions to the dimension of the original space. -/
theorem compress_squares {Ω J : Type} [Fintype J] (V : Submodule ℝ (Ω → ℝ))
    [Module.Finite ℝ V] (p : J → Ω → ℝ) (hp : ∀ j, p j ∈ V) :
    ∃ q : Fin (Module.finrank ℝ V) → Ω → ℝ, (∀ k, q k ∈ V) ∧
      ∀ z, ∑ k, q k z ^ 2 = ∑ j, p j z ^ 2 := by
  classical
  let T : Module.Dual ℝ V →ₗ[ℝ] EuclideanSpace ℝ J :=
    (EuclideanSpace.equiv J ℝ).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.pi fun j => Module.Dual.eval ℝ V ⟨p j, hp j⟩)
  let x : Ω → T.range := fun z => T.rangeRestrict ((LinearMap.proj z).comp V.subtype)
  have hx (z : Ω) (j : J) : (x z).val j = p j z := rfl
  let b := stdOrthonormalBasis ℝ T.range
  let r := fun k z => (b.repr (x z)) k
  have hr (k) : r k ∈ V := by
    have eq : r k = ∑ j, (b k).val j • p j := by
      funext z
      simp only [r, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
        PiLp.inner_apply, Real.inner_apply, hx, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [eq]
    exact V.sum_mem fun j _ => V.smul_mem _ (hp j)
  have hs (z : Ω) : ∑ k, r k z ^ 2 = ∑ j, p j z ^ 2 := by
    have h : ‖b.repr (x z)‖ ^ 2 = ‖(x z).val‖ ^ 2 := by rw [b.repr.norm_map]; rfl
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hx, r] using h
  have dim : Module.finrank ℝ T.range ≤ Module.finrank ℝ V :=
    T.finrank_range_le.trans_eq Subspace.dual_finrank_eq
  suffices ∀ n, Module.finrank ℝ T.range ≤ n → ∃ q : Fin n → Ω → ℝ,
      (∀ k, q k ∈ V) ∧ ∀ z, ∑ k, q k z ^ 2 = ∑ j, p j z ^ 2 from this _ dim
  intro n hn
  induction hn with
  | refl => exact ⟨r, hr, hs⟩
  | step _ ih =>
    obtain ⟨q, hq, heq⟩ := ih
    refine ⟨Fin.snoc q 0, ?_, fun z => ?_⟩
    · intro k
      induction k using Fin.lastCases <;> simp [hq, V.zero_mem]
    · rw [Fin.sum_univ_castSucc]
      simp [heq]

#check compress_squares
#print axioms compress_squares

end
end PartialComposition.Weighted
