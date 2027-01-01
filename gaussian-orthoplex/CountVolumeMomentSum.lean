module

public import VolumeMomentSum

@[expose] public section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem sum_uniform_rows {K : Set E} {u : I → E} {θ : I → ℝ}
    (hint : ∀ i, IntegrableOn (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) K volume)
    (hv : ∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0)
    (htight : ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2) :
    (∑ i, θ i * uniformRow K (u i)) = ∫ x in K, ‖x‖ ^ 2 := by
  let f (i : I) (x : E) := θ i * (⟪u i, x⟫ ^ 2 + ⟪u i, x⟫)
  have hi (i : I) : Integrable (f i) (volume.restrict K) := Integrable.const_mul (hint i) (θ i)
  have he (x : E) : (∑ i, f i x) = ‖x‖ ^ 2 := by
    simp only [f, mul_add, Finset.sum_add_distrib, hv, add_zero]
    refine Eq.trans ?_ (htight x)
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
  calc
    _ = ∑ i, ∫ x in K, f i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_const_mul (θ i) (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫)).symm
    _ = ∫ x in K, ∑ i, f i x := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall he)

end GaussianOrthoplex.Count
