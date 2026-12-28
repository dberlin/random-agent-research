module

public import BoxPhase
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace SliceCore.Rect.Phase
open Finset

variable {F : Type} {V : Fin 3 → Type} [Field F] [∀ i, Fintype (V i)]
    (T : (∀ i, V i) → F)

/-- Contract the coefficient table against the three coordinate vectors.
An empty side gives the empty sum of trilinear maps. -/
def triCurried : (V 0 → F) →ₗ[F] (V 1 → F) →ₗ[F] (V 2 → F) →ₗ[F] F :=
  let p (i : Fin 3) (v : V i) : (V i → F) →ₗ[F] F := LinearMap.proj v
  ∑ y, T y • (p 0 (y 0)).smulRight ((p 1 (y 1)).smulRight (p 2 (y 2)))

theorem triCurried_eval (x : Inputs V F) :
    triCurried T (x 0) (x 1) (x 2) = eval T x := by
  simp only [triCurried, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul, eval, Fin.prod_univ_three, mul_assoc]

/-- On the standard coordinate vectors the form recovers the original entry. -/
theorem triCurried_single [∀ i, DecidableEq (V i)] (y : ∀ i, V i) :
    triCurried T (Pi.single (y 0) 1) (Pi.single (y 1) 1) (Pi.single (y 2) 1) = T y := by
  refine (triCurried_eval T (fun i => Pi.single (y i) 1)).trans ?_
  unfold eval
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp
  intro z _ h
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)

theorem triCurried_ne_zero (h : T ≠ 0) : triCurried T ≠ 0 := by
  classical
  intro hz
  apply h
  funext y
  simpa only [hz, LinearMap.zero_apply, Pi.zero_apply] using (triCurried_single T y).symm

#check triCurried
#print axioms triCurried
#check triCurried_eval
#print axioms triCurried_eval
#check triCurried_single
#print axioms triCurried_single
#check triCurried_ne_zero
#print axioms triCurried_ne_zero
end SliceCore.Rect.Phase
end
