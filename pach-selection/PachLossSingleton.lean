module

public import PachLossMoment

/-! Retaining one row per colour needs no determinant approximation. -/
@[expose] public section
namespace PachSelection
open Classical Finset Matrix

/-- Every nonsingular choice works. The common vector is the sum of the
chosen rows and the retained mass is computed in the original laws. -/
theorem singleton_retention {d : ℕ} (hd : 0 < d) {p : Fin d → Fin d → ℝ}
    (hp : ∀ i j, p i j = (d : ℝ)⁻¹) (X : Fin d → Fin d → Fin d → ℝ)
    (J : Fin d → Fin d) (hJ : (Matrix.of fun i => X i (J i)).det ≠ 0) :
    let T := fun i => ({J i} : Finset (Fin d))
    (∀ i, ∑ j ∈ T i, p i j = 1/(d : ℝ)) ∧
    ∃ r : Fin d → ℝ, r ≠ 0 ∧ ∀ K : Fin d → Fin d, (∀ i, K i ∈ T i) →
      ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => X i (K i)) = r := by
  intro T
  let D := Matrix.of fun i => X i (J i)
  let w : Fin d → ℝ := fun _ => 1
  refine ⟨fun i => by simp [T,hp,one_div],w ᵥ* D,?_,?_⟩
  · intro eq
    have hu := D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hJ)
    have zero : w = 0 := vecMul_injective_of_isUnit hu (eq.trans (zero_vecMul D).symm)
    exact one_ne_zero (α:=ℝ) (congrFun zero ⟨0,hd⟩)
  · intro K hK
    have eq : K = J := funext fun i => mem_singleton.mp (hK i)
    subst K
    exact ⟨w,fun _ => zero_lt_one,rfl⟩

#check singleton_retention
#print axioms singleton_retention
end PachSelection
