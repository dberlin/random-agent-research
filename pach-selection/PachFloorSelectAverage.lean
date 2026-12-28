module

public import PachFloorSelectFiber

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Matrix
open scoped Classical

variable {k : ℕ} {η : Fin (k+1) → Type*} [∀ i, Fintype (η i)]
  (X : ∀ i, η i → Fin (k+1) → ℝ)
  (hd : ∀ J : ∀ i, η i, (Matrix.of fun i => X i (J i)).det ≠ 0)
  (p : ∀ i, η i → ℝ)

def starFailure (i : Fin (k+1)) : Set (∀ i, η i) :=
  {J | (frameChart X i J hd).starBad (p i) (J i)}

theorem star_dim (i : Fin (k+1)) : Fintype.card {l // l ≠ i} = k := by
  have e := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option,Fintype.card_fin] at e
  exact Nat.add_right_cancel e

include hd in
/-- The other rows completely specify the chart; the own index is then
resampled using its unaltered color law. -/
theorem star_conditional_lt (hk : 0 < k) (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (hp : ∀ i j, 0 < p i j) (i : Fin (k+1)) (J : ∀ i, η i) :
    (∑ j, p i j * (if Function.update J i j ∈ starFailure X hd p i then
      (Matrix.of fun l => X l (Function.update J i j l)).det^2 else 0)) <
      determinantFloor (k+1) / ((k:ℝ)+1) := by
  let C := chartCoordinates X i J hd
  have hr (l) : ‖chartRows X i J l‖ = 1 := chartRow_unit i _ (hu _ _)
  have h := (frameChart X i J hd).star_weight_lt (by rw [star_dim]; exact hk)
    (C.unit_images hr) (C.det_bounds hr) (p i) (fun j => (hp i j).le)
  rw [star_dim] at h
  have he (j : η i) : (Matrix.of fun l => X l (Function.update J i j l)).det^2 =
      (|(frameChart X i J hd).B.det| / (frameChart X i J hd).height j)^2 := by
    rw [← sq_abs,frameChart_det X hd hu i,frameChart_update,Function.update_self]
  simpa only [starFailure,Set.mem_ofPred_eq,frameChart_update,Function.update_self,he] using h

/-- Each color costs strictly less than its share of the determinant floor. -/
theorem star_failure_lt [∀ i, Nonempty (η i)] (hk : 0 < k) (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) (i : Fin (k+1)) :
    (∑ J, if J ∈ starFailure X hd p i then frameWeight p X J else 0) <
      determinantFloor (k+1) / ((k:ℝ)+1) := by
  classical
  let f := fun J : ∀ i, η i => if J ∈ starFailure X hd p i then
      (Matrix.of fun l => X l (J l)).det^2 else 0
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α := ∀ i, η i)) (fun J _ =>
    mul_lt_mul_of_pos_left (star_conditional_lt X hd p hk hu hp i J)
      (show 0 < ∏ l, p l (J l) from prod_pos fun l _ => hp l _))
  rw [sum_frameProduct_resample i (hs i) f,← sum_mul,sum_frameProduct hs,one_mul] at h
  simpa only [f,mul_ite,mul_zero,frameWeight] using h

#check star_conditional_lt
#check star_failure_lt
#print axioms star_conditional_lt
#print axioms star_failure_lt

end PachSelection
