module

public import PachFacetSmall

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Matrix MeasureTheory
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Simultaneous permutation of an arbitrary covariance block and the
coordinates in its orthant integral. No definiteness premise is needed. -/
theorem probability_reindex {I : Finset ι} {J : Finset κ} {A : ArrayOn ι} {B : ArrayOn κ}
    (e : ↥I ≃ ↥J) (he : ∀ i j : ↥I, A i.val j.val = B (e i).val (e j).val) :
    probability I A = probability J B := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ↥J => ℝ) e
  have hx (x : ↥I → ℝ) (i : ↥I) : E x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ↥J => ℝ) e x i
  have hvol : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ↥J => ℝ) e
  have hm : block I A = (block J B).submatrix e e := by ext i j; exact he i j
  have hinv (i j : ↥I) : (block I A)⁻¹ i j = (block J B)⁻¹ (e i) (e j) := by
    rw [hm, inv_submatrix_equiv]
    rfl
  have hk (x : ↥I → ℝ) : kernel I A x = kernel J B (E x) := by
    have hv (i : ↥I) : ((block I A)⁻¹ *ᵥ x) i = ((block J B)⁻¹ *ᵥ E x) (e i) := by
      change (∑ j, (block I A)⁻¹ i j * x j) = ∑ j, (block J B)⁻¹ (e i) j * E x j
      rw [← e.sum_comp (fun j => (block J B)⁻¹ (e i) j * E x j)]
      simp only [hinv, hx]
    have hq : x ⬝ᵥ ((block I A)⁻¹ *ᵥ x) = E x ⬝ᵥ ((block J B)⁻¹ *ᵥ E x) := by
      unfold dotProduct
      rw [← e.sum_comp (fun i => E x i * ((block J B)⁻¹ *ᵥ E x) i)]
      simp only [hv, hx]
    rw [kernel, kernel, hq]
  have hprod (x : ↥I → ℝ) : (∏ i, if 0 < x i then (1:ℝ) else 0) =
      ∏ j, if 0 < E x j then (1:ℝ) else 0 := by
    rw [← e.prod_comp (fun j => if 0 < E x j then (1:ℝ) else 0)]
    simp only [hx]
  unfold probability
  rw [← hvol.integral_comp' (kernel J B), ← hvol.integral_comp'
    (fun x => (∏ j, if 0 < x j then (1:ℝ) else 0) * kernel J B x)]
  simp only [hk, hprod]

end PachSelection.Orthant

namespace PachSelection.FacetWeights

variable {n : ℕ}
local notation "ι" => Fin (n+2)

/-- The regular comparator depends on codimension, not the face labels. -/
theorem regularAngle_eq {I J : Finset ι} (h : I.card = J.card) :
    regularAngle I = regularAngle J := by
  let e : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using h)
  refine Orthant.probability_reindex e ?_
  intro i j
  by_cases hij : i = j
  · subst j; simp [regular]
  · have h₁ : i.val ≠ j.val := fun h' => hij (Subtype.ext h')
    have h₂ : (e i).val ≠ (e j).val := fun h' => hij (e.injective (Subtype.ext h'))
    simp only [regular, ite_eq_right h₁, ite_eq_right h₂]

end PachSelection.FacetWeights
