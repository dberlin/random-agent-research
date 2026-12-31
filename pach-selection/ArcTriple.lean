module

public import ArcLaw

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open Real MeasureTheory Orthant Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype κ] {i j k : ι}

lemma balance (w : ι → κ → ℝ) (hw : ∀ t, w t ⬝ᵥ w t = 1)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    chance {i,j,k} w + chance {i,j,k} w + drop (w i) (w j) +
      drop (w j) (w k) + drop (w k) (w i) = 1 := by
  have _ : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  let I := ({i,j,k} : Finset ι)
  have eq : chance I (-w) = chance I w := chance_congr _ (by
    funext a b
    simp only [gram,Pi.neg_apply,neg_dotProduct,dotProduct_neg,neg_neg])
  have nz (a) : w a ≠ 0 := by
    intro h
    have e := hw a
    simp [h] at e
  have c (a b) : Integrable (cut (w a) (w b)) (iid κ) := mask_integrable _ _
  have m := mask_integrable I w
  have n := mask_integrable I (-w)
  have e : (∫ x, mask I w x + mask I (-w) x + cut (w i) (w j) x +
      cut (w j) (w k) x + cut (w k) (w i) x ∂iid κ) = 1 := by
    calc
      _ = ∫ _ : κ → ℝ, (1:ℝ) ∂iid κ := by
        apply integral_congr_ae
        filter_upwards [row_nonzero_ae _ (nz i),row_nonzero_ae _ (nz j),row_nonzero_ae _ (nz k)]
          with x a b d
        exact cycle_masks hij hki hkj w x a b d
      _ = 1 := by simp
  have pairInt : Integrable (fun x => mask I w x + mask I (-w) x) (iid κ) := m.add n
  have threeInt : Integrable (fun x => mask I w x + mask I (-w) x + cut (w i) (w j) x)
      (iid κ) := pairInt.add (c i j)
  have fourInt : Integrable (fun x => mask I w x + mask I (-w) x +
      cut (w i) (w j) x + cut (w j) (w k) x) (iid κ) := threeInt.add (c j k)
  rw [integral_add fourInt (c k i),integral_add threeInt (c j k),
    integral_add pairInt (c i j),integral_add m n] at e
  change chance I w + chance I (-w) + drop (w i) (w j) + drop (w j) (w k) + drop (w k) (w i) = 1 at e
  rwa [eq] at e

/-- The exact formula also holds for singular Gram matrices because
    no density or matrix derivative in the three projected coordinates
    was used. -/
theorem triple (w : ι → κ → ℝ) (hw : ∀ t, w t ⬝ᵥ w t = 1)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    π*(8*chance {i,j,k} w - 1) =
      2*(arcsin (w i ⬝ᵥ w j) + arcsin (w i ⬝ᵥ w k) + arcsin (w j ⬝ᵥ w k)) := by
  have a := transition (hw i) (hw j)
  have b := transition (hw j) (hw k)
  have d := transition (hw k) (hw i)
  rw [dotProduct_comm (w k) (w i)] at d
  simp only [arccos_eq_pi_div_two_sub_arcsin] at a b d
  linarith only [a,b,d,congrArg (π * ·) (balance w hw hij hki hkj)]

end PachSelection.Spherical.Arc
