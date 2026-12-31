module

public import PachSphericalRows
public import PachCommonFactor

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Orthant Finset MeasureTheory Real
variable {n : ℕ}

/-- The ambient dimension here is one greater than the number of tests.
The common coordinate and all the individual coordinates are independent. -/
def commonRows (a b : ℝ) (i : Fin n) : Fin (n+1) → ℝ :=
  Fin.cons a (Pi.single i b)

lemma common_eval (a b : ℝ) (i : Fin n) (x : Fin (n+1) → ℝ) :
    commonRows a b i ⬝ᵥ x = a*x 0 + b*x i.succ := by
  simp [dotProduct,Fin.sum_univ_succ,commonRows,Pi.single_apply,ite_mul]

lemma common_gram {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (i j : Fin n) :
    gram (commonRows (√r) (√(1-r))) i j = if i=j then 1 else r := by
  rw [gram,common_eval]
  by_cases he : i = j
  · subst j
    simp only [commonRows,Fin.cons_zero,Fin.cons_succ,Pi.single_eq_same,ite_true,← sq,
      sq_sqrt hr,sq_sqrt (sub_nonneg.mpr hr'.le)]
    ring
  · simp [commonRows,he,← sq,sq_sqrt hr]

lemma mask_integrable {ι κ : Type} [Fintype κ] (I : Finset ι) (u : ι → κ → ℝ) :
    Integrable (mask I u) (iid κ) := by
  have : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  exact (integrable_const (1:ℝ)).mono' (mask_measurable I u).aestronglyMeasurable
    (ae_of_all _ (mask_le I u))

lemma integrate_first {f : (Fin (n+1) → ℝ) → ℝ} (hi : Integrable f (iid (Fin (n+1)))) :
    (∫ x, f x ∂iid (Fin (n+1))) = ∫ z, ∫ y, f (Fin.cons z y) ∂iid (Fin n) ∂standard := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => standard) 0).symm
  unfold iid at *
  rw [← h.integral_comp']
  refine (integral_prod _ (h.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero]
  rfl

lemma conditional_product (a b z : ℝ) (hb : 0 < b) (I : Finset (Fin n)) :
    (∫ y, mask I (commonRows a b) (Fin.cons z y) ∂iid (Fin n)) =
      (factor (a/b)).T z ^ I.card := by
  let g (i : Fin n) (t : ℝ) := if i ∈ I then (if 0 < a*z+b*t then (1:ℝ) else 0) else 1
  have he (y : Fin n → ℝ) : mask I (commonRows a b) (Fin.cons z y) = ∏ i, g i (y i) := by
    simp only [mask,common_eval,Fin.cons_zero,Fin.cons_succ,g,prod_ite_mem,univ_inter]
  have hi (i : Fin n) : (∫ x, g i x ∂standard) = if i ∈ I then (factor (a/b)).T z else 1 := by
    by_cases h : i ∈ I
    · simp only [g,ite_eq_left h,conditional_success a b z hb]
    · simp [g,h]
  simp only [he,iid,integral_fintype_prod_eq_prod g,hi,prod_ite_mem,univ_inter,prod_const]

theorem common_chance (I : Finset (Fin n)) (a b : ℝ) (hb : 0 < b) :
    chance I (commonRows a b) = (factor (a/b)).moment I.card := by
  rw [chance,integrate_first (mask_integrable I (commonRows a b))]
  exact integral_congr_ae (ae_of_all _ fun z => conditional_product a b z hb I)

/-- In particular, the volume and all deletion volumes of any regular
system are moments of one and the same symmetric factor. -/
theorem regular_chance {κ : Type} [Fintype κ] (I : Finset (Fin n))
    {u : Fin n → κ → ℝ} (hu : LinearIndependent ℝ u) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (he : ∀ i j, gram u i j = if i=j then 1 else r) :
    chance I u = (factor (√r / √(1-r))).moment I.card := by
  rw [independent_chance I hu,← common_chance I (√r) (√(1-r)) (sqrt_pos.mpr (by linarith))]
  symm
  exact chance_eq I (gram_positive I hu) (funext fun i => funext fun j =>
    (common_gram hr hr' i j).trans (he i j).symm)

end PachSelection.Spherical
