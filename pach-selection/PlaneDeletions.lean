module

public import PlaneExtremes
public import PachClusterBound

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Matrix MeasureTheory ProbabilityTheory Orthant
variable {n : ℕ} {κ : Type} [Fintype κ]
local notation "ι" => Fin n

private lemma sign_symmetry (κ : Type) [Fintype κ] : (iid κ).map (fun x => -x) = iid κ := by
  have h : standard.map (fun x : ℝ => -x) = standard := by simp [standard,gaussianReal_map_neg]
  have hp := Measure.pi_map_pi (μ:=fun _ : κ => standard) (f:=fun _ x => -x)
    (fun _ => measurable_neg.aemeasurable)
  simp only [h] at hp
  exact hp

lemma halfspace_le (u : ι → κ → ℝ) (k : ι) : chance {k} u ≤ 1/2 := by
  let f := mask {k} u
  have hi : Integrable f (iid κ) := mask_integrable _ _
  have e : ∫ x, f (-x) ∂iid κ = ∫ x, f x ∂iid κ := by
    rw [← integral_map (measurable_neg.aemeasurable) (mask_measurable {k} u).aestronglyMeasurable,
      sign_symmetry]
  have h : MeasurePreserving (fun x => -x) (iid κ) (iid κ) := ⟨measurable_neg,sign_symmetry κ⟩
  have hi' : Integrable (fun x => f (-x)) (iid κ) := h.integrable_comp_of_integrable hi
  have hμ : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  have he : (∫ x, f x + f (-x) ∂iid κ) ≤ ∫ _ : κ → ℝ, (1:ℝ) ∂iid κ := by
    refine integral_mono (hi.add hi') (integrable_const _) (fun x => ?_)
    change f x + f (-x) ≤ 1
    simp only [f,mask,prod_singleton,dotProduct_neg]
    split_ifs <;> linarith
  rw [integral_add hi hi',e,integral_const,probReal_univ,one_smul] at he
  change (∫ x, f x ∂iid κ) ≤ 1/2
  linarith

private lemma sign_indicator (I : Finset ι) (u : ι → κ → ℝ) (x : κ → ℝ) :
    mask I u x = if ∀ i ∈ I, 0 < u i ⬝ᵥ x then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun i hi => ite_eq_left (h i hi)
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact prod_eq_zero hi (ite_eq_right (not_lt.mpr hx))

lemma deletion_pair (u : ι → κ → ℝ) {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    deletion u i + deletion u j ≤ chance univ u + 1/2 := by
  refine le_trans ?_ (add_le_add le_rfl (halfspace_le u k))
  unfold deletion chance
  rw [← integral_add (mask_integrable _ u) (mask_integrable _ u),
    ← integral_add (mask_integrable _ u) (mask_integrable _ u)]
  refine integral_mono ((mask_integrable _ u).add (mask_integrable _ u))
    ((mask_integrable _ u).add (mask_integrable _ u)) (fun x => ?_)
  simp only [sign_indicator,mem_erase,mem_univ,mem_singleton,and_true,forall_eq]
  split_ifs <;> first | norm_num1; done | grind

lemma other_deletion (u : ι → κ → ℝ) {i j : ι}
    (extremes : ∀ x, 0 < u i ⬝ᵥ x → 0 < u j ⬝ᵥ x → ∀ k, 0 < u k ⬝ᵥ x)
    {k : ι} (hki : k ≠ i) (hkj : k ≠ j) : deletion u k = chance univ u := by
  apply integral_congr_ae
  filter_upwards with x
  rw [sign_indicator,sign_indicator]
  have eq : (∀ l ∈ univ.erase k, 0 < u l ⬝ᵥ x) ↔ (∀ l ∈ univ, 0 < u l ⬝ᵥ x) :=
    ⟨fun h l _ => extremes x (h i (mem_erase.mpr ⟨hki.symm,mem_univ _⟩))
      (h j (mem_erase.mpr ⟨hkj.symm,mem_univ _⟩)) l,fun h l _ => h l (mem_univ _)⟩
  simp only [eq]

end PachSelection.Spherical
