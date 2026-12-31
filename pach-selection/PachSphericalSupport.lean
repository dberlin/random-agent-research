module

public import PachSphericalContinuity

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open MeasureTheory Finset Matrix Orthant
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma iid_full_support {S : Set (κ → ℝ)} (ho : IsOpen S) (hn : S.Nonempty) : 0 < iid κ S := by
  rw [iid_eq_density]
  have h : volume ≪ iid κ := by
    rw [iid_eq_density]
    apply withDensity_absolutelyContinuous' density_integrable.aemeasurable.ennreal_ofReal
    filter_upwards with x
    apply (ENNReal.ofReal_pos.mpr _).ne'
    rw [density_eq]
    positivity
  rw [iid_eq_density] at h
  exact pos_of_ne_zero fun hz => (ho.measure_pos volume hn).ne' (h hz)

lemma positive_region (u : ι → κ → ℝ) :
    IsOpen {x | ∀ i, 0 < u i ⬝ᵥ x} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (show Continuous (fun x => u i ⬝ᵥ x) by unfold dotProduct; fun_prop)

lemma mask_one (u : ι → κ → ℝ) (x : κ → ℝ) :
    mask univ u x = 1 ↔ ∀ i, 0 < u i ⬝ᵥ x := by
  refine ⟨fun h i => ?_,fun h => prod_eq_one fun i _ => ite_eq_left (h i)⟩
  by_contra hi
  have hz : mask univ u x = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
  exact one_ne_zero (h.symm.trans hz)

lemma chance_positive (u : ι → κ → ℝ) :
    0 < chance univ u ↔ ∃ x, ∀ i, 0 < u i ⬝ᵥ x := by
  have nonneg (x : κ → ℝ) : 0 ≤ mask univ u x :=
    prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  rw [chance,integral_pos_iff_support_of_nonneg nonneg (mask_integrable univ u)]
  refine ⟨fun h => ?_,fun h => (iid_full_support (positive_region u) h).trans_le
    (measure_mono fun x hx => ((mask_one u x).mpr hx).trans_ne one_ne_zero)⟩
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero h.ne'
  exact ⟨x,fun i => by
    by_contra hi
    exact hx (prod_eq_zero (mem_univ i) (ite_eq_right hi))⟩

variable [DecidableEq ι]

lemma surjective_rows {u : ι → ι → ℝ} (hu : LinearIndependent ℝ u) (w : ι → ℝ) :
    ∃ x, ∀ i, u i ⬝ᵥ x = w i := by
  have h : IsUnit (Matrix.of u) := Matrix.linearIndependent_row_iff_isUnit.mp hu
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr h w
  exact ⟨x,fun i => congrFun hx i⟩

lemma independent_positive {u : ι → ι → ℝ} (hu : LinearIndependent ℝ u) : 0 < chance univ u := by
  obtain ⟨x,hx⟩ := surjective_rows hu (fun _ => 1)
  exact (chance_positive u).mpr ⟨x,fun i => by rw [hx]; exact zero_lt_one⟩

/-- For independent inward normals the inequality opposite each vertex
removes a nonempty open set, so every deletion is strictly larger. -/
theorem strict_deletion {u : ι → ι → ℝ} (hu : LinearIndependent ℝ u) (i : ι) :
    chance univ u < deletion u i := by
  let v (j : ι) := if j=i then -u j else u j
  obtain ⟨x,hx⟩ := surjective_rows hu (fun j => if j=i then -1 else 1)
  have hn : ∃ x, ∀ j, 0 < v j ⬝ᵥ x := by
    refine ⟨x,fun j => ?_⟩
    by_cases he : j=i <;> simp [v,he,neg_dotProduct,hx]
  have hp := (chance_positive v).mpr hn
  have hl : chance univ v + chance univ u ≤ deletion u i := by
    unfold deletion chance
    rw [← integral_add (mask_integrable univ v) (mask_integrable univ u)]
    apply integral_mono ((mask_integrable univ v).add (mask_integrable univ u)) (mask_integrable _ u)
    intro y
    have he : mask (univ.erase i) v y = mask (univ.erase i) u y :=
      prod_congr rfl fun j hj => by simp only [v,ite_eq_right (mem_erase.mp hj).1]
    have hm (w : ι → ι → ℝ) : mask univ w y =
        (if 0 < w i ⬝ᵥ y then (1:ℝ) else 0)*mask (univ.erase i) w y :=
      (mul_prod_erase univ _ (mem_univ i)).symm
    change mask univ v y+mask univ u y ≤ _
    rw [hm,hm,he,← add_mul,show v i = -u i by simp [v],neg_dotProduct]
    refine mul_le_of_le_one_left (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) ?_
    split_ifs <;> linarith
  exact (lt_add_of_pos_left _ hp).trans_le hl

end PachSelection.Spherical
