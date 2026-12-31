module

public import PachConeVolume

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory Finset Real

/-- External input, Grünbaum's centroid inequality in dimension four
(Paper, references [Gr] and [TC, (1.1)]), in its depth-point form.
The centroid of a nonempty bounded open convex set is such a point. -/
def GrunbaumFour : Prop := ∀ (ι : Type) [Fintype ι], Fintype.card ι = 4 →
  ∀ K : Set (ι → ℝ), K.Nonempty → IsOpen K → Bornology.IsBounded K → Convex ℝ K →
    ∃ z ∈ K, ∀ (u : ι → ℝ) (a : ℝ), a ≤ u ⬝ᵥ z →
      (4/5)^4 * volume.real K ≤ volume.real (K ∩ {x | a ≤ u ⬝ᵥ x})

variable {ι : Type} [Fintype ι] {s : Set (ι → ℝ)}

lemma cap_open (hs : IsOpen s) : IsOpen (cap s) :=
  hs.inter (isOpen_lt (show Continuous (fun x : ι → ℝ => x ⬝ᵥ x) by unfold dotProduct; fun_prop)
    continuous_const)

lemma cap_bounded (s : Set (ι → ℝ)) : Bornology.IsBounded (cap s) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, sq, one_pow]
  exact (single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
    (mem_univ i)).trans hx.2.le

lemma cap_convex (hs : Convex ℝ s) : Convex ℝ (cap s) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨hs hx hy ha hb hab, ?_⟩
  have h₀ : 0 ≤ (x-y) ⬝ᵥ (x-y) := sum_nonneg fun _ _ => mul_self_nonneg _
  have h₁ : 0 < a*(1-x ⬝ᵥ x) + b*(1-y ⬝ᵥ y) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) (sub_pos.mpr hy')
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hx'))
        (mul_nonneg hb (sub_nonneg.mpr hy'.le))
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at h₀
  linarith only [h₁, hab, mul_nonneg (mul_nonneg ha hb) h₀,
    congrArg (fun t => t * a * (x ⬝ᵥ x)) hab, congrArg (fun t => t * b * (y ⬝ᵥ y)) hab]

lemma cap_nonempty (hs : radialSet s) (hne : s.Nonempty) : (cap s).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  have h₀ : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have h : 0 < 1 + x ⬝ᵥ x := by positivity
  refine ⟨(1+x ⬝ᵥ x)⁻¹ • x, (hs _ (inv_pos.mpr h) _).mpr hx, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, inv_mul_lt_iff₀ (by positivity)]
  nlinarith

/-- Grünbaum transfers to a Gaussian test against any homogeneous halfspace
strictly excluding the depth point of a cone. -/
theorem cone_depth (hG : GrunbaumFour) (hι : Fintype.card ι = 4)
    (hne : s.Nonempty) (ho : IsOpen s) (hc : Convex ℝ s) (hr : radialSet s) :
    ∃ z ∈ s, ∀ u : ι → ℝ, 0 < u ⬝ᵥ z →
      (iid ι).real (s ∩ {x | u ⬝ᵥ x < 0}) ≤ (1 - (4/5)^4) * (iid ι).real s := by
  obtain ⟨z,hz,hcut⟩ := hG ι hι (cap s) (cap_nonempty hr hne) (cap_open ho) (cap_bounded s)
    (cap_convex hc)
  refine ⟨z,hz.1,fun u hu => ?_⟩
  have hcont : Continuous (fun x => u ⬝ᵥ x) := by unfold dotProduct; fun_prop
  let S := s ∩ {x | u ⬝ᵥ x < 0}
  have hS : radialSet S := by
    intro r hr' x
    change r • x ∈ s ∧ u ⬝ᵥ (r • x) < 0 ↔ x ∈ s ∧ u ⬝ᵥ x < 0
    rw [hr _ hr', dotProduct_smul, smul_neg_iff_of_pos_left hr']
  have he : cap S = cap s \ (cap s ∩ {x | 0 ≤ u ⬝ᵥ x}) := by
    ext x
    simp only [cap, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff]
    grind
  have hm : MeasurableSet (cap s ∩ {x | 0 ≤ u ⬝ᵥ x}) :=
    (cap_open ho).measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  obtain ⟨c,hc',hvol⟩ := cone_volume ι
  have hbound : volume.real (cap S) ≤ (1-(4/5)^4)*volume.real (cap s) := by
    rw [he, measureReal_sdiff Set.inter_subset_left hm ((cap_bounded s).measure_lt_top).ne]
    linarith only [hcut u 0 hu.le]
  rw [hvol S (ho.inter (isOpen_lt hcont continuous_const)).measurableSet hS,
    hvol s ho.measurableSet hr, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hbound hc'

end PachSelection.Orthant
