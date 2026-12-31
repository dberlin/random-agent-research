module

public import StripMeasure

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Real Metric OrthantWitness Finset WithLp
open scoped RealInnerProductSpace Pointwise
variable {d : ℕ} {ι : Type*} [Fintype ι] {y : ι → Fin d → ℝ} {p : ι → ℝ}
  {M ξ r : ℝ} {s : Finset ι}
local notation "E" => PachPoint d

private lemma inner_close (u x z : E) (hu : ‖u‖ = 1) (hx : dist x z ≤ ξ) (hz : |⟪u,z⟫| ≤ r) :
    |⟪u,x⟫| ≤ r+ξ := by
  have h := abs_real_inner_le_norm u (x-z)
  rw [hu,one_mul,← dist_eq_norm,inner_sub_right] at h
  have hi := (abs_sub_abs_le_abs_sub _ _).trans (h.trans hx)
  linarith only [hi,hz]

lemma strip_support (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hr : 0 ≤ r) (c : Coupling p y M ξ) (mass : M * (4 * √(d:ℝ) * (r+ξ)) < ∑ i ∈ s, p i)
    (u : E) (hu : ‖u‖ = 1) : ∃ i ∈ s, r ≤ |⟪u,toLp 2 (y i)⟫| := by
  by_contra! small
  let A := strip u (r+ξ)
  have prob (i) (hi : i ∈ s) : (c.law i).real A = 1 := by
    let _ : IsProbabilityMeasure (c.law i) := c.prob i
    have h : A ∈ ae (c.law i) := by
      filter_upwards [c.close i] with x hx
      rcases hx with h|h
      · exact inner_close u _ _ hu h (small i hi).le
      · exact inner_close u _ _ hu h (by rw [inner_neg_right,abs_neg]; exact (small i hi).le)
    rw [Measure.real,(mem_ae_iff_prob_eq_one (strip_meas _ _)).mp h,ENNReal.toReal_one]
  apply mass.not_ge
  calc
    _ = ∑ i ∈ s, p i * (c.law i).real A := sum_congr rfl fun i hi => by rw [prob i hi,mul_one]
    _ ≤ ∑ i, p i * (c.law i).real A := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (hp i) measureReal_nonneg)
    _ ≤ _ := (c.density A (strip_meas _ _)).trans
      (mul_le_mul_of_nonneg_left (strip_mass hd u hu (add_nonneg hr hξ)) hM)

/-- No assumed inball or lower second moment: even the separating
    direction chosen after arbitrary deletions must retain support. -/
theorem strip_inradius (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hr : 0 ≤ r) (c : Coupling p y M ξ) (mass : M * (4 * √(d:ℝ) * (r+ξ)) < ∑ i ∈ s, p i) :
    closedBall (0:E) r ⊆ capHull y s := by
  intro x hx
  by_contra outside
  obtain ⟨f,a,sep,lt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (capHull_compact y s).isClosed outside
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have eq (z : E) : ⟪v,z⟫ = f z := InnerProductSpace.toDual_symm_apply
  have ha : 0 < a := by simpa using sep 0 (capHull_zero y s)
  have nz : v ≠ 0 := by
    intro e
    rw [← eq,e,inner_zero_left] at lt
    exact ha.not_ge lt.le
  have hv := norm_pos_iff.mpr nz
  obtain ⟨i,hi,ub⟩ := strip_support hd hp hM hξ hr c mass (‖v‖⁻¹ • v) (norm_smul_inv_norm nz)
  rw [real_inner_smul_left,eq,abs_mul,abs_of_pos (inv_pos.mpr hv),le_inv_mul_iff₀ hv] at ub
  have inside : toLp 2 (y i) ∈ capHull y s := mem_capHull hi
  have neg : -(toLp 2 (y i)) ∈ capHull y s := by
    rw [← capHull_symmetric]
    exact Set.mem_neg.mpr (by rwa [neg_neg])
  have low := sep _ neg
  rw [map_neg] at low
  have strict := abs_lt.mpr ⟨neg_lt.mp low,sep _ inside⟩
  apply strict.not_ge
  refine lt.le.trans (le_trans ?_ ub)
  rw [← eq]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hv.le))

end PachSelection.LiftBound
