module

public import PachGaussianIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory Filter Topology Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integral in a common system of independent Gaussian coordinates. -/
def maskIntegral (B : Matrix ι ι ℝ) := ∫ x, positiveMask (B *ᵥ x)*density x

omit [DecidableEq ι] in
lemma mask_bound (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ positiveMask (B *ᵥ x)*density x ∧ positiveMask (B *ᵥ x)*density x ≤ density x := by
  have h₁ : 0 ≤ positiveMask (B *ᵥ x) := prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have h₂ : positiveMask (B *ᵥ x) ≤ 1 := prod_le_one₀
    (fun _ _ => ite_nonneg zero_le_one le_rfl) (fun _ _ => by split <;> norm_num)
  exact ⟨mul_nonneg h₁ (density_nonneg _),mul_le_of_le_one_left (density_nonneg _) h₂⟩

omit [DecidableEq ι] in
lemma mask_integrable (B : Matrix ι ι ℝ) : Integrable (fun x => positiveMask (B *ᵥ x)*density x) := by
  have hm : Measurable (fun x => positiveMask (B *ᵥ x)) :=
    (positiveMask_measurable _).comp (show Continuous (fun x => B *ᵥ x) by
      unfold mulVec dotProduct; fun_prop).measurable
  apply density_integrable.mono' (hm.aestronglyMeasurable.mul density_integrable.aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  change ‖positiveMask (B *ᵥ x) * density x‖ ≤ density x
  rw [Real.norm_eq_abs,abs_of_nonneg (mask_bound B x).1]
  exact (mask_bound B x).2

lemma matrix_hits_one {B : Matrix ι ι ℝ} (hb : B.det ≠ 0) : ∃ x : ι → ℝ, B *ᵥ x = 1 := by
  refine ⟨B⁻¹ *ᵥ (1 : ι → ℝ),?_⟩
  rw [mulVec_mulVec,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hb),one_mulVec]

lemma mask_pos {B : Matrix ι ι ℝ} (hb : B.det ≠ 0) : 0 < maskIntegral B := by
  let S := {x : ι → ℝ | ∀ i, 0 < (B *ᵥ x) i}
  have ho : IsOpen S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (show Continuous (fun x => (B *ᵥ x) i) by unfold mulVec dotProduct; fun_prop)
  obtain ⟨x,hx⟩ := matrix_hits_one hb
  have hn : S.Nonempty := ⟨x,fun i => by rw [hx]; exact zero_lt_one⟩
  rw [maskIntegral,integral_pos_iff_support_of_nonneg (fun x => (mask_bound B x).1) (mask_integrable B)]
  refine (ho.measure_pos volume hn).trans_le (measure_mono ?_)
  intro y hy
  have h₁ : positiveMask (B *ᵥ y) = 1 := prod_eq_one fun i _ => ite_eq_left (hy i)
  change positiveMask (B *ᵥ y)*density y ≠ 0
  rw [h₁,one_mul,density_eq]
  positivity

lemma ae_nonzero_rows {B : Matrix ι ι ℝ} (hb : B.det ≠ 0) :
    ∀ᵐ x : ι → ℝ ∂volume, ∀ i, (B *ᵥ x) i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  let L := (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).comp B.toLin'
  have h : LinearMap.ker L ≠ ⊤ := by
    obtain ⟨x,hx⟩ := matrix_hits_one hb
    intro h
    have hz : x ∈ LinearMap.ker L := by rw [h]; exact Submodule.mem_top
    change (B *ᵥ x) i = 0 at hz
    rw [hx] at hz
    exact one_ne_zero hz
  rw [ae_iff]
  simp only [not_not]
  change volume (↑(LinearMap.ker L) : Set (ι → ℝ)) = 0
  exact Measure.addHaar_submodule volume (LinearMap.ker L) h

lemma mask_continuous {B : Matrix ι ι ℝ} (hb : B.det ≠ 0) : ContinuousAt maskIntegral B := by
  unfold ContinuousAt maskIntegral
  refine tendsto_integral_filter_of_dominated_convergence density
    (Eventually.of_forall fun M => (mask_integrable M).aestronglyMeasurable)
    (Eventually.of_forall fun M => ae_of_all _ fun x => ?_) density_integrable ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (mask_bound M x).1]
    exact (mask_bound M x).2
  filter_upwards [ae_nonzero_rows hb] with x hx
  have h (i : ι) : ∀ᶠ M in 𝓝 B, (0 < (M *ᵥ x) i) ↔ 0 < (B *ᵥ x) i := by
    have hc : Continuous (fun M : Matrix ι ι ℝ => (M *ᵥ x) i) := by unfold mulVec dotProduct; fun_prop
    rcases (hx i).lt_or_gt with hn|hp
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hn)] with M hM
      exact iff_of_false (not_lt.mpr (le_of_lt hM)) (not_lt.mpr hn.le)
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hp)] with M hM
      exact iff_of_true hM hp
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr h] with M hM
  exact congrArg (fun z => z*density x) (prod_congr rfl fun i _ => by simp only [hM i])

end PachSelection.Orthant
