module

public import PachConvolution
public import PachMean

/-! # Centered shifts with a common density bound -/

@[expose] public section
namespace PachSelection

open Module Metric MeasureTheory Set
open scoped Pointwise InnerProductSpace

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

private theorem cut_ratio {a q t R v s : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t)
    (h : a * (t / 2 - -(t / 2)) * q ≤ v * (t / 2 + R - (-(t / 2) - R)) * s) :
    1 ≤ (1 + 2 * R / t) * v / (a * q) * s := by
  rw [div_mul_eq_mul_div₀, le_div_iff₀ (mul_pos ha hq), one_mul]
  field_simp
  linarith only [h]

/-- The law can depend on the entire linear map. Its density relative to
    ambient Euclidean volume is bounded independently of any chosen direction.
    The extra coordinate records a directional cut of width `t`. -/
theorem centered_shift (Q : Set W) (A : Set V) (B : W →ₗ[ℝ] V) {R t : ℝ}
    (hW : 0 < finrank ℝ W) (hQ : IsCompact Q) (hcQ : Convex ℝ Q)
    (h0Q : 0 ∈ interior Q) (hmean : ∫ z in Q, z = 0) (hR : Q ⊆ closedBall 0 R)
    (hA : IsCompact A) (hcA : Convex ℝ A) (h0A : 0 ∈ interior A)
    (hsym : ∀ x ∈ A, -x ∈ A) (ht : 0 < t) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ Q ∧ B z ∈ A) ∧ ‖∫ z, z ∂μ‖ ≤ t ∧
      μ ≤ ENNReal.ofReal ((1 + 2 * R / t) * volume.real (A + B '' Q) /
        (volume.real A * volume.real Q)) • volume := by
  apply small_mean_mixture {z | z ∈ Q ∧ B z ∈ A} ht
  intro u hu
  let F := B.prod ((InnerProductSpace.toDual ℝ W) u).toLinearMap
  let I := Icc (-(t / 2)) (t / 2)
  let J := Icc (-(t / 2) - R) (t / 2 + R)
  let K := A ×ˢ I
  let S := shiftSection Q K F 0
  have hk : IsCompact K := hA.prod isCompact_Icc
  have hzero : (0 : V × ℝ) ∈ interior K := by
    unfold K I
    rw [interior_prod_eq, interior_Icc]
    exact ⟨h0A, neg_lt_zero.mpr (half_pos ht), half_pos ht⟩
  have hksym : ∀ x ∈ K, -x ∈ K := by
    rintro ⟨x,r⟩ ⟨hx, hr⟩
    change -(t / 2) ≤ r ∧ r ≤ t / 2 at hr
    exact ⟨hsym _ hx, neg_le_neg hr.2, by simpa using neg_le_neg hr.1⟩
  have hS (z) (hz : z ∈ S) : z ∈ Q ∧ B z ∈ A ∧ inner ℝ u z ∈ I := by
    have hF := hksym _ hz.2
    rw [zero_sub, neg_neg] at hF
    exact ⟨hz.1, hF⟩
  refine ⟨S, shiftSection_compact F hQ hk 0, fun z hz => ⟨(hS z hz).1, (hS z hz).2.1⟩,
    fun z hz => (hS z hz).2.2.2, ?_⟩
  have hR' : 0 ≤ R := by
    simpa using mem_closedBall_zero_iff.mp (hR (interior_subset h0Q))
  have hsub : K + F '' Q ⊆ (A + B '' Q) ×ˢ J := by
    rintro _ ⟨⟨x,r⟩, ⟨hx, hr⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    have hbound : |inner ℝ u z| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm u z).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
        (mem_closedBall_zero_iff.mp (hR hz)))
    have h := abs_le.mp hbound
    change -(t / 2) ≤ r ∧ r ≤ t / 2 at hr
    refine ⟨⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    change -(t / 2) - R ≤ r + inner ℝ u z ∧ r + inner ℝ u z ≤ t / 2 + R
    exact ⟨by linarith only [hr.1, h.1], add_le_add hr.2 h.2⟩
  let μ := (volume : Measure V).prod (volume : Measure ℝ)
  have h := centered_convolution μ F hW hQ hcQ h0Q hmean hk (hcA.prod (convex_Icc _ _))
    hzero hksym
  have ht' : IsCompact ((A + B '' Q) ×ˢ J) :=
    (hA.add (hQ.image B.continuous_of_finiteDimensional)).prod isCompact_Icc
  have h' := h.trans (mul_le_mul_of_nonneg_right (measureReal_mono hsub ht'.measure_lt_top.ne)
    measureReal_nonneg)
  unfold μ K I J at h'
  rw [measureReal_prod_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith only [ht]),
    Real.volume_real_Icc_of_le (by linarith only [ht, hR'])] at h'
  exact cut_ratio (ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0, h0A⟩).ne'
    hA.measure_lt_top.ne) (ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0, h0Q⟩).ne'
    hQ.measure_lt_top.ne) ht h'

/-- Physical-coordinate version. The entropy estimate controls the
    numerator and a common volume lower bound controls all shift domains. -/
theorem centered_shift_scaled (Q : Set W) (A : Set V) (B : W →ₗ[ℝ] V) {R t h H κ V₀ : ℝ}
    (hW : 0 < finrank ℝ W) (hQ : IsCompact Q) (hcQ : Convex ℝ Q)
    (h0Q : 0 ∈ interior Q) (hmean : ∫ z in Q, z = 0) (hR : Q ⊆ closedBall 0 R)
    (hA : IsCompact A) (hcA : Convex ℝ A) (h0A : 0 ∈ interior A)
    (hsym : ∀ x ∈ A, -x ∈ A) (ht : 0 < t) (hh : 0 < h) (hV₀ : 0 < V₀)
    (hvol : V₀ ≤ volume.real Q)
    (hcost : (1 + 2 * R / t) * volume.real (A + (h⁻¹ • B) '' Q) ≤ H * κ) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ Q ∧ B z ∈ h • A) ∧
      ‖∫ z, z ∂μ‖ ≤ t ∧ μ ≤ ENNReal.ofReal (H * κ / V₀ / volume.real A) • volume := by
  obtain ⟨μ, hp, hm, hu, hμ⟩ := centered_shift Q A (h⁻¹ • B) hW hQ hcQ h0Q hmean hR
    hA hcA h0A hsym ht
  refine ⟨μ, hp, ?_, hu, hμ.trans ?_⟩
  · filter_upwards [hm] with z hz
    exact ⟨hz.1, _, hz.2, smul_inv_smul₀ hh.ne' (B z)⟩
  have hR' : 0 ≤ R := by
    simpa using mem_closedBall_zero_iff.mp (hR (interior_subset h0Q))
  have hpos : 0 ≤ H * κ := le_trans (mul_nonneg (by positivity) measureReal_nonneg) hcost
  intro U
  apply mul_le_mul_left _ (volume U)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (volume.real A), ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_right hcost (hV₀.le.trans hvol)).trans
      (div_le_div_of_nonneg_left hpos hV₀ hvol)) measureReal_nonneg

end PachSelection
