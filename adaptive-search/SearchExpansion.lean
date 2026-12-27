module

public import Theorem4

@[expose] public section

namespace AdaptiveSearch

open Filter

/-- Exponential growth of `M = exp J` absorbs the entire fixed-depth loss into `1/J²`. -/
private theorem absorb_fixed_loss {C : ℝ} (hC : 0 < C) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, Real.exp 1 ≤ M ∧
      C * (Real.log M / M) ^ (1 / 3 : ℝ) ≤ 1 ∧
      C * (Real.log M / M) ^ (1 / 3 : ℝ) ≤ Real.log (Real.log M) ^ 2 / Real.log M ^ 2 := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 ((Real.tendsto_exp_div_pow_atTop 7).eventually
    (eventually_ge_atTop (C ^ 3)))
  refine ⟨Real.exp (max J₀ (Real.exp 1)), fun M hM => ?_⟩
  have hM0 := (Real.exp_pos _).trans_le hM
  set J := Real.log M with hJ
  have hm : max J₀ (Real.exp 1) ≤ J := (Real.le_log_iff_exp_le hM0).mpr hM
  have he : Real.exp 1 ≤ J := (le_max_right _ _).trans hm
  have hJ1 : 1 ≤ J := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ1
  have hpow : C ^ 3 * J ^ 7 ≤ M := by
    have h := hJ₀ J ((le_max_left _ _).trans hm)
    change C ^ 3 ≤ Real.exp J / J ^ 7 at h
    rw [le_div_iff₀ (pow_pos hJ0 7), hJ, Real.exp_log hM0] at h
    exact h
  have hz : J / M ≤ (1 / J ^ 2 / C) ^ 3 := by
    field_simp
    linarith only [hpow]
  have hsmall : C * (J / M) ^ (1 / 3 : ℝ) ≤ 1 / J ^ 2 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    refine (Real.rpow_le_rpow (by positivity) hz (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨(Real.le_log_iff_exp_le hM0).mp hJ1, hsmall.trans ?_, hsmall.trans ?_⟩
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ hJ1)
  · exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_log_of_exp_one_le he)) (sq_nonneg _)

/-- Paper's second-order cost expansion. In fact the constant multiplying
`(ln J)^2/J^2` can be taken to be one, for all fixed depths and fixed atoms. -/
theorem theorem4_expansion {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ R₀ : ℝ, ∀ {W K : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) → R₀ ≤ (W : ℝ) - K + 1 →
    let R := (W : ℝ) - K + 1
    let M := Real.log R
    let J := Real.log M
    let n := d - 1
    α * (n.factorial : ℝ) * R * (J / M) ^ n *
      (1 - (n * Real.log J + ratioConst n) / J - Real.log J ^ 2 / J ^ 2) ≤ T := by
  obtain ⟨C, hC, hfixed⟩ := theorem4_fixed_depth hd
  obtain ⟨R₁, hfix⟩ := hfixed hα hα1
  obtain ⟨M₀, hsmall⟩ := absorb_fixed_loss hC
  refine ⟨max R₁ (Real.exp M₀), ?_⟩
  intro W K hfp hK hKW σ _ 𝒜 T hvalid hcost hR R M J n
  have hR0 : 0 < R := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hR)
  obtain ⟨he, h1, h2⟩ := hsmall M ((Real.le_log_iff_exp_le hR0).mpr ((le_max_right _ _).trans hR))
  have hM0 : 0 < M := (Real.exp_pos _).trans_le he
  have hJ1 : 1 ≤ J := one_le_log_of_exp_one_le he
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ1
  let u := C * (J / M) ^ (1 / 3 : ℝ)
  let v := (n * Real.log J + ratioConst n) / J
  have hu : 0 ≤ u := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
  have hv : 0 ≤ v := div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg hJ1)) (ratioConst_nonneg n)) hJ0.le
  have hcomp : 1 - v - Real.log J ^ 2 / J ^ 2 ≤ (1 - u) * (1 - v) := by
    change u ≤ Real.log J ^ 2 / J ^ 2 at h2
    linarith only [mul_nonneg hu hv, h2]
  have h0 : 0 ≤ 1 - u := sub_nonneg.mpr h1
  have hT := hfix hfp hK hKW 𝒜 hvalid hcost ((le_max_left _ _).trans hR)
  calc α * (n.factorial : ℝ) * R * (J / M) ^ n * (1 - v - Real.log J ^ 2 / J ^ 2)
      ≤ α * (n.factorial : ℝ) * R * (J / M) ^ n * ((1 - u) * (1 - v)) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = (1 - u) * α * R * ((n.factorial : ℝ) * (J / M) ^ n * (1 - v)) := by ring
    _ ≤ (1 - u) * α * R * (1 / Useq M n) :=
      mul_le_mul_of_nonneg_left (one_div_Useq_ge he n) (by positivity)
    _ = (1 - u) * α * R / Useq M n := by ring
    _ ≤ T := hT

end AdaptiveSearch
