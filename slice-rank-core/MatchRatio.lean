module

public import LevelMatchLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Filter Topology

theorem coefficient_three_two : 1.42 < coefficient 3 2 ((Real.sqrt 7 - 1)/3) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hu : Real.sqrt 7 < 2.646 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hl : 2.645 < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hset : Icc 1 (2 : ℕ) = {1,2} := by decide
  norm_num [coefficient, polynomial, hset, Nat.choose]
  have hpos : 0 < 2 + (Real.sqrt 7 - 1) := by linarith
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 7) hs]

theorem polynomial_one (r L : ℕ) (hL : 0 < L) :
    polynomial r L 1 = ((r+(L-1)).choose L : ℝ) := by
  rw [polynomial, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => r.choose i * (L-1).choose j), Nat.cast_sum]
  calc
    _ = ∑ j ∈ Icc 1 (min r L), ((r.choose j * (L-1).choose (L-j) : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
      have hjL := (le_min_iff.mp hjm).2
      rw [show L-j = L-1-(j-1) by omega, Nat.choose_symm (by omega : j-1 ≤ L-1)]
      simp
    _ = _ := by
      apply sum_subset
      · intro j hj
        simp only [mem_Icc,mem_range] at *
        omega
      · intro j hj hnot
        simp only [mem_Icc,mem_range] at *
        rcases eq_or_ne j 0 with rfl|hj0
        · simp [Nat.choose_eq_zero_of_lt (by omega : L-1 < L)]
        · simp [Nat.choose_eq_zero_of_lt (by omega : r < j)]

private theorem product_range (r : ℕ) (x : ℝ) :
    ∏ j ∈ range r, (1 - (j:ℝ)/x) = ∏ j ∈ Ico 1 r, (1 - (j:ℝ)/x) := by
  cases r with
  | zero => simp
  | succ n => rw [prod_range_succ', prod_Ico_eq_prod_range]; simp [add_comm]

theorem coefficient_product (r L : ℕ) (hr : 0 < r) (hL : 0 < L) :
    (r.factorial : ℝ) * coefficient r L 1 / (r:ℝ)^r =
      (r:ℝ)/(L+r) * ∏ j ∈ Ico 1 r, (1 - (j:ℝ)/(L+r)) := by
  have hc : (r+(L-1)).choose L = (L+r-1).choose (r-1) := by
    rw [show r+(L-1) = L+r-1 by omega, ← Nat.choose_symm (by omega : L ≤ L+r-1),
      show L+r-1-L = r-1 by omega]
  have hf : r.factorial = r * (r-1).factorial := by
    cases r with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  have hp : (r.factorial : ℝ) * polynomial r L 1 =
      (r:ℝ) * ∏ j ∈ Ico 1 r, ((L:ℝ)+r-j) := by
    rw [polynomial_one r L hL,hc,hf,Nat.cast_mul,mul_assoc,← Nat.cast_mul,
      ← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
      Nat.cast_prod,prod_Ico_eq_prod_range]
    congr 1
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ L+r-1), Nat.cast_sub (by omega : 1 ≤ L+r)]
    push_cast
    ring
  have hd : (L:ℝ)+r ≠ 0 := by positivity
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have he : ∏ j ∈ Ico 1 r, (1 - (j:ℝ)/(L+r)) =
      (∏ j ∈ Ico 1 r, ((L:ℝ)+r-j)) / ((L:ℝ)+r)^(r-1) := by
    simp_rw [show ∀ j : ℕ, 1 - (j:ℝ)/(L+r) = ((L:ℝ)+r-j)/(L+r) from
      fun j => by rw [sub_div,div_self hd]]
    rw [prod_div_distrib,prod_const,Nat.card_Ico]
  rw [coefficient,mul_one,mul_left_comm,hp,he,div_pow,
    show ((L:ℝ)+r)^r = ((L:ℝ)+r)^ (r-1) * ((L:ℝ)+r) by
      rw [← pow_succ,Nat.sub_add_cancel hr]]
  field_simp

private theorem sum_indices (r : ℕ) (x : ℝ) :
    ∑ j ∈ range r, -((j:ℝ)/x) = -((r:ℝ)*(r-1)/2/x) := by
  rw [sum_neg_distrib,div_eq_mul_inv _ x]
  simp_rw [div_eq_mul_inv _ x, ← sum_mul]
  suffices ∑ j ∈ range r, (j:ℝ) = (r:ℝ)*(r-1)/2 by rw [this]
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem log_bounds (r : ℕ) (x : ℝ) (hx : 0 < x) :
    -((r:ℝ)*(r-1)/2/x) ≤ Real.log (∏ j ∈ Ico 1 r, (1 - (j:ℝ)/(x+r))) ∧
    Real.log (∏ j ∈ Ico 1 r, (1 - (j:ℝ)/(x+r))) ≤ -((r:ℝ)*(r-1)/2/(x+r)) := by
  have hp (j : ℕ) (hj : j ∈ range r) : 0 < 1 - (j:ℝ)/(x+r) := by
    have hj' : (j:ℝ) < r := by exact_mod_cast mem_range.mp hj
    rw [sub_pos,div_lt_one (by positivity)]
    linarith
  rw [← product_range,Real.log_prod (fun j hj => (hp j hj).ne'),
    ← sum_indices,← sum_indices]
  constructor
  · apply sum_le_sum
    intro j hj
    have hj' : (j:ℝ) < r := by exact_mod_cast mem_range.mp hj
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp j hj))
    rw [Real.log_inv] at h
    have h' : (1 - (j:ℝ)/(x+r))⁻¹ ≤ 1 + (j:ℝ)/x := by
      rw [inv_le_iff_one_le_mul₀ (hp j hj)]
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hj'.le)]
    linarith
  · apply sum_le_sum
    intro j hj
    linarith [Real.log_le_sub_one_of_pos (hp j hj)]

def halfLevels (r : ℕ) := ⌊(1/2:ℝ)*(r:ℝ)^2⌋₊

private theorem half_scale :
    Tendsto (fun r : ℕ => (halfLevels r : ℝ)/(r:ℝ)^2) atTop (𝓝 (1/2:ℝ)) :=
  (tendsto_nat_floor_mul_div_atTop (by norm_num : (0:ℝ) ≤ 1/2)).comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)

private theorem denom_scale :
    Tendsto (fun r : ℕ => ((halfLevels r : ℝ)+r)/(r:ℝ)^2) atTop (𝓝 (1/2:ℝ)) := by
  have hi : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := half_scale.add hi
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have : (r:ℝ) ≠ 0 := by positivity
  field_simp

private theorem eventual_levels : ∀ᶠ r in atTop, 0 < halfLevels r := by
  filter_upwards [half_scale.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr
  change 0 < (halfLevels r:ℝ)/(r:ℝ)^2 at hr
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hr

theorem log_product_limit :
    Tendsto (fun r : ℕ => Real.log (∏ j ∈ Ico 1 r,
      (1 - (j:ℝ)/((halfLevels r:ℝ)+r)))) atTop (𝓝 (-1)) := by
  have hi : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have aux (f : ℕ → ℝ) (hf : Tendsto (fun r => f r/(r:ℝ)^2) atTop (𝓝 (1/2:ℝ))) :
      Tendsto (fun r : ℕ => -((r:ℝ)*(r-1)/2/f r)) atTop (𝓝 (-1)) := by
    have h := ((((tendsto_const_nhds (x := (1:ℝ))).sub hi).div_const 2).div hf
      (by norm_num : (1/2:ℝ) ≠ 0)).neg
    rw [sub_zero,div_self (by norm_num : (1/2:ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    have : (r:ℝ) ≠ 0 := by positivity
    dsimp
    rw [div_div_eq_mul_div]
    congr 2
    field_simp
  have hb := eventual_levels.mono
    (fun r hr => log_bounds r (halfLevels r) (by exact_mod_cast hr))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (aux (fun r => halfLevels r) half_scale) (aux (fun r => (halfLevels r:ℝ)+r) denom_scale)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem coefficient_ratio_limit :
    Tendsto (fun r : ℕ => Real.exp 1 * r *
      ((r.factorial:ℝ) * coefficient r (halfLevels r) 1 / (r:ℝ)^r)) atTop (𝓝 2) := by
  have h := ((denom_scale.inv₀ (by norm_num)).mul
    (Real.continuous_exp.continuousAt.tendsto.comp log_product_limit)).const_mul (Real.exp 1)
  rw [Real.exp_neg] at h
  have he := Real.exp_pos 1
  convert h.congr' _ using 2
  · field_simp
  filter_upwards [eventual_levels,eventually_gt_atTop 0] with r hL hr
  have hp : 0 < ∏ j ∈ Ico 1 r, (1 - (j:ℝ)/((halfLevels r:ℝ)+r)) := by
    apply prod_pos
    intro j hj
    have hj' : (j:ℝ) < r := by exact_mod_cast (mem_Ico.mp hj).2
    rw [sub_pos,div_lt_one (by positivity)]
    exact hj'.trans_le (le_add_of_nonneg_left (by positivity))
  dsimp
  rw [Real.exp_log hp,coefficient_product r _ hr hL,inv_div]
  ring

theorem coefficient_ratio_asymptotic :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ r : ℕ, 0 < r →
      (r.factorial:ℝ) * coefficient r ⌊(r:ℝ)^2/2⌋₊ 1 / (r:ℝ)^r =
        (2 + ε r) / (Real.exp 1 * r) := by
  refine ⟨fun r => Real.exp 1 * r *
    ((r.factorial:ℝ) * coefficient r (halfLevels r) 1 / (r:ℝ)^r) - 2, ?_, ?_⟩
  · simpa only [sub_self] using coefficient_ratio_limit.sub_const 2
  intro r hr
  rw [show ⌊(r:ℝ)^2/2⌋₊ = halfLevels r by unfold halfLevels; congr 1; ring,
    add_comm (2 : ℝ), sub_add_cancel]
  have he := Real.exp_pos 1
  field_simp

#check coefficient_ratio_asymptotic
#print axioms coefficient_ratio_asymptotic
#check coefficient_three_two
#print axioms coefficient_three_two
#check polynomial_one
#print axioms polynomial_one
#check coefficient_product
#print axioms coefficient_product
#check log_product_limit
#print axioms log_product_limit
#check coefficient_ratio_limit
#print axioms coefficient_ratio_limit
end SliceCore.LevelMatch
