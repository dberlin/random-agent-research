module

public import SplitTail
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

/-- Apply Jensen first to the square and then to the exponential. -/
private lemma average {X : Type} (T : Finset X) (p v : X → ℝ)
    (nonneg : ∀ x ∈ T, 0 ≤ p x) (mass : ∑ x ∈ T, p x = 1) :
    Real.exp ((∑ x ∈ T, p x * v x)^2 / 4) ≤ ∑ x ∈ T, p x * Real.exp (v x ^ 2 / 4) := by
  let m := ∑ x ∈ T, p x * v x
  have var : m^2 ≤ ∑ x ∈ T, p x * v x ^ 2 := by
    have h : 0 ≤ ∑ x ∈ T, (p x * v x ^ 2 - 2*m*(p x*v x) + p x * m^2) := by
      apply sum_nonneg; intro x hx
      linarith only [mul_nonneg (nonneg x hx) (sq_nonneg (v x - m))]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,mass] at h
    change 0 ≤ _ - 2*m*m + 1*m^2 at h
    linarith
  have j := convexOn_exp.map_sum_le (p := fun x => v x ^ 2 / 4) nonneg mass (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← mul_div_assoc,← sum_div] at j
  exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right var (by norm_num : (0:ℝ) ≤ 4))).trans j

variable {S J : Type} [Fintype S] [Fintype J]

/-- No independence is required across indices. Each charge is an average
in its own conditional law; the moment bound is only required after mixing
back over the starts. The zero-index case uses the same statement. -/
theorem aggregate {X : J → Type} (T : ∀ j, Finset (X j)) (μ : S → ℝ)
    (p : ∀ j, S → X j → ℝ) (v : ∀ j, X j → ℝ) (a : J → ℝ) (R : S → ℝ)
    (law : ∀ s, 0 ≤ μ s) (total : ∑ s, μ s = 1) (weights : ∀ j, 0 < a j)
    (nonneg : ∀ j s, ∀ x ∈ T j, 0 ≤ p j s x)
    (mass : ∀ j s, ∑ x ∈ T j, p j s x = 1)
    (moment : ∀ j, (∑ s, μ s * ∑ x ∈ T j, p j s x * Real.exp (v j x ^ 2 / 4)) ≤ 2)
    (cost : ∀ s, 0 ≤ R s ∧ R s ≤ ∑ j, a j * ∑ x ∈ T j, p j s x * v j x) :
    (∑ s, μ s * Real.exp (R s ^ 2 / (4 * (∑ j, a j)^2))) ≤ 2 := by
  let L := ∑ j, a j
  by_cases zero : L = 0
  · change (∑ s, μ s * Real.exp (R s ^ 2 / (4 * L^2))) ≤ 2
    simp [zero,total]
  have pos : 0 < L := lt_of_le_of_ne (sum_nonneg fun j _ => (weights j).le) (Ne.symm zero)
  let w := fun j => a j / L
  have wn (j : J) (_ : j ∈ univ) : 0 ≤ w j := div_nonneg (weights j).le pos.le
  have wt : ∑ j, w j = 1 := by unfold w; rw [← sum_div]; exact div_self zero
  let B := fun j s => ∑ x ∈ T j, p j s x * Real.exp (v j x ^ 2 / 4)
  have one (s : S) : Real.exp (R s ^ 2 / (4 * L^2)) ≤ ∑ j, w j * B j s := by
    let m := fun j => ∑ x ∈ T j, p j s x * v j x
    have paid : R s / L ≤ ∑ j, w j * m j := by
      simp only [w,div_mul_eq_mul_div,← sum_div]
      exact div_le_div_of_nonneg_right (cost s).2 pos.le
    rw [show R s ^ 2 / (4 * L^2) = (R s / L)^2 / 4 by
      rw [div_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    apply le_trans (b := Real.exp ((∑ j, w j * m j)^2 / 4))
    · apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (cost s).1 pos.le) paid 2) (by norm_num)
    refine (average univ w m wn wt).trans (sum_le_sum ?_)
    intro j hj
    exact mul_le_mul_of_nonneg_left (average (T j) (p j s) (v j) (nonneg j s) (mass j s)) (wn j hj)
  calc
    _ ≤ ∑ s, μ s * ∑ j, w j * B j s := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (one s) (law s)
    _ = ∑ j, w j * ∑ s, μ s * B j s := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => mul_left_comm _ _ _
    _ ≤ ∑ j, w j * 2 := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (moment j) (wn j hj)
    _ = 2 := by rw [← sum_mul,wt,one_mul]

/-- Binary specialization. The unconditional law of each split is uniform
even though each individual start may see a highly nonuniform law. -/
theorem binary_aggregate {I : Type} [Fintype I] [DecidableEq I]
    (k : J → ℕ) (A : J → Finset I) (μ : S → ℝ) (p : J → S → Word I → ℝ)
    (R : S → ℝ) (law : ∀ s, 0 ≤ μ s) (total : ∑ s, μ s = 1)
    (valid : ∀ j, 0 < k j ∧ k j < Fintype.card I)
    (nonneg : ∀ j s, ∀ x ∈ layer I (k j), 0 ≤ p j s x)
    (mass : ∀ j s, ∑ x ∈ layer I (k j), p j s x = 1)
    (uniform : ∀ j, ∀ x ∈ layer I (k j), ∑ s, μ s * p j s x = 1 / ((layer I (k j)).card : ℝ))
    (cost : ∀ s, 0 ≤ R s ∧ R s ≤ ∑ j, ∑ x ∈ layer I (k j), p j s x * variation (A j) (k j) x) :
    let h := fun j => (min (k j) (Fintype.card I - k j) : ℕ)
    (∑ s, μ s * Real.exp (R s ^ 2 / (4 * (∑ j, (Real.sqrt (h j))⁻¹)^2))) ≤ 2 := by
  intro h
  let d := fun j => Real.sqrt (h j)
  have hd (j : J) : 0 < d j := by
    have hpos : 0 < h j := lt_min (valid j).1 (Nat.sub_pos_of_lt (valid j).2)
    unfold d; positivity
  let v := fun j x => d j * variation (A j) (k j) x
  refine aggregate (X := fun _ => Word I) (fun j => layer I (k j)) μ p v
    (fun j => (d j)⁻¹) R law total (fun j => inv_pos.mpr (hd j)) nonneg mass ?_ ?_
  · intro j
    let T := layer I (k j)
    let g := fun x => Real.exp (v j x ^ 2 / 4)
    calc
      _ = ∑ x ∈ T, (∑ s, μ s * p j s x) * g x := by
        simp only [T,g,mul_sum,sum_mul,mul_assoc]; rw [sum_comm]
      _ = layerMean (k j) g := by
        unfold layerMean; rw [sum_div]
        apply sum_congr rfl; intro x hx
        rw [uniform j x hx,one_div,mul_comm,div_eq_mul_inv]
      _ ≤ 2 := by
        simp only [g,v,d,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
        exact exp_variation (A j) (valid j).1 (valid j).2
  · intro s
    refine ⟨(cost s).1,(cost s).2.trans_eq (sum_congr rfl fun j _ => ?_)⟩
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    unfold v
    rw [mul_left_comm (d j)⁻¹,inv_mul_cancel_left₀ (hd j).ne']

end
end GeodesicConsensus.Split
