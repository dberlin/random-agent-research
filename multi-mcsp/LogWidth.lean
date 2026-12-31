module

public import QueryTail

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.ParityEdges Multi.QueryTail Finset Classical

/-- A coarse bound suffices because the hitting dimension may be any
    fixed multiple of log n. The table rows do not enter this width. -/
theorem budget_mean {b q t : ℕ} (ts : List (QueryTree b q)) (hq : q ≤ t)
    (len : ts.length ≤ t) : meanWidth (ts.map compileTree) ≤ 8*(t:ℝ) := by
  by_cases empty : ts = []
  · simp [empty,meanWidth,width]
  have pos : 0 < (ts.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil empty)
  have size : (ts.length:ℝ) ≤ 2^t := by exact_mod_cast len.trans Nat.lt_two_pow_self.le
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) pos size
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at log
  have base := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3:ℝ)/2 ≤ 2)
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at base
  have term := mul_le_mul_of_nonneg_left base (Nat.cast_nonneg q)
  have qt : (q:ℝ) ≤ t := by exact_mod_cast hq
  exact (meanWidth_le q ts empty).trans (by linarith)

/-- Half of one parity class has mass at least a quarter of the full cube.
    Markov's inequality applied to the maximum read width leaves a point
    where every budget row has a short certificate. -/
theorem short_point {b q t : ℕ} (hb : 0 < b) (ht : 0 < t) (ts : List (QueryTree b q))
    (hq : q ≤ t) (len : ts.length ≤ t) (A : Finset (Cube b)) (mass : 1/2 ≤ prob false A) :
    ∃ x ∈ A, width (ts.map compileTree) x ≤ 64*t := by
  let S := side b false ∩ A
  have fourth : (2:ℝ)^b ≤ 4*S.card := by
    rw [prob,side_card hb,Nat.cast_pow,Nat.cast_ofNat] at mass
    have m := (le_div_iff₀ (by positivity)).mp mass
    change 1/2 * (2:ℝ)^(b-1) ≤ S.card at m
    have e : (2:ℝ)^(b-1)*2 = 2^b := by rw [← pow_succ,Nat.sub_add_cancel hb]
    linarith
  by_contra! none
  let w := fun x => (width (ts.map compileTree) x : ℝ)
  have low : (S.card:ℝ) * (64*t) ≤ ∑ x, w x := by
    calc
      _ = ∑ _x ∈ S, (64:ℝ)*t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, w x := by
        apply sum_le_sum
        intro x hx
        have h := none x (mem_inter.mp hx).2
        unfold w; exact_mod_cast h.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have upper := budget_mean ts hq len
  have upper' : ∑ x, w x ≤ 8*t*(2:ℝ)^b := (div_le_iff₀ (by positivity)).mp upper
  have h := mul_le_mul_of_nonneg_right fourth (Nat.cast_nonneg t)
  have pos : 0 < (2:ℝ)^b*t := by positivity
  linarith

end Multi.Hard.LogRows
