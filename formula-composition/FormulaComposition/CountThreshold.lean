module

public import FormulaComposition.CountDense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real
open scoped Classical
noncomputable section

variable {k m : ℕ} {d a b : ℝ}

/-- Explicit tilted-moment tests. Strict slack leaves room for the cost
of all literal polarities, tree shapes and choices of the cuts. -/
structure Room (k : ℕ) (d : ℝ) (m : ℕ) : Prop where
  small : d < 1/5
  first : 0 < slack k (((1+d)*k)/2) 7 1
  second : 0 < slack k (2*((1+d)*k)/3) (15/4) 2
  third : 0 < slack k (5*((1+d)*k)/6) (41/25) m

theorem Room.down (h : Room k b m) (hab : a ≤ b) : Room k a m := by
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α := ℝ) k))
    (log_pos (by norm_num : (1 : ℝ) < 2)).le
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨lt_of_le_of_lt hab h1,?_,?_,?_⟩ <;> unfold slack at * <;> linarith

private theorem fixed_penalty : exp (-2) ≤ 0.136 ∧ exp (-4) ≤ 0.0185 ∧ exp (-6) ≤ 0.0025 := by
  have h (n : ℕ) := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le n
  have h2 := h 2; have h4 := h 4; have h6 := h 6
  rw [← exp_nat_mul] at h2 h4 h6
  norm_num at h2 h4 h6
  constructor; linarith
  constructor <;> linarith

private theorem cert (hd : d < 1/5)
    (h2 : 7 < k * ((1 - (1+d)/2) * 0.69 - 0.136))
    (h4 : 2 * (15/4) < k * ((1 - 2*(1+d)/3) * 0.69 - 0.0185))
    (r : ℝ) (hr : exp (-2 * m) ≤ r) (h6 : m * (41/25) < k * ((1 - 5*(1+d)/6) * 0.69 - r)) :
    Room k d m := by
  have hl : (0.69 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hkp : 0 ≤ (k : ℝ) := by positivity
  have hd' := mul_le_mul_of_nonneg_right hd.le hkp
  have hh1 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (k : ℝ) - (1+d)*k/2)
  have hh2 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (k : ℝ) - 2*((1+d)*k)/3)
  have hh3 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (k : ℝ) - 5*((1+d)*k)/6)
  have hp := fixed_penalty
  refine ⟨hd,?_,?_,?_⟩
  · unfold slack; norm_num; linarith [mul_le_mul_of_nonneg_left hp.1 hkp]
  · unfold slack; norm_num; linarith [mul_le_mul_of_nonneg_left hp.2.1 hkp]
  · unfold slack; linarith [mul_le_mul_of_nonneg_left hr hkp]

private theorem cert2 (hd : d < 1/5)
    (h2 : 7 < k * ((1 - (1+d)/2) * 0.69 - 0.136))
    (h4 : 2 * (15/4) < k * ((1 - 2*(1+d)/3) * 0.69 - 0.0185))
    (h6 : (2 : ℝ) * (41/25) < k * ((1 - 5*(1+d)/6) * 0.69 - 0.0185)) : Room k d 2 :=
  cert hd h2 h4 0.0185 (by rw [show -2 * ((2 : ℕ) : ℝ) = -4 by norm_num]; exact fixed_penalty.2.1)
    (by simpa using h6)

private theorem cert3 (hd : d < 1/5)
    (h2 : 7 < k * ((1 - (1+d)/2) * 0.69 - 0.136))
    (h4 : 2 * (15/4) < k * ((1 - 2*(1+d)/3) * 0.69 - 0.0185))
    (h6 : (3 : ℝ) * (41/25) < k * ((1 - 5*(1+d)/6) * 0.69 - 0.0025)) : Room k d 3 :=
  cert hd h2 h4 0.0025 (by rw [show -2 * ((3 : ℕ) : ℝ) = -6 by norm_num]; exact fixed_penalty.2.2)
    (by simpa using h6)

theorem table_bounds (k : ℕ) : (36 ≤ k → Room k 0.0032 2) ∧ (40 ≤ k → Room k 0.018 2) ∧
    (50 ≤ k → Room k 0.046 2) ∧ (56 ≤ k → Room k 0.058 2) ∧ (100 ≤ k → Room k 0.110 2) ∧
    (200 ≤ k → Room k 0.148 3) ∧ (500 ≤ k → Room k 0.175 3) ∧ (1000 ≤ k → Room k 0.186 3) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h
  all_goals
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    first | apply cert2 | apply cert3
    all_goals norm_num
    all_goals push_cast at hh
    all_goals linarith only [hh]

theorem room_eventually (hd : d < 1/5) : ∃ m : ℕ, ∀ᶠ k : ℕ in atTop, Room k d m := by
  let B := (1 - 5*(1+d)/6) * 0.69
  have hb : 0 < B := by unfold B; linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (1/B)
  have hq : exp (-2*m) < B := by
    rw [neg_mul, exp_neg, inv_lt_comm₀ (exp_pos _) hb]
    rw [one_div] at hm
    linarith [add_one_le_exp (2 * (m : ℝ)), Nat.cast_nonneg (α := ℝ) m]
  have h2 : 0 < (1 - (1+d)/2) * 0.69 - 0.136 := by linarith
  have h4 : 0 < (1 - 2*(1+d)/3) * 0.69 - 0.0185 := by linarith
  have h6 := sub_pos.mpr hq
  refine ⟨m, ?_⟩
  filter_upwards [eventually_cast (8 / ((1 - (1+d)/2) * 0.69 - 0.136)),
    eventually_cast (8 / ((1 - 2*(1+d)/3) * 0.69 - 0.0185)),
    eventually_cast ((m * (41/25) + 1) / (B - exp (-2*m)))] with k ha hb' hc
  exact cert hd (by linarith [(div_le_iff₀ h2).mp ha]) (by linarith [(div_le_iff₀ h4).mp hb'])
    _ le_rfl (by have := (div_le_iff₀ h6).mp hc; unfold B at this; linarith)

def deltaMax (k : ℕ) : ℝ := sSup {d : ℝ | ∃ m, Room k d m}

private theorem bounded (k : ℕ) : (1/5 : ℝ) ∈ upperBounds {d : ℝ | ∃ m, Room k d m} := by
  rintro d ⟨_,h⟩; exact h.small.le

theorem Room.le_deltaMax (h : Room k d m) : d ≤ deltaMax k :=
  le_csSup ⟨_,bounded k⟩ ⟨m,h⟩

theorem room_of_lt (hk : 36 ≤ k) (hd : d < deltaMax k) : ∃ m, Room k d m := by
  by_contra h
  apply (not_le.mpr hd)
  refine csSup_le ⟨0.0032,2,(table_bounds k).1 hk⟩ ?_
  rintro a ⟨m,ha⟩
  exact le_of_not_gt fun ht => h ⟨m,ha.down ht.le⟩

theorem deltaMax_limit : Tendsto deltaMax atTop (nhds (1/5 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨m,hm⟩ := room_eventually hb
    exact hm.mono fun _ h => hab.trans_le h.le_deltaMax
  · intro a ha
    filter_upwards [eventually_ge_atTop 36] with k hk
    exact lt_of_le_of_lt (csSup_le ⟨0.0032,2,(table_bounds k).1 hk⟩ (bounded k)) ha

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.table_bounds
#print axioms FormulaComposition.Count.deltaMax_limit
