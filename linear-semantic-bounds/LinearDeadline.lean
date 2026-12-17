import Superlinear
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A fixed linear deadline, with no per-coordinate read bound. The rate is
independent of the program, the number of witnesses and the density exponent. -/
namespace LinearDeadline
open GrowingBudget Filter Real

/-- Theorem 1, with the size and reciprocal density in bits. -/
theorem tradeoff (K : ℝ) (hk : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N),
      (T:ℝ) ≤ K*m → P.Sound T → (P.accepted T).Nonempty →
      c*m ≤ logb 2 N + logb 2 ((2:ℝ)^m / (P.accepted T).card) := by
  have ht : 0 < tower K := exp_pos _
  refine ⟨(tower K)⁻¹,by positivity,?_⟩
  filter_upwards [size_density] with m h N T P ht hs hn
  simpa only [inv_mul_eq_div,Program.cost,Real.logb,add_div] using h K hk P ht hs hn

/-- An inverse-polynomial fraction of accepted inputs suffices. -/
theorem dense_size (K : ℝ) (hk : 1 ≤ K) (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N),
      (T:ℝ) ≤ K*m → P.Sound T → 2^m ≤ (m+1)^d * (P.accepted T).card →
      (2:ℝ)^(c*m) ≤ N := by
  obtain ⟨a,ha,htr⟩ := tradeoff K hk
  have l : 0 < log 2 := by positivity
  have hd : (0:ℝ) < d+1 := by positivity
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hsmall := lim.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < a * log 2 / (4*((d:ℝ)+1)) by positivity))
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [htr,hsmall,eventually_ge_atTop 1] with m h hl hm N T P ht hs hc
  have hpos : 0 < (P.accepted T).card := Nat.pos_of_mul_pos_left
    ((show 0 < 2^m by positivity).trans_le hc)
  have hsize := h P ht hs (Finset.card_pos.mp hpos)
  have npos : 0 < N := Nat.zero_lt_of_lt P.source.isLt
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have sl : log (m+1:ℝ) ≤ a * log 2 / (4*((d:ℝ)+1)) * (m+1) := by
    change ‖log ((m:ℝ)+1)‖ ≤ _ * ‖(m:ℝ)+1‖ at hl
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)] at hl
    exact (le_abs_self _).trans hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at sl
  have hcost : log ((2:ℝ)^m / (P.accepted T).card) ≤ d * log (m+1:ℝ) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  rw [Real.logb,Real.logb,← add_div,le_div_iff₀ l] at hsize
  rw [← log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by norm_num)]
  linarith only [hsize,hcost,sl,log_nonneg (show 1 ≤ (m:ℝ)+1 by linarith),
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ a * log 2 by positivity)]

/-- Including queries of the leading bit changes neither the node count
nor the number of charged tests when the bit is hardwired. -/
theorem prime_size (K : ℝ) (hk : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      (T:ℝ) ≤ K*n → P.TestsPrimes T → (2:ℝ)^(c*n) ≤ N := by
  obtain ⟨a,ha,h⟩ := dense_size (2*K) (by linarith) 2
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨a/2,by positivity,eventually_atTop.2 ⟨max M 20 + 1,?_⟩⟩
  rintro (_|m) hm N T P ht hp
  · omega
  let j : Fin m := ⟨0,by omega⟩
  let Q := P.hardwire j
  have hs : Q.Sound T := fun x hx => hp.2 x ((Program.hardwire_iff j).mp hx)
  have hc : Q.Complete T := fun x hx => (Program.hardwire_iff j).mpr (hp.1 x hx)
  have ht' : (T:ℝ) ≤ 2*K*m := by
    push_cast at ht
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hρ := Q.accepted_density (by omega) hc
  have hcard : 2^m ≤ (m+1)^2 * (Q.accepted T).card :=
    hρ.trans (Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)))
  apply le_trans _ (hM m (by omega) Q ht' hs hcard)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  nlinarith

#print axioms tradeoff
#print axioms dense_size
#print axioms prime_size
end LinearDeadline
