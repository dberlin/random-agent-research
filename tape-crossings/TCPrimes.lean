import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A quantitative substitute for the PNT in (1). Chebyshev's factorial quotient
has weights 0 or 1 and weight 1 throughout the first five quotient classes. -/
noncomputable section
namespace TapeCrossings
open Finset Real Filter Chebyshev
open ArithmeticFunction hiding log id

private def F (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, log i
private def T (n : ℕ) : ℝ := F (30*n) + F n - F (15*n) - F (10*n) - F (6*n)

private theorem weighted (n N : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Ioc 0 N, (↑(n / d) : ℝ) * Λ d := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + log ↑(n+1 : ℕ) := sum_Ioc_succ_top (Nat.zero_le _) _
    have e : (n+1).divisors = (Ioc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc, show n+1 ≠ 0 by omega, ne_eq, not_false_eq_true, and_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hn⟩,hd⟩, And.right⟩
    rw [h, ih (by omega), ← vonMangoldt_sum, e, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [add_mul]

private def weight (k : ℕ) : ℝ :=
  k + (↑(k/30) : ℝ) - ↑(k/2) - ↑(k/3) - ↑(k/5)

private theorem weight_bounds (k : ℕ) : 0 ≤ weight k ∧ weight k ≤ 1 ∧
    (0 < k → k < 6 → weight k = 1) := by
  have lo : k/2 + k/3 + k/5 ≤ k + k/30 := by omega
  have hi : k + k/30 ≤ k/2 + k/3 + k/5 + 1 := by omega
  have lo' : (↑(k/2) : ℝ) + ↑(k/3) + ↑(k/5) ≤ k + ↑(k/30) := by exact_mod_cast lo
  have hi' : (k : ℝ) + ↑(k/30) ≤ ↑(k/2) + ↑(k/3) + ↑(k/5) + 1 := by exact_mod_cast hi
  unfold weight
  refine ⟨by linarith, by linarith, fun h h' => ?_⟩
  have e : k + k/30 = k/2 + k/3 + k/5 + 1 := by omega
  have : (k : ℝ) + ↑(k/30) = ↑(k/2) + ↑(k/3) + ↑(k/5) + 1 := by exact_mod_cast e
  linarith

private theorem Tsum (n N : ℕ) (hn : 30*n ≤ N) :
    T n = ∑ d ∈ Ioc 0 N, weight (30*n/d) * Λ d := by
  unfold T
  rw [weighted _ N hn, weighted n N (by omega), weighted (15*n) N (by omega),
    weighted (10*n) N (by omega), weighted (6*n) N (by omega), ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have e (a b : ℕ) (hab : a*b = 30) (ha : 0 < a) : 30*n/d/a = b*n/d := by
    rw [Nat.div_div_eq_div_mul, mul_comm d, ← Nat.div_div_eq_div_mul, ← hab,
      mul_assoc, Nat.mul_div_cancel_left _ ha]
  simp only [weight, e 2 15 rfl (by decide), e 3 10 rfl (by decide),
    e 5 6 rfl (by decide), e 30 1 rfl (by decide), one_mul, sub_mul, add_mul]

private theorem psiSum (n N : ℕ) (hn : n ≤ N) :
    ψ n = ∑ d ∈ Ioc 0 N, if d ≤ n then Λ d else 0 := by
  rw [psi, Nat.floor_natCast, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Ioc]; omega

private theorem Tbound (n : ℕ) : T (4*n) - T (3*n) ≤
    ψ (↑(120*n : ℕ)) - ψ (↑(90*n : ℕ)) + ψ (↑(15*n : ℕ)) := by
  rw [Tsum _ (120*n) (by omega), Tsum _ (120*n) (by omega), psiSum _ (120*n) le_rfl,
    psiSum (90*n) (120*n) (by omega), psiSum (15*n) (120*n) (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hu⟩ := mem_Ioc.mp hd
  rw [show 30*(3*n) = 90*n by omega, ← sub_mul]
  have hw := (weight_bounds (30*(4*n)/d)).2.1
  obtain ⟨hw',_,he⟩ := weight_bounds (90*n/d)
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  rw [ite_eq_left hu]
  by_cases h₁ : d ≤ 90*n
  · rw [ite_eq_left h₁, sub_self, zero_add]
    by_cases h₂ : d ≤ 15*n
    · rw [ite_eq_left h₂]; exact mul_le_of_le_one_left hΛ (by linarith)
    · rw [ite_eq_right h₂, he (Nat.div_pos h₁ hd) ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hΛ
  · rw [ite_eq_right h₁, ite_eq_right (by omega : ¬d ≤ 15*n), sub_zero, add_zero]
    exact mul_le_of_le_one_left hΛ (by linarith)

private theorem increments (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    k * (log k + log n) ≤ F (k*(n+1)) - F (k*n) ∧
    F (k*(n+1)) - F (k*n) ≤ k * (log k + log (n+1)) := by
  have he : F (k*(n+1)) - F (k*n) = ∑ i ∈ Ioc (k*n) (k*(n+1)), log i := by
    unfold F
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (k*n)) (by rw [mul_add]; omega), add_sub_cancel_left]
  have hc : (Ioc (k*n) (k*(n+1))).card = k := by rw [Nat.card_Ioc, mul_add]; omega
  rw [he, ← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
  constructor
  · conv_lhs => lhs; rw [← hc]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => log_le_log (by positivity) ?_
    exact_mod_cast (mem_Ioc.mp hi).1.le
  · conv_rhs => lhs; rw [← hc]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => log_le_log (by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) ?_
    exact_mod_cast (mem_Ioc.mp hi).2

private theorem Tstep (n : ℕ) (hn : 100 ≤ n) : 35 * log 2 ≤ T (n+1) - T n := by
  have h : (2:ℝ)^35 * 15^15 * 10^10 * 6^6 * 101^31 ≤ 30^30 * 100^31 := by norm_num
  have hh := log_le_log (by positivity) h
  simp (disch := positivity) only [log_mul, log_pow] at hh
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_le_log (by positivity : (0:ℝ) < 100*(n+1))
    (show (100:ℝ)*(n+1) ≤ 101*n by linarith)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hl
  have hg (k : ℕ) (hk : 0 < k) := increments n k (by omega) hk
  have ha := (hg 30 (by decide)).1
  have hb := (hg 1 (by decide)).1
  have hc := (hg 15 (by decide)).2
  have hd := (hg 10 (by decide)).2
  have he := (hg 6 (by decide)).2
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul, log_one] at ha hb hc hd he hh
  unfold T
  linarith only [ha,hb,hc,hd,he,hh,hl]

private theorem Tgrowth (n : ℕ) (hn : 100 ≤ n) :
    (n:ℝ) * (35 * log 2) ≤ T (4*n) - T (3*n) := by
  have h (m : ℕ) : (m:ℝ) * (35 * log 2) ≤ T (3*n+m) - T (3*n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih, Tstep (3*n+m) (by omega)]
  simpa only [show 3*n+n = 4*n by omega] using h n

def intervalPrimes (t : ℕ) := (Ioc (90*t) (120*t)).filter Nat.Prime

private theorem theta_gap : ∀ᶠ t : ℕ in atTop,
    (t:ℝ)*log 2 ≤ θ (↑(120*t : ℕ)) - θ (↑(90*t : ℕ)) := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have ht : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100,
    ht.eventually (eventually_ge_atTop (120*C^2 / (2*log 2)^2))] with t hn ht'
  change _ ≤ (t:ℝ) at ht'
  have hs (u : ℕ) (hu : u ≤ 120*t) : ψ u - θ u ≤ 2*log 2*t := by
    refine (hC _).trans ?_
    have sq : (C * √(u:ℝ))^2 ≤ (2 * log 2 * t)^2 := by
      rw [mul_pow, sq_sqrt (by positivity), mul_pow (2 * log 2)]
      have hu' : (u:ℝ) ≤ 120*t := by exact_mod_cast hu
      have hl := (div_le_iff₀ (by positivity)).mp ht'
      calc
        _ ≤ C^2 * (120*t) := by gcongr
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) t)]
    exact le_of_sq_le_sq sq (by positivity)
  have a := (Tgrowth t hn).trans (Tbound t)
  have b := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (15*t))
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat] at b
  have c : (↑(15*t : ℕ) : ℝ) = 15*t := by norm_num
  rw [show 2 * log 2 * (↑(15*t : ℕ) : ℝ) = 2 * log 2 * (15*t) by rw [c]] at b
  linarith only [a, b, hs (120*t) le_rfl, hs (15*t) (by omega), theta_le_psi ↑(90*t : ℕ)]

theorem interval_density : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, 120*t ≤ 2^m →
    t ≤ (intervalPrimes t).card * m := by
  filter_upwards [theta_gap] with t h m hm
  have e : θ (↑(120*t : ℕ)) - θ (↑(90*t : ℕ)) =
      ∑ p ∈ intervalPrimes t, log p := by
    simp only [theta, Nat.floor_natCast, intervalPrimes, sum_filter]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (90*t)) (by omega : 90*t ≤ 120*t),
      add_sub_cancel_left]
  rw [e] at h
  have hi : (t:ℝ)*log 2 ≤ (↑((intervalPrimes t).card * m) : ℝ)*log 2 := by
    conv_rhs => rw [Nat.cast_mul, mul_assoc, ← log_pow (2:ℝ) m, ← nsmul_eq_mul, ← sum_const]
    refine h.trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hr).2.trans hm)
  exact_mod_cast (le_of_mul_le_mul_right hi (log_pos (by norm_num : (1:ℝ) < 2)))

#print axioms interval_density
end TapeCrossings
