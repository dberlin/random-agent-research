module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import BudgetRate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset Real Filter Chebyshev GrowingBudget
open ArithmeticFunction hiding log id

private def L (n : ℕ) := ∑ i ∈ Ioc 0 n, log i

private theorem convolution (n d : ℕ) :
    L (n/d) = ∑ i ∈ Ioc 0 n, ((n/i/d:ℕ):ℝ) * Λ i := by
  have e (j : ℕ) (hj : j ∈ Ioc 0 (n/d)) : log j = ∑ i ∈ Ioc 0 n, if i ∣ j then Λ i else 0 := by
    have hp := (mem_Ioc.mp hj).1
    have hle := (mem_Ioc.mp hj).2.trans (Nat.div_le_self _ _)
    rw [← sum_filter,← vonMangoldt_sum]
    congr 1
    ext i
    simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hle⟩,h.1⟩,
      fun h => ⟨h.2,hp.ne'⟩⟩
  unfold L
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl; intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,mul_comm d i]

private def diff (n : ℕ) := L n - L (n/2) - L (n/3) - L (n/5) + L (n/30)
private def digit (a : ℕ) : ℝ := a - ((a/2:ℕ):ℝ) - ((a/3:ℕ):ℝ) - ((a/5:ℕ):ℝ) + ((a/30:ℕ):ℝ)

private theorem digit_bounds (a : ℕ) : 0 ≤ digit a ∧ digit a ≤ 1 ∧ (0 < a → a < 6 → digit a = 1) := by
  have step : a/2+a/3+a/5 ≤ a+a/30 ∧ a+a/30 ≤ 1 + (a/2+a/3+a/5) := by
    have h : a % 30 / 2 + a % 30 / 3 + a % 30 / 5 ≤ a % 30 ∧
        a % 30 ≤ 1 + (a % 30 / 2 + a % 30 / 3 + a % 30 / 5) := by
      exact (show ∀ i : Fin 30, i.val/2+i.val/3+i.val/5 ≤ i.val ∧ i.val ≤ 1+(i.val/2+i.val/3+i.val/5) by decide)
        ⟨_,Nat.mod_lt a (by decide)⟩
    omega
  have h₁ : ((a/2:ℕ):ℝ)+((a/3:ℕ):ℝ)+((a/5:ℕ):ℝ) ≤ a+((a/30:ℕ):ℝ) := by exact_mod_cast step.1
  have h₂ : (a:ℝ)+((a/30:ℕ):ℝ) ≤ 1+(((a/2:ℕ):ℝ)+((a/3:ℕ):ℝ)+((a/5:ℕ):ℝ)) := by exact_mod_cast step.2
  unfold digit; refine ⟨by linarith,by linarith,?_⟩
  intro ha hb
  interval_cases a <;> norm_num

private theorem sandwich (x : ℝ) : diff ⌊x⌋₊ ≤ ψ x ∧ ψ x ≤ diff ⌊x⌋₊ + ψ (x/6) := by
  let n := ⌊x⌋₊
  have d : diff n = ∑ i ∈ Ioc 0 n, digit (n/i) * Λ i := by
    have h : L n = ∑ i ∈ Ioc 0 n, ((n/i:ℕ):ℝ) * Λ i := by simpa using convolution n 1
    unfold diff; rw [h,convolution,convolution,convolution,convolution]
    simp only [← sum_sub_distrib,← sum_add_distrib,digit,sub_mul,add_mul]
  have e : ψ (x/6) = ∑ i ∈ Ioc 0 n, if i ≤ n/6 then Λ i else 0 := by
    unfold psi
    rw [← sum_filter, Nat.floor_div_ofNat]
    congr 1; ext i; simp [n]; omega
  change diff n ≤ _ ∧ _ ≤ diff n + _
  rw [d,e,← sum_add_distrib]
  constructor
  · apply sum_le_sum; intro i _
    exact mul_le_of_le_one_left vonMangoldt_nonneg (digit_bounds _).2.1
  · apply sum_le_sum; intro i hi
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hi
    split
    · exact le_add_of_nonneg_left (mul_nonneg (digit_bounds _).1 vonMangoldt_nonneg)
    · rename_i he
      have hu : n/i < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      rw [(digit_bounds _).2.2 (Nat.div_pos hl hp) hu,one_mul,add_zero]

private def slope := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30
private theorem slope_lower : 11/10*log 2 ≤ slope := by
  have h₁ := log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ 3 by norm_num)
  have h₂ := log_le_log (show (0:ℝ) < 2^2 by norm_num) (show (2:ℝ)^2 ≤ 5 by norm_num)
  rw [log_pow] at h₂; push_cast at h₂
  unfold slope
  rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)]
  linarith

private theorem diff_bounds {x : ℝ} (hx : 30 ≤ x) :
    slope*x - 5*log x - 1 ≤ diff ⌊x⌋₊ ∧ diff ⌊x⌋₊ ≤ slope*x + 5*log x - 1 := by
  let f := fun d => x/d * (log x - log d) - x/d + 1
  have approx (d : ℕ) (hd : 1 ≤ (d:ℝ)) (hd' : (d:ℝ) ≤ 30) :
      f d - log x ≤ L (⌊x⌋₊ / d) ∧ L (⌊x⌋₊ / d) ≤ f d + log x := by
    have dp : (0:ℝ) < d := by linarith
    have hu : 1 ≤ x / d := (one_le_div dp).mpr (by linarith)
    have hl := log_le_log (by linarith : 0 < x/d) (div_le_self (by linarith : 0 ≤ x) hd)
    have a := le_sum_log hu
    have b := sum_log_le hu
    rw [log_div (by linarith) dp.ne'] at hl a b
    unfold L f
    rw [← Nat.floor_div_natCast]
    constructor <;> linarith
  have h₁ := approx 1 (by norm_num) (by norm_num)
  have h₂ := approx 2 (by norm_num) (by norm_num)
  have h₃ := approx 3 (by norm_num) (by norm_num)
  have h₅ := approx 5 (by norm_num) (by norm_num)
  have h₆ := approx 30 (by norm_num) (by norm_num)
  have eq : f 1-f 2-f 3-f 5+f 30 = slope*x - 1 := by unfold f slope; rw [log_one]; ring
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.div_one] at h₁ h₂ h₃ h₅ h₆
  unfold diff; constructor <;> linarith

/-- A uniform short-interval estimate from the 30-periodic Chebyshev weight.
No prime number theorem is needed. -/
def interval (x : ℝ) := (Ioc ⌊3*x/4⌋₊ ⌊x⌋₊).filter Nat.Prime

theorem interval_count : ∀ᶠ x : ℝ in atTop, x ≤ 512*log x*(interval x).card := by
  filter_upwards [eventually_ge_atTop (40:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 200000)] with x hx hl
  have hp : 0 < x := by linarith
  let y := 3*x/4
  have hy : 30 ≤ y := by unfold y; linarith
  have hy' : y ≤ x := by unfold y; linarith
  have low := (diff_bounds (show 30 ≤ x by linarith)).1.trans (sandwich x).1
  have high := (sandwich y).2.trans (add_le_add (diff_bounds hy).2 (psi_le (show 1 ≤ y/6 by linarith)))
  have e : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  rw [e] at high
  have hlog := log_le_log (by linarith : 0 < y) hy'
  have hsm : √(y/6) * log (y/6) ≤ √x * log x := by
    have hv : 1 ≤ y/6 := by linarith
    have h' : y/6 ≤ x := by linarith
    have := log_nonneg hv
    gcongr
  have s : 10000*log x ≤ √x := by
    have h : (log x/4)^2 ≤ exp (log x/2) := by
      rw [show log x/2 = (2:ℕ)*(log x/4) by push_cast; ring,exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (log x/4)]) _
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp]
    rw [show log x * (1/2) = log x/2 by ring]
    nlinarith
  have hsmall : 10000*(√x*log x) ≤ x := by nlinarith [mul_le_mul_of_nonneg_left s (sqrt_nonneg x),sq_sqrt hp.le]
  have hsmall' : log x ≤ √x*log x := le_mul_of_one_le_left (by linarith) (by linarith)
  have gap : x/512 ≤ θ x - θ y := by
    have hsl := mul_le_mul_of_nonneg_right slope_lower hp.le
    have hl2 := mul_le_mul_of_nonneg_right half_le_log_two hp.le
    unfold y at *
    linarith only [low,high,psi_sub_theta_le (show 1 ≤ x by linarith),theta_le_psi (3*x/4),hlog,hsm,hsl,hl2,hsmall,hsmall',hp]
  have eq : θ x - θ y = ∑ i ∈ interval x, log i := by
    unfold theta interval
    rw [sub_eq_iff_eq_add',sum_filter,sum_filter,sum_filter, sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hy')]
  rw [eq] at gap
  have upper : (∑ i ∈ interval x, log i) ≤ ∑ _ ∈ interval x, log x := by
    apply sum_le_sum; intro i hi
    obtain ⟨h,hp⟩ := mem_filter.mp hi
    exact log_le_log (Nat.cast_pos.mpr hp.pos) ((Nat.cast_le.mpr (mem_Ioc.mp h).2).trans (Nat.floor_le (by linarith)))
  rw [sum_const,nsmul_eq_mul] at upper
  linarith
#print axioms interval_count
end AdaptiveDivisorBounds
