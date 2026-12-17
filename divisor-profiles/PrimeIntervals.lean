module
public import Mathlib.NumberTheory.Chebyshev
import BudgetRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Chebyshev's 2,3,5,30 factorial ratio gives enough primes in a 4:3
interval for the balanced-products promise, without invoking the PNT. -/
@[expose] public section
namespace DivisorProfiles
noncomputable section
open Finset Real Filter Chebyshev GrowingBudget
open ArithmeticFunction hiding log
open scoped ArithmeticFunction

def lf (n : ℕ) := ∑ i ∈ range n, log ((i:ℝ)+1)

theorem lf_sum (n N : ℕ) (hn : n ≤ N) :
    lf n = ∑ d ∈ range (N+1), ((n/d:ℕ):ℝ) * Λ d := by
  have one (i) (hi : i ∈ range n) : log ((i:ℝ)+1) =
      ∑ d ∈ range (N+1), if d ∣ i+1 then Λ d else 0 := by
    rw [← sum_filter,← Nat.cast_add_one,← vonMangoldt_sum]
    apply sum_subset
    · intro d hd
      have := Nat.divisor_le hd; have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.dvd_of_mem_divisors hd⟩
    · intro d hd hx
      exact (hx (Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩)).elim
  rw [lf,sum_congr rfl one,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]

private def ratio (t : ℕ) := lf (30*t) - lf (15*t) - lf (10*t) - lf (6*t) + lf t

private theorem sieve_coeff (x : ℕ) :
    let r := (x:ℝ) - ((x/2:ℕ):ℝ) - ((x/3:ℕ):ℝ) - ((x/5:ℕ):ℝ) + ((x/30:ℕ):ℝ)
    0 ≤ r ∧ r ≤ 1 ∧ (1 ≤ x → x < 6 → r = 1) := by
  have a : x/2+x/3+x/5 ≤ x+x/30 := by omega
  have b : x+x/30 ≤ x/2+x/3+x/5+1 := by omega
  have c : 1 ≤ x → x < 6 → x+x/30 = x/2+x/3+x/5+1 := by omega
  dsimp only
  refine ⟨?_,?_,fun hl hu => ?_⟩
  · have h : ((x/2:ℕ):ℝ) + (x/3:ℕ) + (x/5:ℕ) ≤ x + ((x/30:ℕ):ℝ) := by exact_mod_cast a
    linarith
  · have h : (x:ℝ) + (x/30:ℕ) ≤ (x/2:ℕ) + (x/3:ℕ) + (x/5:ℕ) + (1:ℝ) := by exact_mod_cast b
    linarith
  · have h : (x:ℝ) + (x/30:ℕ) = (x/2:ℕ) + (x/3:ℕ) + (x/5:ℕ) + (1:ℝ) := by exact_mod_cast c hl hu
    linarith

private theorem sieve (t : ℕ) : ratio t ≤ ψ (30*t) ∧ ψ (30*t) ≤ ratio t + ψ (5*t) := by
  let N := 30*t
  let w := fun d : ℕ => ((30*t/d:ℕ):ℝ) - ((15*t/d:ℕ):ℝ) - ((10*t/d:ℕ):ℝ) -
    ((6*t/d:ℕ):ℝ) + ((t/d:ℕ):ℝ)
  have eq : ratio t = ∑ d ∈ range (N+1), w d * Λ d := by
    rw [ratio,lf_sum _ N le_rfl,lf_sum _ N (by unfold N; omega),lf_sum _ N (by unfold N; omega),
      lf_sum _ N (by unfold N; omega),lf_sum _ N (by unfold N; omega)]
    simp only [w,N,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  have hw (d : ℕ) : 0 ≤ w d ∧ w d ≤ 1 ∧ (1 ≤ N/d → N/d < 6 → w d = 1) := by
    have e (k : ℕ) : N/d/k = N/k/d := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d k]
    have h := sieve_coeff (N/d)
    dsimp only at h
    rw [e 2,e 3,e 5,e 30,show N/2=15*t by unfold N; omega,show N/3=10*t by unfold N; omega,
      show N/5=6*t by unfold N; omega,show N/30=t by unfold N; omega] at h
    exact h
  have ps (n : ℕ) : ψ n = ∑ d ∈ range (n+1), Λ d := by
    rw [psi_eq_sum_Icc,Nat.floor_natCast,show Icc 0 n = range (n+1) by ext; simp]
  rw [eq,show (30:ℝ)*t = N by unfold N; push_cast; rfl,show (5:ℝ)*t = ↑(5*t:ℕ) by push_cast; rfl,ps,ps]
  constructor
  · exact sum_le_sum fun d _ => mul_le_of_le_one_left vonMangoldt_nonneg (hw d).2.1
  · rw [← sub_le_iff_le_add,← sum_range_add_sum_Ico _ (show 5*t+1 ≤ N+1 by unfold N; omega),
      add_sub_cancel_left]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico (5*t+1) (N+1))
      (fun _ hx => mem_range.mpr (mem_Ico.mp hx).2) (fun i _ _ => mul_nonneg (hw i).1 vonMangoldt_nonneg))
    apply sum_le_sum; intro d hd
    obtain ⟨hl,hu⟩ := mem_Ico.mp hd
    have h := (hw d).2.2 ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by unfold N; omega))
    rw [h,one_mul]

private theorem factor (k t : ℕ) (hk : 1 ≤ k) :
    let main := (k:ℝ) * lf t + k * t * log k
    main - k * (log k + log t) ≤ lf (k*t) ∧ lf (k*t) ≤ main := by
  induction t with
  | zero => simp [lf,mul_nonneg (Nat.cast_nonneg k) (log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k))]
  | succ t ih =>
    let S := ∑ i ∈ range k, log (((k*t+i:ℕ):ℝ)+1)
    have hi : S ≤ k * log ((k:ℝ)*(t+1)) := by
      rw [show (k:ℝ) * log ((k:ℝ)*(t+1)) = ∑ _i ∈ range k, log ((k:ℝ)*(t+1)) by simp]
      exact sum_le_sum fun i h => log_le_log (by positivity) (by
        have : k*t+i+1 ≤ k*(t+1) := by have := mem_range.mp h; rw [Nat.mul_succ]; omega
        exact_mod_cast this)
    have step : lf (k*(t+1)) = lf (k*t) + S := by rw [Nat.mul_succ,lf,sum_range_add]; rfl
    have st : lf (t+1) = lf t + log ((t:ℝ)+1) := sum_range_succ _ _
    have pos : (0:ℝ) < k := by exact_mod_cast hk
    dsimp only at ih ⊢
    rw [step,st,Nat.cast_succ]
    rw [log_mul pos.ne' (by positivity)] at hi
    constructor
    · by_cases ht : t = 0
      · subst t
        have low : 0 ≤ S := sum_nonneg fun i _ => log_nonneg (by simp)
        simpa [lf] using low
      have lo : (k:ℝ) * log ((k:ℝ)*t) ≤ S := by
        calc
          _ = ∑ _i ∈ range k, log ((k:ℝ)*t) := by simp
          _ ≤ S := sum_le_sum fun i _ => log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
      rw [log_mul pos.ne' (by positivity)] at lo
      linarith only [ih.1,lo]
    · linarith

private def slope := 30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6

private theorem slope_lower : 32 * log 2 ≤ slope := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : log (a*b) = log a + log b :=
    log_mul ha.ne' hb.ne'
  have a := h 15 2 (by norm_num) (by norm_num)
  have b := h 10 3 (by norm_num) (by norm_num)
  have c := h 6 5 (by norm_num) (by norm_num)
  have d := log_le_log (by norm_num : (0:ℝ) < 30) (show (30:ℝ) ≤ 2^5 by norm_num)
  have e := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ 5 by norm_num)
  rw [log_pow] at d e
  norm_num only [Nat.cast_ofNat, show (15:ℝ)*2=30 by norm_num,
    show (10:ℝ)*3=30 by norm_num,show (6:ℝ)*5=30 by norm_num] at a b c d e
  unfold slope
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 3 by norm_num)]

private theorem ratio_est (n : ℕ) (hn : 1 ≤ n) :
    |ratio n - slope*n| ≤ 1000 + 31 * log n := by
  have a := factor 30 n (by decide)
  have b := factor 15 n (by decide)
  have c := factor 10 n (by decide)
  have d := factor 6 n (by decide)
  norm_num only [Nat.cast_ofNat] at a b c d
  unfold ratio slope
  have h := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 30),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem theta_gap : ∀ᶠ t : ℕ in atTop, (t:ℝ)/2 ≤ θ (120*t) - θ (90*t) := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (10000+100*|C|)),eventually_ge_atTop 1]
    with t ht ht1
  change 10000+100*|C| ≤ √(t:ℝ) at ht
  have hr (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      |ratio (k*t) - slope*(k*t)| ≤ 1000 + 124 * √(t:ℝ) := by
    have h := ratio_est (k*t) (Nat.mul_pos hk ht1)
    rw [Nat.cast_mul] at h
    refine h.trans (add_le_add_right ?_ _)
    have b : √((k:ℝ)*t) ≤ 2*√(t:ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact_mod_cast hk'⟩) (by positivity)
    have a := Real.log_le_rpow_div (by positivity : 0 ≤ (k:ℝ)*t) (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at a; linarith
  have z (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 120) : ψ (u*t) - θ (u*t) ≤ |C| * 11*√(t:ℝ) := by
    refine (hC _).trans ?_
    rw [Real.sqrt_mul hu,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩) (by positivity) (abs_nonneg _)) (by positivity)
  have a := (sieve (4*t)).1
  have b := (sieve (3*t)).2
  have c := abs_le.mp (hr 4 (by decide) (by decide))
  have d := abs_le.mp (hr 3 (by decide) (by decide))
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (30:ℝ)*4=120 by norm_num,
    show (30:ℝ)*3=90 by norm_num,show (5:ℝ)*3=15 by norm_num] at a b c d
  have e := theta_le_log4_mul_x (by positivity : 0 ≤ 15*(t:ℝ))
  rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at e
  have hlarge : 2000+248*√(t:ℝ) + 2*(|C| * 11*√(t:ℝ)) ≤ (t:ℝ)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sqrt_nonneg (t:ℝ)),sq_sqrt (Nat.cast_nonneg t),
      ht,abs_nonneg C,mul_nonneg (abs_nonneg C) (sqrt_nonneg (t:ℝ))]
  linarith only [a,b,c,d,e,hlarge,z 120 (by norm_num) le_rfl,z 15 (by norm_num) (by norm_num),
    theta_le_psi (90*t),mul_le_mul_of_nonneg_right slope_lower (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right half_le_log_two (Nat.cast_nonneg t)]

def intervalPrimes (t : ℕ) := (Ioc (90*t) (120*t)).filter Nat.Prime

theorem interval_density : ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, 120*t ≤ 2^k →
    t ≤ 2 * k * (intervalPrimes t).card := by
  filter_upwards [theta_gap] with t ht k hk
  have eq : θ (120*t) - θ (90*t) = ∑ p ∈ intervalPrimes t, log p := by
    rw [show (120:ℝ)*t = ↑(120*t:ℕ) by push_cast; rfl,show (90:ℝ)*t = ↑(90*t:ℕ) by push_cast; rfl,
      theta,theta,Nat.floor_natCast,Nat.floor_natCast,← Ioc_union_Ioc_eq_Ioc (b := 90*t)
      (Nat.zero_le _) (by omega : 90*t ≤ 120*t),filter_union,sum_union,add_sub_cancel_left]
    · rfl
    · exact disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp (mem_filter.mp hy).1).1.not_ge
        (mem_Ioc.mp (mem_filter.mp hx).1).2
  rw [eq] at ht
  have hi : (∑ p ∈ intervalPrimes t, log p) ≤ (intervalPrimes t).card * (k:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans hk
    have a := log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos : (0:ℝ) < p)
      (show (p:ℝ) ≤ 2^k by exact_mod_cast h)
    rw [log_pow] at a
    exact a.trans (mul_le_of_le_one_right (by positivity) log_two_le)
  exact_mod_cast (show (t:ℝ) ≤ 2*k*(intervalPrimes t).card by linarith)

#print axioms interval_density
end
end DivisorProfiles
