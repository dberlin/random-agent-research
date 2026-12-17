module
public import PrimeIntervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! The required one-sided Mertens estimate. First sum von Mangoldt by
counting divisors in the factorial; remove the higher prime powers using
Chebyshev's square-root bound, then sum by parts a second time. -/
@[expose] public section
namespace DivisorProfiles
noncomputable section
namespace Harmonic
open Finset Real Filter Chebyshev
open ArithmeticFunction hiding log
open scoped ArithmeticFunction

private theorem log_step {x : ℝ} (hx : 0 < x) : log (x+1) - log x ≤ 1/x := by
  rw [← log_div (by positivity) hx.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans_eq
  field_simp; ring

private theorem factorial (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*log n - n ≤ lf n ∧ lf n ≤ (n:ℝ)*log n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [lf]
  | succ n hn ih =>
    have add : lf (n+1) = lf n + log ((n:ℝ)+1) := sum_range_succ _ _
    have np : 0 < (n:ℝ) := by positivity
    have log := (le_div_iff₀ np).mp (log_step np)
    rw [add,Nat.cast_succ]
    constructor <;> nlinarith [Real.log_le_log np (show (n:ℝ) ≤ n+1 by linarith)]

private def L (n : ℕ) := ∑ i ∈ Ioc 0 n, Λ i / i
private def W (n : ℕ) := ∑ i ∈ Ioc 0 n, if i.Prime then log i / i else 0
private def E (n : ℕ) := ψ n - θ n

private theorem mangoldt (n : ℕ) (hn : 1 ≤ n) :
    log n - 1 ≤ L n ∧ L n ≤ log n + (log 4 + 4) := by
  have a := factorial n hn
  have eq : lf n = ∑ d ∈ Ioc 0 n, (↑(n/d:ℕ):ℝ)*Λ d := by
    rw [lf_sum _ n le_rfl,range_eq_Ico,Ico_add_one_right_eq_Icc,← sum_Ioc_add_eq_sum_Icc (Nat.zero_le _)]
    simp
  have le (d : ℕ) (hd : d ∈ Ioc 0 n) :
      (↑(n/d:ℕ):ℝ)*Λ d ≤ (n:ℝ)*(Λ d/d) ∧
      (n:ℝ)*(Λ d/d) ≤ (↑(n/d:ℕ):ℝ)*Λ d + Λ d := by
    have pos : 0 < d := (mem_Ioc.mp hd).1
    have e : (n:ℝ)*(Λ d/d) = n / (d:ℝ) * Λ d := by ring
    rw [e,← add_one_mul]
    constructor <;> apply mul_le_mul_of_nonneg_right _ (by simp)
    · rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n d
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/d))).le
  have first : lf n ≤ (n:ℝ)*L n := by rw [eq,L,mul_sum]; exact sum_le_sum fun i hi => (le i hi).1
  have last : (n:ℝ)*L n ≤ lf n + ψ n := by
    rw [eq,L,mul_sum,psi,Nat.floor_natCast,← sum_add_distrib]
    exact sum_le_sum fun i hi => (le i hi).2
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity) <;>
    linarith only [first,last,a.1,a.2,psi_le_const_mul_self (Nat.cast_nonneg n)]

private theorem next (n : ℕ) : L (n+1) - W (n+1) = L n - W n + (E (n+1)-E n)/((n:ℝ)+1) := by
  have eq (k : ℕ) : E k = ∑ i ∈ Ioc 0 k, if ¬i.Prime then Λ i else 0 := by
    rw [E,psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  rw [eq,eq,L,W,L,W,sum_Ioc_succ_top (Nat.zero_le _),sum_Ioc_succ_top (Nat.zero_le _),
    sum_Ioc_succ_top (Nat.zero_le _)]
  by_cases p : (n+1).Prime <;> simp [p,vonMangoldt_apply_prime]
  ring

private theorem prime_estimate : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    log n - C ≤ W n ∧ W n ≤ log n + C := by
  obtain ⟨A,hA⟩ := psi_sub_theta_le_mul_sqrt
  let B := |A|
  have b : 0 ≤ B := abs_nonneg _
  have h (n : ℕ) : 0 ≤ E n ∧ E n ≤ B * √(n:ℝ) :=
    ⟨sub_nonneg.mpr (theta_le_psi _),(hA _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  have aux (n : ℕ) (hn : 1 ≤ n) : L n-W n ≤ 2*B*(1-1/√(n:ℝ)) + E n/n := by
    induction n,hn using Nat.le_induction with
    | base => simp [L,W,E,psi_one,theta_eq_zero_of_le_one]
    | succ n hn ih =>
      rw [next,Nat.cast_succ]
      have np : 0 < (n:ℝ) := by positivity
      have leap : E n / n - E n / ((n:ℝ)+1) ≤ 2*B*(1/√(n:ℝ) - 1/√((n:ℝ)+1)) := by
        calc
          _ = E n / ((n:ℝ)*(n+1)) := by field_simp; ring
          _ ≤ (B * √(n:ℝ)) / ((n:ℝ)*(n+1)) := div_le_div_of_nonneg_right (h _).2 (by positivity)
          _ = B * (1 / (√(n:ℝ)*((n:ℝ)+1))) := by field_simp; rw [sq_sqrt np.le]
          _ ≤ B * (2*(1 / √(n:ℝ) - 1 / √((n:ℝ)+1))) := by
            apply mul_le_mul_of_nonneg_left _ b
            field_simp
            have e := sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)
            have lo : 1 ≤ 2*√((n:ℝ)+1)*(√((n:ℝ)+1)-√(n:ℝ)) := by
              nlinarith only [sq_nonneg (√((n:ℝ)+1)-√(n:ℝ)),sq_sqrt np.le,e]
            convert mul_le_mul_of_nonneg_left lo (sqrt_nonneg ((n:ℝ)+1)) using 1
            · ring
            · nth_rw 1 [← e]
              ring
          _ = _ := by ring
      rw [sub_div]; linarith
  refine ⟨log 4+4+3*B,by linarith [show 0 ≤ log 4 by positivity],fun n hn => ?_⟩
  have sub : W n ≤ L n := by
    apply sum_le_sum; intro p _
    split
    · rename_i h; rw [vonMangoldt_apply_prime h]
    · exact div_nonneg (by simp) (by positivity)
  have up : E n / n ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (h n).2.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩) b)
  constructor <;> linarith only [up,aux n hn,(mangoldt n hn).1,(mangoldt n hn).2,sub,b,
    show 0 ≤ log 4 by positivity,show 0 ≤ B*(1/√(n:ℝ)) by positivity]

private theorem change_log {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (hu : b-a ≤ 1) :
    log b-log a ≤ (b-a)/b + (1/a-1/b) := by
  have bp : 0 < b := ha.trans_le hb
  rw [← log_div bp.ne' ha.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  field_simp; nlinarith

private theorem compare {a b : ℕ} {C : ℝ} (ha : 2 ≤ a) (hb : a ≤ b)
    (h : ∀ n : ℕ, 1 ≤ n → log n - C ≤ W n ∧ W n ≤ log n + C) :
    log (log b)-log (log a) - (2*C+1)/log a ≤
      ∑ p ∈ Ioc a b, if p.Prime then 1/(p:ℝ) else 0 := by
  let V := fun n : ℕ => W n-log n+C
  have al : 0 < log a := log_pos (by exact_mod_cast ha)
  have aux (b : ℕ) (hb : a ≤ b) : log (log b)-log (log a) + (V b+1)/log b - (V a+1)/log a ≤
      ∑ p ∈ Ioc a b, if p.Prime then 1/(p:ℝ) else 0 := by
    induction b,hb using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have np : 0 < (n:ℝ) := by linarith
      have l : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
      have up := log_le_log np (show (n:ℝ) ≤ n+1 by linarith)
      have lo := change_log l up ((log_step np).trans (div_le_self zero_le_one hn'))
      have g : V n / ((log ((n:ℝ)+1))) ≤ V n / log n := by
        apply div_le_div_of_nonneg_left _ l up
        unfold V; linarith [(h n (by omega)).1]
      have step : V (n+1)/log ((n:ℝ)+1) = V n/log ((n:ℝ)+1) -
          (log ((n:ℝ)+1) - log n)/log ((n:ℝ)+1) + (if (n+1).Prime then 1/((n:ℝ)+1) else 0) := by
        unfold V W; rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
        have pl := l.trans_le up
        split <;> field_simp <;> ring
      rw [sum_Ioc_succ_top hn,Nat.cast_succ,add_div (V (n+1)),step]
      rw [add_div (V n)] at ih
      linarith
  have lp : 0 < log b := al.trans_le (log_le_log (by positivity) (by exact_mod_cast hb))
  have u : V a+1 ≤ 2*C+1 := by unfold V; linarith [(h a (by omega)).2]
  have v : 0 ≤ V b+1 := by unfold V; linarith [(h b (by omega)).1]
  linarith only [aux b hb,div_le_div_of_nonneg_right u al.le,div_nonneg v lp.le]

def primes (x D : ℝ) := (Ioc ⌊x^4⌋₊ ⌊x^D⌋₊).filter Nat.Prime

theorem lower {D H : ℝ} (hd : 5 ≤ D) (hh : H < log (D/4)) :
    ∀ᶠ x : ℝ in atTop, H ≤ ∑ p ∈ primes x D, 1/(p:ℝ) := by
  obtain ⟨C,hc,h⟩ := prime_estimate
  let r := exp H
  have hr : r < D/4 := (lt_log_iff_exp_lt (by linarith)).mp hh
  let z := (D+4*r)/2
  have hz : 0 < z := by unfold z; unfold r; positivity
  have gap : 0 < D-z := by unfold z; linarith
  have hg : H < log (z/4) := (lt_log_iff_exp_lt (by positivity)).mpr (by change r < _; unfold z; linarith)
  have pos : 0 < log (z/4)-H := sub_pos.mpr hg
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually (eventually_ge_atTop (1/(D-z))),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((2*C+1)/(log (z/4)-H)))] with x hx hx' hx''
  let a := ⌊x^4⌋₊
  let b := ⌊x^D⌋₊
  have xp : 0 < x := by linarith
  have x4 : x ≤ x^4 := le_self_pow₀ (by linarith) (by decide)
  have ha : 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  have hb : a ≤ b := Nat.floor_mono (by rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith))
  have xa : x ≤ a := by
    have up := Nat.lt_floor_add_one (x^4)
    unfold a; nlinarith [show x^2 ≤ x^4 by exact pow_le_pow_right₀ (by linarith) (by decide)]
  have lp : 0 < log x := log_pos (by linarith)
  have la := log_le_log xp xa
  have ua : log a ≤ 4*log x := by simpa using (log_le_log (by positivity : (0:ℝ) < a) (Nat.floor_le (by positivity : 0 ≤ x^4)))
  have lb : z*log x ≤ log b := by
    have bl : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have bp : 0 < (b:ℝ) := by linarith
    have est := log_le_log (by positivity : 0 < x^D) (Nat.lt_floor_add_one (x^D)).le
    rw [log_rpow xp] at est
    have t := (log_step bp).trans (div_le_self zero_le_one bl)
    linarith only [show D*log x ≤ log ((b:ℝ)+1) from est,t,(div_le_iff₀ gap).mp hx']
  have main : log (z/4) ≤ log (log b) - log (log a) := by
    rw [← log_div (by linarith [mul_pos hz lp]) (by linarith)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith only [lb,mul_le_mul_of_nonneg_left ua hz.le]
  have cost : (2*C+1)/log a ≤ log (z/4)-H := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [(div_le_iff₀ pos).mp hx'',mul_le_mul_of_nonneg_left la pos.le]
  rw [primes,sum_filter]
  exact le_trans (by linarith only [cost,main]) (compare ha hb h)

#print axioms lower
end Harmonic
end
end DivisorProfiles
