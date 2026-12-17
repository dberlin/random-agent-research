module
public import BitPrimeMass
public import PrimeEnvelope
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A coarse, uniform substitute for the prime number theorem in progressions.
Only a fixed window on the logarithmic scale is needed. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Finset Filter ArithmeticFunction.vonMangoldt LSeries
open scoped Classical

private theorem upper_series {a : ZMod 4} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      ∑' n, residueClass a n / (n:ℝ)^x ≤ C + (Nat.totient 4 : ℝ)⁻¹ / (x-1) := by
  open Complex in
    have H {x : ℝ} (hx : 1 < x) :
        ∑' n, residueClass a n / (n : ℝ) ^ x =
          (LFunctionResidueClassAux a x).re + (Nat.totient 4 : ℝ)⁻¹ / (x - 1) := by
      refine ofReal_injective ?_
      simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
        ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
      simp_rw [← LFunctionResidueClassAux_real ha hx,
        eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
        LSeries, term]
      refine tsum_congr fun n ↦ ?_
      split_ifs with hn
      · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
      · rfl
  have hc : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ ↦ trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx.1
  obtain ⟨C,hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc hc
  refine ⟨C,fun {x} hx => ?_⟩
  rw [H hx.1]
  exact add_le_add_left (hC _ (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx))) _

open Real

def classPrimes (a : ZMod 4) (d : ℕ) :=
  (Ioc (2^d) (2^(1024*d))).filter fun p => Nat.Prime p ∧ (p : ZMod 4) = a

private theorem lower_window {a : ZMod 4} (d : ℕ) (hd : 1 ≤ d) (x : ℝ)
    (hx : x = 1+1/(100*d:ℝ)) :
    ∑' n, residueClass a n / (n:ℝ)^x ≤
      (∑' n : ℕ, (if n.Prime then 0 else residueClass a n)/(n:ℝ)) +
      (∑ p ∈ Nat.primesLE (2^d), log p / p) +
      (∑ p ∈ classPrimes a d, log p / p) +
      (1/16:ℝ) * ∑' n, residueClass a n / (n:ℝ)^(1+1/(200*d:ℝ)) := by
  let y : ℝ := 1+1/(200*d:ℝ)
  let g (n : ℕ) := log n / n
  let h (n : ℕ) := residueClass a n / (n:ℝ)^y
  let A := Nat.primesLE (2^d)
  let B := classPrimes a d
  have hx' : 1 < x := by rw [hx]; exact lt_add_of_pos_right _ (by positivity)
  have hy' : 1 < y := lt_add_of_pos_right _ (by positivity)
  have summ (s : ℝ) (hs : 1 < s) : Summable (fun n : ℕ => residueClass a n / (n:ℝ)^s) :=
    summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))
  have st := summable_residueClass_non_primes_div a
  have sa : Summable ((A : Set ℕ).indicator g) := summable_of_ne_finset_zero (s := A)
    (fun n hn => Set.indicator_of_notMem hn _)
  have sb : Summable ((B : Set ℕ).indicator g) := summable_of_ne_finset_zero (s := B)
    (fun n hn => Set.indicator_of_notMem hn _)
  have sh : Summable h := summ y hy'
  have e (S : Finset ℕ) : ∑' n, (S : Set ℕ).indicator g n = ∑ n ∈ S, g n := by
    rw [tsum_eq_sum (s := S) (fun n hn => Set.indicator_of_notMem hn _)]
    exact sum_congr rfl fun n hn => Set.indicator_of_mem hn _
  change _ ≤ _ + (∑ n ∈ A, g n) + (∑ n ∈ B, g n) + (1/16:ℝ) * ∑' n, h n
  rw [← e A,← e B,← tsum_mul_left,← st.tsum_add sa,← (st.add sa).tsum_add sb,
    ← ((st.add sa).add sb).tsum_add (sh.mul_left _)]
  refine (summ x hx').tsum_le_tsum ?_ (((st.add sa).add sb).add (sh.mul_left _))
  intro n
  have hp : 0 ≤ residueClass a n := residueClass_nonneg _ _
  have h0 : 0 ≤ (if n.Prime then 0 else residueClass a n) / (n:ℝ) := by split <;> positivity
  have hs (S : Finset ℕ) : 0 ≤ (S : Set ℕ).indicator g n :=
    Set.indicator_apply_nonneg fun _ => div_nonneg (log_natCast_nonneg _) (by positivity)
  have hh : 0 ≤ h n := by unfold h; positivity
  have hn : residueClass a n / (n:ℝ)^x ≤ residueClass a n / n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    exact div_le_div_of_nonneg_left hp (by positivity) (by
      conv_lhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx'.le)
  by_cases pn : Nat.Prime n
  case neg => rw [ite_eq_right pn]; linarith [hs A,hs B]
  by_cases na : (n : ZMod 4) = a
  case neg =>
    have hz : residueClass a n = 0 := by simp [residueClass,Set.indicator,na]
    rw [hz,zero_div,ite_eq_left pn,zero_div]; linarith [hs A,hs B]
  have H : residueClass a n = log n := by
    rw [residueClass, Set.indicator_of_mem (by exact na), ArithmeticFunction.vonMangoldt_apply_prime pn]
  rw [H] at hn
  have hg : residueClass a n / (n:ℝ)^x ≤ g n := by rw [H]; exact hn
  by_cases ha : n ≤ 2^d
  · have hA := Set.indicator_of_mem (s := (A : Set ℕ)) (show n ∈ A from Nat.mem_primesLE.mpr ⟨ha,pn⟩) g
    linarith [hs B]
  by_cases hb : n ≤ 2^(1024*d)
  · have hB : n ∈ B := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hb⟩,pn,na⟩
    have := Set.indicator_of_mem (s := (B : Set ℕ)) hB g
    linarith [hs A]
  have hnp : (0:ℝ) < n := by exact_mod_cast pn.pos
  have hlarge : (2:ℝ)^(1024*d) ≤ n := by exact_mod_cast (lt_of_not_ge hb).le
  have hl : 16 ≤ (n:ℝ) ^ (x-y) := by
    rw [Real.rpow_def_of_pos hnp]
    have hlog := log_le_log (by positivity) hlarge
    rw [log_pow] at hlog
    push_cast at hlog
    have he : x-y = 1/(200*d:ℝ) := by rw [hx]; unfold y; field_simp; ring
    rw [he,show (16:ℝ) = exp (4*log 2) by rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)];norm_num,exp_le_exp]
    rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  rw [Real.rpow_sub hnp,le_div_iff₀ (by positivity)] at hl
  have ht : residueClass a n / (n:ℝ)^x ≤ (1/16:ℝ)*h n := by
    unfold h; field_simp; nlinarith only [mul_le_mul_of_nonneg_left hl hp]
  linarith [hs A,hs B]

theorem class_density {a : ZMod 4} (ha : IsUnit a) :
    ∀ᶠ d : ℕ in atTop, 1/1024 ≤ harmonic (classPrimes a d) := by
  obtain ⟨A,hA⟩ := LSeries_residueClass_lower_bound ha
  obtain ⟨B,hB⟩ := upper_series ha
  let C := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n)/(n:ℝ)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (A+B/16+C))
  filter_upwards [ht,eventually_ge_atTop 1] with d hd hd'
  change A+B/16+C ≤ (d:ℝ) at hd
  have hpos : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have h (t : ℝ) (ht : 1 ≤ t) : 1+1/(t*d:ℝ) ∈ Set.Ioc 1 2 := by
    have h1 : 1 ≤ t*(d:ℝ) := one_le_mul_of_one_le_of_one_le ht hpos
    exact ⟨lt_add_of_pos_right _ (by positivity),by
      have : 1/(t*d:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith⟩
  have hlo := hA (h 100 (by norm_num))
  have hup := hB (h 200 (by norm_num))
  rw [show Nat.totient 4 = 2 by decide,add_sub_cancel_left] at hlo hup
  push_cast at hlo hup
  have hm := lower_window (a := a) d hd' _ rfl
  have log_two_le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hs := (prime_sums d (Nat.primesLE (2^d)) (fun _ hp => (Nat.mem_primesLE.mp hp).symm)).1
  have he : (∑ p ∈ classPrimes a d, log p / p) ≤ (1024*d:ℝ)*harmonic (classPrimes a d) := by
    unfold harmonic
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have h1 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
    have h2 : (p:ℝ) ≤ (2:ℝ)^(1024*d) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hx := log_le_log h1 h2
    rw [log_pow] at hx; push_cast at hx
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith [log_two_le]) h1.le
  rw [div_div_eq_mul_div,div_one] at hlo hup
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<1024*d)
  unfold C at hd
  linarith only [hd,hlo,hup,hm,hs,he,hpos,mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) d)]
theorem thin {S : Finset ℕ} (hp : ∀ p ∈ S, 32 ≤ p) (hs : 1/1024 ≤ harmonic S) :
    ∃ Q ⊆ S, 1/1024 ≤ harmonic Q ∧ harmonic Q ≤ 1/16 := by
  induction S using Finset.induction_on with
  | empty => norm_num [harmonic] at hs
  | @insert p S he ih =>
    by_cases h : 1/1024 ≤ harmonic S
    · obtain ⟨Q,hq,hlo,hhi⟩ := ih (fun q h => hp q (mem_insert_of_mem h)) h
      exact ⟨Q,hq.trans (subset_insert ..),hlo,hhi⟩
    have h' : 1/(p:ℝ) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hp p (mem_insert_self ..))
    refine ⟨insert p S,Subset.rfl,hs,?_⟩
    rw [harmonic,sum_insert he]
    unfold harmonic at h
    linarith
#print axioms class_density
end LeastPrimeBitBounds.SieveModel
