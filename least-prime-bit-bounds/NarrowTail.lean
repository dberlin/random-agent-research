module
public import NarrowTailRepeat
public import NarrowMass
public import NarrowScales

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset Filter GrowingBudget SieveModel
open scoped Classical

private lemma cap_pow (C k : ℕ) (hk : 8 ≤ k) : (k:ℝ)^C ≤ (2:ℝ)^(cap C k) := by
  have kp : 0 < k := by omega
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil ((C:ℝ) * logb 2 k))
  conv_lhs at h => rw [mul_comm,rpow_mul (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity),rpow_natCast]
  rw [rpow_natCast] at h
  exact h

/-- A single cap works for all bit lengths and all k, given a cubic ratio bound.
The exponential tilt costs at most e^16 times the sixteenth power of the ratio. -/
theorem many_uniform (K γ : ℝ) (hg : 0 < γ) :
    ∃ C : ℕ, 0 < C ∧ ∀ m d k p : ℕ, 0 < d → d ≤ m+3 → 8 ≤ k → 0 < p →
      (m+3:ℝ) ≤ K*k^3*d → ((many m d (cap C k) p).card:ℝ) ≤ γ*2^m/(p*(m+3:ℝ)) := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (16 * exp 16 * K^17 / γ) (by norm_num : (1:ℝ) < 2)
  refine ⟨t+51,by omega,?_⟩
  intro m d k p hd hdm hk hp hr
  let r : ℝ := (m+3:ℝ)/d
  let H := harmonic (highPrimes m d)
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ K*k^3 := (div_le_iff₀ (by positivity)).mpr hr
  have hH : H ≤ 8*(1 + log r) := by
    have hh := high_harmonic (V:=highPrimes m d) hd hdm fun q hq => by
      obtain ⟨hq,hgt⟩ := mem_filter.mp hq
      exact ⟨(Nat.mem_primesLE.mp hq).2,hgt,(Nat.mem_primesLE.mp hq).1⟩
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hh
  have he : exp (2*H) ≤ exp 16 * r^16 := calc
    _ ≤ exp (16 + (16:ℕ)*log r) := by rw [exp_le_exp]; push_cast; linarith only [hH]
    _ = _ := by rw [exp_add,exp_nat_mul,exp_log rp]
  have hcap : 16 * r * exp (2*H) ≤ γ * 2^(cap (t+51) k) := calc
    _ ≤ 16 * r * (exp 16 * r^16) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 16 * exp 16 * r^17 := by ring
    _ ≤ 16 * exp 16 * (K*k^3)^17 := by gcongr
    _ = 16 * exp 16 * K^17 * (k:ℝ)^51 := by ring
    _ ≤ (γ * (k:ℝ)^t) * (k:ℝ)^51 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm γ,← div_le_iff₀ hg]
      exact ht.le.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ k by omega)) _)
    _ ≤ _ := by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (cap_pow _ _ hk) hg.le
  apply (many_count m d (cap (t+51) k) p hd hp).trans
  have h0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul_of_nonneg_left (factorial_tail _ _ h0) (by positivity)).trans
  unfold r at hcap
  field_simp at hcap ⊢
  linarith only [hcap]

private lemma repeat_small (γ : ℝ) (hg : 0 < γ) : ∀ᶠ m : ℕ in atTop,
    ∀ d : ℕ, 1000*log m ≤ d → 32*(m+3:ℝ) ≤ γ * 2^d := by
  filter_upwards [eventually_ge_atTop 3,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (64/γ))] with m hm hm' d hd
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have h2 : (m:ℝ)^2 ≤ 2^d := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hd,log_natCast_nonneg m,mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg (α:=ℝ) d)]
  have h64 := (div_le_iff₀ hg).mp hm'
  exact le_trans (by nlinarith only [h3,mul_le_mul_of_nonneg_right h64 mp.le])
    (mul_le_mul_of_nonneg_left h2 hg.le)

/-- The normalized error on the exact sieve event is uniformly small, including
both repeated-prime exceptions and products containing too many distinct primes. -/
theorem tail (A : ℕ) (hA : 100 ≤ A) (γ : ℝ) (hg : 0 < γ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 8 ≤ k → Large A m k →
    let d := bits A m k
    ∀ Q, dyadic d Q → (∑ x ∈ bad m d (cap C k) Q, light Q (number x)) ≤
      γ * 2^m * harmonic Q / (m+3:ℝ) := by
  have ha : 64 ≤ A := by omega
  let K := 20480000 * (A:ℝ)^2
  obtain ⟨C,hC,hc⟩ := many_uniform K (γ/2) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [repeat_small (γ/2) (by positivity),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (10^20))] with m he hl k hk hm
  change 10^20 ≤ log m at hl
  intro d
  obtain ⟨hlow,_,_,hu⟩ := scale_bounds hA hk hm hl
  have hlog : 1000*log m ≤ d := hlow.trans (Nat.cast_le.mpr (Nat.div_le_self _ _))
  have hd : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith only [hl,hlog])
  have hdm : d ≤ m+3 := (Nat.div_le_self _ _).trans (by omega)
  have hr : (m+3:ℝ) ≤ K*k^3*d := calc
    _ ≤ 1024*(A:ℝ)*moments A k*d := by exact_mod_cast hu
    _ ≤ 1024*(A:ℝ)*(20000*A*k^2*log k)*d := by gcongr; exact (moments_bounds ha hk).2
    _ ≤ 1024*(A:ℝ)*(20000*A*k^2*k)*d := by
      gcongr
      have kp : 0 < k := by omega
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < k by positivity)]
    _ = _ := by unfold K; ring
  intro Q hQ
  unfold light harmonic
  rw [sum_comm,mul_sum,sum_div]
  apply sum_le_sum
  intro p hp
  obtain ⟨pp,pl,_⟩ := hQ p hp
  have pp' := pp.pos
  refine (bad_count m d (cap C k) p Q hp pl).trans ?_
  have hs : 32 * 2^m / (p * (2:ℝ)^d) ≤ γ/2 * 2^m / (p*(m+3:ℝ)) := by
    have h := he d hlog
    field_simp at h ⊢
    linarith only [h]
  apply (add_le_add hs (hc m d k p hd hdm hk pp' hr)).trans
  exact le_of_eq (by rw [← div_div]; ring)

#print axioms many_uniform
#print axioms tail
end LeastPrimeBitBounds.Narrow
