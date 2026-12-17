module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset Filter SieveModel
open scoped Classical

variable {d n : ℕ} {U V : Finset ℕ}

private lemma band_harmonic (j : ℕ) (hj : 0 < j)
    (hV : ∀ p ∈ V, Nat.Prime p ∧ 2^j < p ∧ p ≤ 2^(j+1)) :
    (∑ p ∈ V, (1:ℝ)/p) ≤ 8 / (j+1:ℝ) := by
  have ht := Chebyshev.theta_le_log4_mul_x (x := (↑(2^(j+1):ℕ):ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log, show (4:ℝ) = 2^2 by norm_num,
    log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) j] at ht
  have sub : V ⊆ Nat.primesLE (2^(j+1)) := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(hV p hp).2.2,(hV p hp).1⟩
  have h := (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => log_natCast_nonneg p)).trans ht
  have ht' : (∑ p ∈ V, (1:ℝ)/p) * ((j:ℝ)*log 2 * 2^j) ≤ ∑ p ∈ V, log p := by
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have hp' : (2:ℝ)^j ≤ p := by exact_mod_cast (hV p hp).2.1.le
    have hl := log_le_log (by positivity) hp'
    rw [log_pow] at hl
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (lt_of_lt_of_le (by positivity) hp')]
    exact mul_le_mul hl hp' (by positivity) (log_natCast_nonneg _)
  have h4 : (∑ p ∈ V, (1:ℝ)/p) * j ≤ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < log 2 * 2^j by positivity)
    linarith only [ht'.trans h]
  rw [le_div_iff₀ (by positivity)]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith only [h4, mul_le_mul_of_nonneg_left hj' (show 0 ≤ ∑ p ∈ V, (1:ℝ)/p by positivity)]

/-- The large-prime mass depends on the ratio of the bit lengths. -/
theorem high_harmonic (hd : 0 < d) (hdn : d ≤ n)
    (hV : ∀ p ∈ V, Nat.Prime p ∧ 2^d < p ∧ p ≤ 2^n) :
    (∑ p ∈ V, (1:ℝ)/p) ≤ 8*(1 + log ((n:ℝ)/d)) := by
  induction n, hdn using Nat.le_induction generalizing V with
  | base =>
    have he : V = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hV p hp).2.1.not_ge (hV p hp).2.2
    simp [he,div_self (by positivity : (d:ℝ) ≠ 0)]
  | succ n hn ih =>
    have hn' := hd.trans_le hn
    have lo := ih (V := V.filter (· ≤ 2^n)) fun p h =>
      ⟨(hV p (mem_filter.mp h).1).1,(hV p (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩
    have hi := band_harmonic (V := V.filter (fun p => ¬ p ≤ 2^n)) n hn' fun p h =>
      ⟨(hV p (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2,(hV p (mem_filter.mp h).1).2.2⟩
    have hlog : 1 / ((n:ℝ)+1) ≤ log ((n:ℝ)+1) - log n := by
      rw [← log_div (by positivity) (by positivity)]
      apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]; field_simp; linarith
    rw [← sum_filter_add_sum_filter_not V (· ≤ 2^n),Nat.cast_succ,
      log_div (by positivity) (by positivity)]
    rw [log_div (by positivity) (by positivity)] at lo
    rw [show 8 / ((n:ℝ)+1) = 8*(1/((n:ℝ)+1)) by ring] at hi
    linarith only [lo,hi,hlog]

private lemma G_prod (U : Finset ℕ) : G U = ∏ p ∈ U, (1+1/((p:ℝ)-1)) :=
  (prod_one_add ..).symm

/-- Removing multiples of one more prime loses at most the fraction `1/p`
    of the remaining reciprocal weight, since division preserves roughness. -/
private lemma harmonic_rough (N : ℕ) (hu : ∀ p ∈ U, Nat.Prime p) :
    (_root_.harmonic N : ℝ) ≤ G U * harmonic ((Icc 1 N).filter (Rough U)) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [filter_true_of_mem (show ∀ n ∈ Icc 1 N, Rough ∅ n by simp [Rough])]
    simp [G_prod,harmonic_eq_sum_Icc,harmonic]
  | @insert p U hp ih =>
    have hU : ∀ q ∈ U, Nat.Prime q := fun q h => hu q (mem_insert_of_mem h)
    have pp := hu p (mem_insert_self ..)
    have hp' : (1:ℝ) < p := by exact_mod_cast pp.one_lt
    let S := (Icc 1 N).filter (Rough U)
    have sub : S.filter (fun n => p ∣ n) ⊆ S.image (p * ·) := by
      intro n hn
      obtain ⟨hs,t,rfl⟩ := mem_filter.mp hn
      obtain ⟨hr,h⟩ := mem_filter.mp hs
      obtain ⟨h1,h2⟩ := mem_Icc.mp hr
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
      · by_contra! ht; have : t = 0 := by omega
        simp [this] at h1
      · exact (Nat.le_of_dvd h1 (dvd_mul_left ..)).trans h2
      · exact fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
    have bad : harmonic (S.filter (fun n => p ∣ n)) ≤ (1/(p:ℝ))*harmonic S := by
      apply (sum_le_sum_of_subset_of_nonneg sub (f := fun n : ℕ => (1:ℝ)/n) (by intros; positivity)).trans
      rw [sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left pp.pos e),harmonic,mul_sum]
      apply sum_le_sum; intro t _; simp [mul_comm]
    have eq : (Icc 1 N).filter (Rough (insert p U)) = S.filter (fun n => ¬ p ∣ n) := by
      ext n; simp [Rough,S,and_assoc,and_left_comm,and_comm]
    apply (ih hU).trans
    rw [eq,G_prod,G_prod,prod_insert hp,mul_comm (1+_),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by rw [← G_prod]; exact zero_le_one.trans (G_ge hU))
    have split : harmonic (S.filter (fun n => p ∣ n)) + harmonic (S.filter (fun n => ¬ p ∣ n)) =
        harmonic S := sum_filter_add_sum_filter_not ..
    have pos : 0 < (p:ℝ)-1 := by linarith
    have pp' : 0 < (p:ℝ) := by linarith
    field_simp at bad ⊢
    nlinarith only [bad, congrArg (fun x : ℝ => (p:ℝ)*x) split]

private lemma G_lower (hd : 0 < d) : (d:ℝ)/4 ≤ G (primes d) := by
  have h := harmonic_rough (U := Nat.primesLE (2^d)) (2^d) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  have hs : (Icc 1 (2^d)).filter (Rough (Nat.primesLE (2^d))) = {1} := by
    ext n
    rw [mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨hn,hN⟩,hr⟩
      by_contra hne
      exact hr n.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hn).trans hN,
        Nat.minFac_prime hne⟩) (Nat.minFac_dvd n)
    · rintro rfl
      exact ⟨⟨le_rfl,Nat.one_le_iff_ne_zero.mpr (by positivity)⟩,
        fun p hp => (Nat.mem_primesLE.mp hp).2.not_dvd_one⟩
  have ht : 2 ∈ Nat.primesLE (2^d) := Nat.mem_primesLE.mpr
    ⟨by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d from hd), Nat.prime_two⟩
  have he : G (Nat.primesLE (2^d)) = 2 * G (primes d) := by
    rw [G_prod,G_prod,primes,← mul_prod_erase _ _ ht]; norm_num
  rw [hs,he,harmonic,sum_singleton,Nat.cast_one,div_one,mul_one] at h
  have hl := (log_le_log (by positivity : 0 < (↑(2^d:ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.le_succ _))).trans ((log_add_one_le_harmonic _).trans h)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith only [hl, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)]

/-- Shifting each Euler denominator by one costs a factor of at most two:
    the gaps between successive primes only improve the telescoping bound. -/
private lemma shift_product (hu : ∀ p ∈ U, Nat.Prime p) (hN : 0 < n) (hn : ∀ p ∈ U, p ≤ n) :
    G U * (1 + 1/(n:ℝ)) ≤ 2 * ∏ p ∈ U, (1 + 1/(p:ℝ)) := by
  induction U using Finset.induction_on_max generalizing n with
  | empty =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast hN
    simp only [G_prod,prod_empty,one_mul,mul_one]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h]
  | insert p U hlt ih =>
    have hp := hu p (mem_insert_self ..)
    have hU : ∀ q ∈ U, Nat.Prime q := fun q h => hu q (mem_insert_of_mem h)
    have he : p ∉ U := fun h => (hlt p h).false
    have h := ih hU (n := p-1) (by have := hp.two_le; omega) (fun q hq => Nat.le_sub_one_of_lt (hlt q hq))
    rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one,G_prod] at h
    rw [G_prod,prod_insert he,prod_insert he,mul_comm (1 + 1 / ((p:ℝ)-1)),
      mul_comm (1 + 1 / (p:ℝ)),← mul_assoc 2]
    exact mul_le_mul h (add_le_add_right (one_div_le_one_div_of_le
      (by exact_mod_cast hp.pos) (by exact_mod_cast hn p (mem_insert_self ..))) _) (by positivity) (by positivity)

private lemma G_upper_linear (hd : 0 < d) (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^d) :
    G U ≤ 68*d := by
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h => (hu p h).1
  let N := 2^(16*d)
  have low : (∑ a ∈ level U (16*d), (periodOf a:ℝ)⁻¹) ≤ 1 + 16*d*log 2 := by
    have hinj : Set.InjOn periodOf ↑(level U (16*d)) := by
      intro a ha b hb he
      have h (a) (ha : a ∈ level U (16*d)) : (periodOf a).primeFactors = a :=
        Nat.primeFactors_prod fun p h => hp p ((level_sub _ _ _ ha).1 h)
      exact (h a ha).symm.trans ((congrArg Nat.primeFactors he).trans (h b hb))
    have hs : (level U (16*d)).image periodOf ⊆ Icc 1 N := by
      rintro _ him
      obtain ⟨a,ha,rfl⟩ := mem_image.mp him
      obtain ⟨hs,hN⟩ := level_sub _ _ _ ha
      exact mem_Icc.mpr ⟨period_pos (fun p h => hp p (hs h)),hN⟩
    rw [← sum_image (g := periodOf) (f := fun n : ℕ => (n:ℝ)⁻¹) hinj]
    apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
    have h := harmonic_le_one_add_log N
    simp only [N,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at h
    exact h
  have high : (∑ a ∈ U.powerset.filter (fun a => ¬ periodOf a ≤ N), (periodOf a:ℝ)⁻¹) ≤ G U/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*d*log 2 by positivity)
    rw [mul_sum]
    apply le_trans (b := ∑ a ∈ U.powerset, log (periodOf a)*mass a)
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun a => ¬ periodOf a ≤ N) U.powerset)
        (fun a ha _ => mul_nonneg (log_natCast_nonneg _) (mass_pos hp (mem_powerset.mp ha))))
      apply sum_le_sum
      intro a ha
      obtain ⟨has,hN⟩ := mem_filter.mp ha
      have hl := log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr (lt_of_not_ge hN).le)
      simp only [N,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at hl
      apply mul_le_mul hl _ (by positivity) (log_natCast_nonneg _)
      rw [periodOf,Nat.cast_prod,← prod_inv_distrib]
      apply prod_le_prod₀ (by intros; positivity)
      intro p h
      have h1 : (1:ℝ) < p := by exact_mod_cast (hp p (mem_powerset.mp has h)).one_lt
      rw [← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · have h := mul_le_mul_of_nonneg_right (prime_sums d U hu).1 (zero_le_one.trans (G_ge hp))
      linarith only [mass_cost hp,h]
  have h := shift_product hp (by positivity : 0 < 2^d) (fun p h => (hu p h).2)
  have he : (∏ p ∈ U, (1 + 1/(p:ℝ))) = ∑ a ∈ U.powerset, (periodOf a:ℝ)⁻¹ := by
    rw [prod_one_add]; simp [periodOf,prod_inv_distrib]
  have hG : G U ≤ G U * (1+1/((2^d:ℕ):ℝ)) :=
    le_mul_of_one_le_right (zero_le_one.trans (G_ge hp)) (le_add_of_nonneg_right (by positivity))
  rw [he,← sum_filter_add_sum_filter_not U.powerset (fun a => periodOf a ≤ N)] at h
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α := ℝ) d)
  unfold level at low
  linarith only [hG.trans h,high,low,h1,h2]

theorem G_union {Q U : Finset ℕ} (hd : Disjoint Q U) : G (Q ∪ U) = G Q * G U := by
  rw [G_prod,G_prod,G_prod,prod_union hd]

theorem G_mono (hV : ∀ p ∈ V, Nat.Prime p) (hs : U ⊆ V) : G U ≤ G V :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs) (fun _ ha _ => mass_pos hV (mem_powerset.mp ha))

/-- Uniform normalizer bounds even after excluding any subset of the last band. -/
theorem G_bounds_explicit {Q : Finset ℕ} (hd : 2 ≤ d) (hQ : dyadic d Q) :
    (d:ℝ) ≤ 68*G (primes d \ Q) ∧ G (primes d \ Q) ≤ 68*d ∧
      LeastPrimeBitBounds.harmonic Q ≤ 68/d := by
  have hu := prime_set (sdiff_subset (s := primes d) (t := Q))
  have sub : primes (d-1) ⊆ primes d \ Q := by
    intro p h
    obtain ⟨hne,hp⟩ := mem_erase.mp h
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,Nat.mem_primesLE.mpr
      ⟨hle.trans (Nat.pow_le_pow_right (by decide) (by omega)),hpr⟩⟩,fun h => (hQ p h).2.1.not_ge hle⟩
  have hlo := G_mono (fun p h => (hu p h).1) sub
  refine ⟨?_,G_upper_linear (by omega) hu,?_⟩
  · have h := (G_lower (d := d-1) (by omega)).trans hlo
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h
    linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  · have h := band_harmonic (V := Q) (d-1) (by omega) fun p hp =>
      ⟨(hQ p hp).1,(hQ p hp).2.1,by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]; exact (hQ p hp).2.2.le⟩
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_add_cancel] at h
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem G_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ d : ℕ in atTop, ∀ Q, dyadic d Q →
    d ≤ K*G (primes d \ Q) ∧ G (primes d \ Q) ≤ K*d ∧ LeastPrimeBitBounds.harmonic Q ≤ K/d := by
  refine ⟨68,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 2] with d hd Q hQ
  exact G_bounds_explicit hd hQ

#print axioms G_union
#print axioms G_mono
#print axioms G_bounds_explicit
#print axioms high_harmonic
#print axioms G_bounds
end LeastPrimeBitBounds.Narrow
