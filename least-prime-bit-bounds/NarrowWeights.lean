module
public import NarrowBase

/-! Truncating the orthogonal expansion by the number of primes costs only a
geometric tail. On conditioning at a prime, only the last retained layer
can increase the squared difference of adjacent coefficients. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset SieveModel
open scoped Classical

variable {m r d M : ℕ} {U : Finset ℕ}

theorem wgt_support (m r : ℕ) (U : Finset ℕ) (a : Finset ℕ)
    (ha : a ∈ (level U r).filter fun S => S.card ≤ ⌈1000*log m⌉₊) :
    a ⊆ U ∧ periodOf a ≤ 2^r ∧ a.card ≤ ⌈1000*log m⌉₊ := by
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  exact ⟨(level_sub U r a hs).1,(level_sub U r a hs).2,hc⟩

theorem wgt_pos (m r : ℕ) (U : Finset ℕ) (n : ℕ) : 0 ≤ wgt m r U n := sq_nonneg _

theorem wgt_period (m r : ℕ) (U : Finset ℕ) : Period (periodOf U) (wgt m r U) :=
  period_weight U (fun a ha => (wgt_support m r U a ha).1) _

theorem wgt_short (hp : ∀ p ∈ U, Nat.Prime p) (hd : periodOf U ∣ M) (s : ℕ) :
    Short M (((2:ℝ)^r)^4) (fun x => wgt m r U (x+s)) := by
  have h := short_weight hp (fun a ha => level_sub U r a (mem_filter.mp ha).1)
    ((card_filter_le (level U r) (fun S => S.card ≤ ⌈1000*log m⌉₊)).trans (level_card hp r))
    (fun a _ => taper_abs r a) hd s
  simpa [wgt,← pow_mul,mul_assoc] using h

private def cut (m : ℕ) := ⌈1000*log m⌉₊
private def coeff (m r : ℕ) (a : Finset ℕ) := if a.card ≤ cut m then taper r a else 0
private def loss (m : ℕ) (a : Finset ℕ) := (2:ℝ)^a.card / 2^cut m

private theorem wgt_eq (m : ℕ) (U : Finset ℕ) (hr : 0 < r) :
    wgt m r U = weight U.powerset (coeff m r) := by
  funext x
  unfold wgt weight
  congr 1
  rw [sum_filter]
  refine Eq.trans (b := ∑ a ∈ level U r, coeff m r a * ∏ p ∈ a, basis p x) ?_ ?_
  · apply sum_congr rfl
    intro a _
    unfold coeff cut
    split <;> simp
  apply sum_subset (filter_subset ..)
  intro a ha hh
  have h : (2:ℝ)^r < periodOf a := by
    exact_mod_cast (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨ha,h⟩)) : 2^r < periodOf a)
  have hl := log_le_log (by positivity) h.le
  rw [log_pow] at hl
  have he : taper r a = 0 := max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hl))
  simp [coeff,he]

private theorem large_m (hl : 10^20 ≤ log m) : (8:ℝ) ≤ m := by
  have hp : (0:ℝ) < m := by
    by_cases h : m = 0
    · norm_num [h] at hl
    · positivity
  linarith [log_le_sub_one_of_pos hp]

private theorem loss_sum (hl : 10^20 ≤ log m) (hu : U ⊆ primes d) (hd : d ≤ m) :
    (∑ a ∈ U.powerset, loss m a * mass a) ≤ G U / (m:ℝ)^12 := by
  have mp : (0:ℝ) < m := by linarith [large_m hl]
  have hp (p) (h : p ∈ U) := (prime_set hu p h).1
  have hg := G_upper (U:=U) (m:=m) (fun p h =>
    ⟨hp p h,(prime_set hu p h).2.trans (Nat.pow_le_pow_right (by decide) hd)⟩) (by linarith)
  have he : (∑ a ∈ U.powerset, (2:ℝ)^a.card * mass a) ≤ G U ^ 2 := by
    have eq (a : Finset ℕ) : (2:ℝ)^a.card * mass a = ∏ p ∈ a, 2*(1/((p:ℝ)-1)) := by
      rw [prod_mul_distrib,prod_const,mass]
    simp_rw [eq]
    have eg : G U = ∏ p ∈ U, (1 + 1/((p:ℝ)-1)) := (prod_one_add ..).symm
    rw [← prod_one_add,eg,← prod_pow]
    apply prod_le_prod₀
    · intro p h
      have hp' : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
      exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith)))
    intro p _
    nlinarith only [sq_nonneg (1/((p:ℝ)-1))]
  have hc : (m:ℝ)^44 ≤ 2^cut m := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    have h1 : 1000*log m ≤ cut m := Nat.le_ceil _
    have h2 : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    linarith only [hl,mul_le_mul h1 h2 (by norm_num) (by positivity)]
  simp only [loss,div_mul_eq_mul_div,← sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : 0 ≤ G U := zero_le_one.trans (G_ge hp)
  calc
    _ ≤ G U ^ 2 * (m:ℝ)^12 := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ G U * m^32 * (m:ℝ)^12 := by rw [sq]; gcongr
    _ = G U * (m:ℝ)^44 := by rw [mul_assoc,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hn

private theorem coeff_bounds (m r : ℕ) (a : Finset ℕ) :
    0 ≤ coeff m r a ∧ coeff m r a ≤ 1 := by
  unfold coeff
  split
  · exact taper_bounds ..
  · exact ⟨le_rfl,zero_le_one⟩

private theorem mean_loss (m r : ℕ) (a : Finset ℕ) :
    taper r a ^ 2 ≤ coeff m r a ^ 2 + loss m a := by
  unfold coeff loss
  split
  · exact le_add_of_nonneg_right (by positivity)
  next h =>
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
    apply le_trans _ ((one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge h)))
    simpa using pow_le_pow_left₀ (taper_bounds r a).1 (taper_bounds r a).2 2

private theorem hit_loss (m r p : ℕ) (a : Finset ℕ) :
    (coeff m r a - coeff m r (insert p a))^2 ≤
      (taper r a - taper r (insert p a))^2 + loss m a := by
  by_cases h : (insert p a).card ≤ cut m
  · have ha := (card_le_card (subset_insert p a)).trans h
    simp only [coeff,ite_eq_left h,ite_eq_left ha]
    exact le_add_of_nonneg_right (by unfold loss; positivity)
  have ha : cut m ≤ a.card := by have := card_insert_le p a; omega
  have hl : 1 ≤ loss m a := (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) ha)
  obtain ⟨hn,hb⟩ := coeff_bounds m r a
  have he : coeff m r (insert p a) = 0 := ite_eq_right h
  rw [he,sub_zero]
  nlinarith only [hn,hb,hl,sq_nonneg (taper r a - taper r (insert p a))]

private theorem wgt_mean (hl : 10^20 ≤ log m) (hu : U ⊆ primes d) (hr : 0 < r)
    (hdr : 32*d ≤ r) (hd : d ≤ m) :
    G U / 2 ≤ avg (periodOf U) (wgt m r U) ∧ avg (periodOf U) (wgt m r U) ≤ G U := by
  have hp (p) (h : p ∈ U) := (prime_set hu p h).1
  have hn := zero_le_one.trans (G_ge hp)
  have hm := (W_mean (prime_set hu) hr hdr).1
  rw [W_eq U hr,avg_weight U hp _ (fun _ h => mem_powerset.mp h)] at hm
  rw [wgt_eq m U hr,avg_weight U hp _ (fun _ h => mem_powerset.mp h)]
  constructor
  · have h := hm.trans (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (mean_loss m r a) (mass_pos hp (mem_powerset.mp ha)))
    simp only [add_mul,sum_add_distrib] at h
    have h4 : (4:ℝ) ≤ (m:ℝ)^12 := (by norm_num : (4:ℝ) ≤ 8^12).trans
      (pow_le_pow_left₀ (by norm_num) (large_m hl) _)
    have h' := (loss_sum hl hu hd).trans (div_le_div_of_nonneg_left hn (by norm_num) h4)
    linarith only [h,h']
  apply sum_le_sum
  intro a ha
  obtain ⟨h1,h2⟩ := coeff_bounds m r a
  exact mul_le_of_le_one_left (mass_pos hp (mem_powerset.mp ha)) (by nlinarith)

private theorem wgt_light (hl : 10^20 ≤ log m) (hu : U ⊆ primes d) (hr : 0 < r) (hd : d ≤ m) :
    avg (periodOf U) (fun n => light U n * wgt m r U n) ≤
      (4*((d:ℝ)/r)^2 + 1/(m:ℝ)^10) * G U := by
  have hp (p) (h : p ∈ U) := (prime_set hu p h).1
  have hn := zero_le_one.trans (G_ge hp)
  have mp : (0:ℝ) < m := by linarith [large_m hl]
  have step (p) (h : p ∈ U) : avg (periodOf U) (fun n => hit p n * wgt m r U n) ≤
      avg (periodOf U) (fun n => hit p n * W U r n) + 1/(p:ℝ) * (G U / (m:ℝ)^12) := by
    rw [wgt_eq m U hr,W_eq U hr,avg_weight_hit U hp _ h,avg_weight_hit U hp _ h,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := sum_le_sum (s := (U.erase p).powerset) fun a ha => mul_le_mul_of_nonneg_right
      (hit_loss m r p a) (mass_pos hp ((mem_powerset.mp ha).trans (erase_subset ..)))
    simp only [add_mul,sum_add_distrib] at h'
    apply h'.trans
    apply add_le_add_right
    apply le_trans _ (loss_sum hl hu hd)
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..)) fun a ha _ =>
      mul_nonneg (by unfold loss; positivity) (mass_pos hp (mem_powerset.mp ha))
  have e := sum_le_sum step
  rw [sum_add_distrib,← sum_mul] at e
  have ht : (∑ p ∈ U, 1/(p:ℝ)) ≤ (m:ℝ)^2 := by
    apply (reciprocal_primes m U (fun p h =>
      ⟨hp p h,(prime_set hu p h).2.trans (Nat.pow_le_pow_right (by decide) hd)⟩)).trans
    nlinarith only [log_le_sub_one_of_pos mp,mul_le_mul_of_nonneg_right (large_m hl) mp.le]
  have err := mul_le_mul_of_nonneg_right ht (show 0 ≤ G U / (m:ℝ)^12 by positivity)
  have h := W_light (prime_set hu) hr
  unfold light at h ⊢
  simp only [sum_mul] at h ⊢
  rw [avg_sum _ _ (fun p n => hit p n * W U r n)] at h
  rw [avg_sum _ _ (fun p n => hit p n * wgt m r U n),add_mul]
  apply e.trans (add_le_add h (err.trans_eq ?_))
  field_simp

private theorem wgt_rough (m : ℕ) (hp : ∀ p ∈ U, Nat.Prime p) (hr : 0 < r)
    (hm : G U / 2 ≤ avg (periodOf U) (wgt m r U)) (n : ℕ) (h : Rough U n) :
    G U ^ 2/4 ≤ wgt m r U n ∧ wgt m r U n ≤ G U ^ 2 := by
  rw [wgt_eq m U hr,avg_weight U hp _ (fun _ h => mem_powerset.mp h)] at hm
  rw [wgt_eq m U hr,weight]
  have eq (a) (ha : a ∈ U.powerset) : coeff m r a * ∏ p ∈ a, basis p n = coeff m r a * mass a := by
    congr 1; exact prod_congr rfl fun p hp => by simp [basis,hit,h p (mem_powerset.mp ha hp)]
  rw [sum_congr rfl eq]
  have lo : G U / 2 ≤ ∑ a ∈ U.powerset, coeff m r a * mass a := by
    apply hm.trans; apply sum_le_sum; intro a ha
    obtain ⟨h2,h3⟩ := coeff_bounds m r a
    exact mul_le_mul_of_nonneg_right (by nlinarith) (mass_pos hp (mem_powerset.mp ha))
  have hi : (∑ a ∈ U.powerset, coeff m r a * mass a) ≤ G U := sum_le_sum fun a ha =>
    mul_le_of_le_one_left (mass_pos hp (mem_powerset.mp ha)) (coeff_bounds m r a).2
  have hg := G_ge hp
  constructor
  · linarith only [pow_le_pow_left₀ (by linarith) lo 2]
  · exact pow_le_pow_left₀ (by linarith) hi _

theorem wgt_bounds (hl : 10^20 ≤ log m) (hu : U ⊆ primes d) (hr : 0 < r)
    (hdr : 32*d ≤ r) (hd : d ≤ m) :
    G U / 2 ≤ avg (periodOf U) (wgt m r U) ∧ avg (periodOf U) (wgt m r U) ≤ G U ∧
    avg (periodOf U) (fun n => light U n * wgt m r U n) ≤ (4*((d:ℝ)/r)^2 + 1/(m:ℝ)^10) * G U ∧
    (∀ n, Rough U n → G U ^ 2/4 ≤ wgt m r U n ∧ wgt m r U n ≤ G U ^ 2) := by
  obtain ⟨h1,h2⟩ := wgt_mean hl hu hr hdr hd
  exact ⟨h1,h2,wgt_light hl hu hr hd,wgt_rough m (fun p h => (prime_set hu p h).1) hr h1⟩

private theorem damped (m : ℕ) (U : Finset ℕ) (hr : 0 < r) (n : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    wgt m r U n ≤ (D^cut m * exp ((∑ p ∈ U, |basis p n|)/D))^2 := by
  have dp : 0 < D := zero_lt_one.trans_le hD
  have h (a : Finset ℕ) (_ : a ∈ U.powerset) :
      |coeff m r a * ∏ p ∈ a, basis p n| ≤ D^cut m * ∏ p ∈ a, |basis p n|/D := by
    rw [abs_mul,abs_prod]
    by_cases ha : a.card ≤ cut m
    · rw [coeff,ite_eq_left ha,prod_div_distrib,prod_const]
      apply (mul_le_of_le_one_left (by positivity) (taper_abs r a)).trans
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD ha) (by positivity)
    · rw [coeff,ite_eq_right ha,abs_zero,zero_mul]
      positivity
  rw [wgt_eq m U hr,weight,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,← prod_one_add,sum_div,exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod₀ (fun p _ => by positivity) fun p _ => by rw [add_comm]; exact add_one_le_exp _

private theorem basis_sum (hu : U ⊆ primes d) (hd : d ≤ m) (n : ℕ) :
    ∑ p ∈ U, |basis p n| ≤ (active U n).card + 16*(1 + log m) := by
  have e (p) (h : p ∈ U) : |basis p n| ≤ (if p ∣ n then (1:ℝ) else 0) + 2*(1/(p:ℝ)) := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast (prime_set hu p h).1.two_le
    have ht : (0:ℝ) < p-1 := by linarith
    have hp' : (0:ℝ) < p := by linarith
    split
    · exact (basis_bound (prime_set hu p h).1 n).trans (le_add_of_nonneg_right (by positivity))
    next hn =>
      simp only [basis,hit,ite_eq_right hn,mul_zero,sub_zero,zero_add,abs_of_pos (by positivity : 0 < 1/((p:ℝ)-1))]
      field_simp
      linarith
  apply (sum_le_sum e).trans
  rw [sum_add_distrib,sum_boole,← mul_sum,active]
  have h := reciprocal_primes m U (fun p hp =>
    ⟨(prime_set hu p hp).1,(prime_set hu p hp).2.trans (Nat.pow_le_pow_right (by decide) hd)⟩)
  linarith only [h]

theorem wgt_growth (hl : 10^20 ≤ log m) (hu : U ⊆ primes d) (hr : 0 < r)
    (_hdr : 32*d ≤ r) (hd : d ≤ m) (h : ℕ) (hh : 1 ≤ h) (h' : h ≤ m) (n : ℕ) :
    wgt m r U n ≤ exp ((log m)^3) * exp ((active U n).card/(100*(h:ℝ))) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hm : (h:ℝ) ≤ m := by exact_mod_cast h'
  have hp : (0:ℝ) < h := by linarith
  have hl' : 0 ≤ log m := by linarith
  have hd' : 1 ≤ 1000*(h:ℝ) := by linarith
  apply (damped m U hr n hd').trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp,log_exp,log_pow]
  push_cast
  have hc : (cut m:ℝ) ≤ 1001*log m := by
    have e : (cut m:ℝ) < 1000*log m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ht : log (1000*(h:ℝ)) ≤ 2*log m := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [hl,log_le_sub_one_of_pos (show (0:ℝ)<1000 by norm_num),log_le_log hp hm]
  have h1 := mul_le_mul hc ht (log_nonneg hd') (by positivity)
  have h2 : (∑ p ∈ U, |basis p n|)/(1000*(h:ℝ)) ≤
      (active U n).card/(1000*(h:ℝ)) + 16*(1 + log m) := by
    apply (div_le_div_of_nonneg_right (basis_sum hu hd n) (by positivity)).trans
    rw [add_div]
    exact add_le_add le_rfl (div_le_self (by positivity) hd')
  have h3 : 2*((active U n).card/(1000*(h:ℝ))) ≤ (active U n).card/(100*(h:ℝ)) := by
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) (active U n).card]
  have h4 := mul_le_mul_of_nonneg_right hl (sq_nonneg (log m))
  have h5 := mul_le_mul_of_nonneg_right hl hl'
  linarith only [hl,h1,h2,h3,h4,h5]

#print axioms wgt_growth
#print axioms wgt_support
#print axioms wgt_pos
#print axioms wgt_bounds
#print axioms wgt_short
#print axioms wgt_period
end LeastPrimeBitBounds.Narrow
