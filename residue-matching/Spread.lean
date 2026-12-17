import Prescribed

/-! The spread variant in the abstract. The same dyadic prime-product
estimate used for the small reserve supplies a large band of nodes. -/
noncomputable section
namespace ResidueMatching
open Finset Filter Real
variable {n X Q m x : ℕ}

private lemma dyadic (s : Scale n X Q) (hm : m = 2^(n/2)) :
    m^2 ≤ X ∧ X ≤ 2*m^2 ∧ n ≤ m := by
  have h1 : m^2 ≤ X := by
    rw [hm,s.Xeq,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : X ≤ 2*m^2 := by
    rw [hm,s.Xeq,← pow_mul,← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : n^3 ≤ X := (Nat.pow_le_pow_right s.np (by decide : 3 ≤ 16)).trans s.huge
  refine ⟨h1,h2,?_⟩
  by_contra! h
  have h4 : 2*n^2 ≤ n^3 := by
    rw [pow_succ n 2,mul_comm]; exact Nat.mul_le_mul_left _ (by have := s.n16; omega)
  nlinarith

private lemma many (s : Scale n X Q) (hm : m = 2^(n/2))
    (hprod : 2^m < (∏ r ∈ band m, r)^2) : m < n * (band m).card * 2 := by
  have h2 : 2*m ≤ 2^n := by
    rw [hm,← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by have := s.n16; omega)
  have h3 : ∏ r ∈ band m, r ≤ (2^n)^(band m).card := by
    rw [← prod_const]
    exact prod_le_prod fun _ hr => (mem_band.mp hr).2.1.trans h2
  have h4 := hprod.trans_le (Nat.pow_le_pow_left h3 2)
  rw [← pow_mul, ← pow_mul, ← mul_assoc n] at h4
  exact (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp h4

private lemma at_most_two (hm : 16 ≤ m) (hX : X ≤ 2*m^2) (hx : 0 < x) (hlt : x < X) :
    ((band m).filter (fun r => r ∣ x)).card ≤ 2 := by
  let t := (band m).filter fun r => r ∣ x
  have sub : t ⊆ x.primeFactors := by
    intro r hr
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(mem_band.mp h1).2.2,h2,hx.ne'⟩
  have hle := (prod_le_prod_of_subset_of_one_le sub fun r hr _ =>
    (Nat.mem_primeFactors.mp hr).1.one_lt.le).trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  have h : m^t.card ≤ x := by
    rw [← prod_const]
    exact (prod_le_prod fun r hr => (mem_band.mp (mem_filter.mp hr).1).1.le).trans hle
  by_contra! h3
  have h4 := (Nat.pow_le_pow_right (by omega : 0 < m) (show 3 ≤ t.card from h3)).trans h
  have h5 := Nat.mul_le_mul_right (m^2) (show 2 ≤ m by omega)
  nlinarith

private lemma band_weights (s : Scale n X Q) (hm : m = 2^(n/2))
    (hc : m < n * (band m).card * 2) :
    Mixture X (band m) (fun _ => 1/(band m).card) ∧
    ∀ x ∈ segment X, H (band m) (fun _ => 1/(band m).card) x ≤ 8*n := by
  obtain ⟨h1,h2,h3⟩ := dyadic s hm
  have hk : 0 < (band m).card := by
    by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hc; omega
  have hk' : (0:ℝ) < (band m).card := by exact_mod_cast hk
  constructor
  · refine ⟨?_, fun _ _ => by positivity, ?_⟩
    · intro r hr
      obtain ⟨hl,hu,pr⟩ := mem_band.mp hr
      have hlow : √(X:ℝ) ≤ 2*m := Real.sqrt_le_iff.mpr ⟨by positivity, by
        exact_mod_cast (show X ≤ (2*m)^2 by nlinarith)⟩
      have hupp : (m:ℝ) ≤ √(X:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
        (by exact_mod_cast h1)
      refine ⟨pr,?_,?_⟩
      · linarith [show (m:ℝ) < r by exact_mod_cast hl]
      · linarith [show (r:ℝ) ≤ 2*m by exact_mod_cast hu]
    · rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hk'.ne']
  intro x hx
  rw [segment,mem_Ico] at hx
  have hp : 0 < x := by have := s.enough; have := s.np; omega
  have hcard := at_most_two (s.n16.trans h3) h2 hp hx.2
  calc
    _ = ∑ r ∈ (band m).filter (fun r => r ∣ x), (r:ℝ)/(band m).card := by
      rw [H,sum_filter]; exact sum_congr rfl fun r _ => by
        by_cases h : r ∣ x <;> simp [hit,h,div_eq_mul_inv,mul_comm]
    _ ≤ ∑ _r ∈ (band m).filter (fun r => r ∣ x), 2*(m:ℝ)/(band m).card := by
      apply sum_le_sum; intro r hr
      exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_band.mp (mem_filter.mp hr).1).2.1) hk'.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
        (((band m).filter fun r => r ∣ x).card:ℝ) ≤ 2) (by positivity :
          0 ≤ 2*(m:ℝ)/(band m).card)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hk']
      linarith [show (m:ℝ) < n*(band m).card*2 by exact_mod_cast hc]

private lemma no_reserve (s : Scale n X Q) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : p*q ∈ segment X) : ¬ A n (p*q) := by
  rintro ⟨r,hr,hd⟩
  obtain ⟨_,hu,pr⟩ := mem_band.mp hr
  have hrp := pr.dvd_or_dvd (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd)
  have he : p*q = r^2 := by
    rw [sq] at hd ⊢
    rcases hrp with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq pr hp).mp h
      subst p
      rw [Nat.mul_dvd_mul_iff_left pr.pos] at hd
      rw [← (Nat.prime_dvd_prime_iff_eq pr hq).mp hd]
    · have e := (Nat.prime_dvd_prime_iff_eq pr hq).mp h
      subst q
      rw [mul_comm p, Nat.mul_dvd_mul_iff_left pr.pos] at hd
      rw [← (Nat.prime_dvd_prime_iff_eq pr hp).mp hd]
  rw [he,segment,mem_Ico] at hx
  have h3 : n^3 ≤ X := (Nat.pow_le_pow_right s.np (by decide : 3 ≤ 16)).trans s.huge
  have h4 := Nat.mul_le_mul_right (n^2) s.n16
  have h5 : X ≤ 2*r^2 := by have := s.blocks; omega
  nlinarith [s.n16]

private lemma no_large (s : Scale n X Q) (hm : m = 2^(n/2)) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hsmall : p^6 ≤ X) (hx : p*q ∈ segment X) :
    H (band m) (fun _ => 1/(band m).card) (p*q) = 0 := by
  obtain ⟨hl,hu,hn⟩ := dyadic s hm
  have h16 := s.n16.trans hn
  have h4 : 4*p < m := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 6
    have h2 := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left h16 4)
    nlinarith
  rw [segment,mem_Ico] at hx
  have hx' : m^2 ≤ 2*(p*q) := by have := s.blocks; omega
  apply sum_eq_zero; intro r hr
  obtain ⟨hlo,hhi,pr⟩ := mem_band.mp hr
  have hne : ¬ r ∣ p*q := by
    intro hd
    rcases pr.dvd_or_dvd hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pr hq).mp h; subst q
      nlinarith
  simp [hit,hne]

/-- Equal weights on a dyadic band near the square root give a uniformly
linear density bound and zero mass on all the indicated semiprimes.
`p^6 ≤ X` is the integer form of the sixth-root cutoff. -/
theorem spread_density : ∀ᶠ n : ℕ in atTop, ∃ ν w : ℕ → ℝ,
    Prescribed n (2^n) (cutoff n) (band (2^(n/2))) (fun _ => 1/(band (2^(n/2))).card) ν w ∧
    Probability (2^n) (cutoff n) (law (2^n) ν) ∧
    (∀ x ∈ segment (2^n), ν x ≤ 36*n) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p^6 ≤ 2^n → law (2^n) ν (p*q) = 0 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 band_large
  filter_upwards [scales,eventually_ge_atTop K] with n s hn
  let m := 2^(n/2)
  have hprod := hK m (hn.trans (dyadic s rfl).2.2)
  obtain ⟨mix,hH⟩ := band_weights s rfl (many s rfl hprod)
  obtain ⟨w,hw⟩ := smooth s
  obtain ⟨ν,hν⟩ := construct s hw mix
  refine ⟨ν,w,hν,hν.toMatches.probability,?_,?_⟩
  · intro x hx
    have hn' := s.nr
    have h4 : (4:ℝ)/n ≤ 4 := (div_le_iff₀ (by linarith : (0:ℝ)<n)).mpr (by linarith)
    linarith [hν.upper x,hH x hx]
  intro p q hp hq hsmall
  unfold law; split
  · rename_i hx
    rw [hν.outside _ (no_reserve s hp hq hx),no_large s rfl hp hq hsmall hx,mul_zero,zero_div]
  · rfl

/-- In particular the prescription is nonvacuous, and the distinguished
progression has at most `2√X` nodes in the sample interval. -/
theorem concentrated_law : ∀ᶠ n : ℕ in atTop,
    ∃ r : ℕ, largePrime (2^n) r ∧ ∃ μ : ℕ → ℝ, Probability (2^n) (cutoff n) μ ∧
      (∀ x, 0 < μ x → r ∣ x ∨ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧ p^2 ∣ x) ∧
      1 - 8/(n:ℝ)^3 ≤ (∑ x ∈ (segment (2^n)).filter (fun x => r ∣ x), μ x) ∧
      (((segment (2^n)).filter (fun x => r ∣ x)).card:ℝ) ≤ 2*√((2:ℝ)^n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 band_large
  filter_upwards [scales,prescribed_prime,eventually_ge_atTop K] with n s single hn
  let m := 2^(n/2)
  obtain ⟨h1,h2,h3⟩ := dyadic (m:=m) s rfl
  have hc := many s rfl (hK m (hn.trans h3))
  have hpos : 0 < (band m).card := by
    by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hc; omega
  obtain ⟨r,hr⟩ := card_pos.mp hpos
  have hr' := (band_weights s rfl hc).1.primes r hr
  obtain ⟨μ,prob,supp,conc⟩ := single r hr'
  refine ⟨r,hr',μ,prob,supp,conc,?_⟩
  have hcard : ((segment (2^n)).filter (fun x => r ∣ x)).card ≤ (range (2*m)).card := by
    apply card_le_card_of_injOn (fun x => x/r)
    · intro x hx
      have hlt := (mem_Ico.mp (mem_filter.mp hx).1).2
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hr'.1.pos]
      exact hlt.trans_le (h2.trans (by nlinarith [(mem_band.mp hr).1]))
    intro x hx y hy he
    have hx' : r ∣ x := (mem_filter.mp hx).2
    have hy' : r ∣ y := (mem_filter.mp hy).2
    exact (Nat.div_mul_cancel hx').symm.trans
      ((congrArg (fun j => j*r) he).trans (Nat.div_mul_cancel hy'))
  rw [card_range] at hcard
  refine le_trans (by exact_mod_cast hcard : _ ≤ 2*(m:ℝ)) ?_
  exact mul_le_mul_of_nonneg_left
    ((Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h1)) (by norm_num)

#print axioms concentrated_law
#print axioms spread_density
end ResidueMatching
