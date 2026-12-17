module
public import SieveAverage
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open LeastPrimeBitBounds Finset Real

/-- All squarefree products up to the level, represented by their prime sets. -/
def support (R : ℕ) := (Icc 1 R).image Nat.primeFactors

def normFactor (R : ℕ) := ∑ a ∈ support R, mass a

variable {R : ℕ} {a : Finset ℕ}

theorem support_spec (ha : a ∈ support R) :
    (∀ p ∈ a, Nat.Prime p ∧ p ≤ R) ∧ (∏ p ∈ a, p) ≤ R := by
  obtain ⟨d,h,rfl⟩ := mem_image.mp ha
  obtain ⟨hd,hR⟩ := mem_Icc.mp h
  exact ⟨fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)).trans hR⟩,
    (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans hR⟩

theorem support_card (R : ℕ) : (support R).card ≤ R := by
  apply card_image_le.trans
  simp

theorem mass_nonneg (ha : a ∈ support R) : 0 ≤ mass a := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast ((support_spec ha).1 p hp).1.one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)

theorem norm_one (hR : 0 < R) : 1 ≤ normFactor R := by
  have h : ∅ ∈ support R := mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,hR⟩,by simp⟩
  simpa [mass,normFactor] using single_le_sum (f := mass) (fun _ ha => mass_nonneg ha) h

/-- Every integer is a square times a squarefree integer. Summing reciprocals
loses at most a factor two compared with the squarefree sieve normalizer. -/
theorem norm_lower (hR : 0 < R) : log R ≤ 2 * normFactor R := by
  let D := Icc 1 R
  let E := D ×ˢ support R
  let decode := fun z : ℕ × Finset ℕ => z.1 ^ 2 * ∏ p ∈ z.2, p
  have sub : D ⊆ E.image decode := by
    intro n hn
    obtain ⟨hn,hr⟩ := mem_Icc.mp hn
    obtain ⟨d,j,hd,hj,e,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
    have hd' : d ≤ R := (Nat.le_of_dvd hn ⟨j^2,by rw [mul_comm d,e]⟩).trans hr
    have hj' : j ≤ R := (Nat.le_of_dvd hn ⟨j*d, by rw [← mul_assoc,← sq,e]⟩).trans hr
    refine mem_image.mpr ⟨(j,d.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,
      mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,hd'⟩,rfl⟩⟩,?_⟩
    simpa [decode,Nat.prod_primeFactors_of_squarefree hs] using e
  have hh : log R ≤ ∑ n ∈ D, (n:ℝ)⁻¹ := by
    have h := log_le_harmonic_floor (R:ℝ) (by positivity)
    simpa [harmonic_eq_sum_Icc,D] using h
  have hu : (∑ j ∈ D, ((j:ℝ)^2)⁻¹) ≤ 2 := by
    have e : D = Ioo 0 (R+1) := by ext; simp [D]; omega
    rw [e]
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (R+1)
  refine hh.trans ?_
  calc
    _ ≤ ∑ n ∈ E.image decode, (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ z ∈ E, (decode z:ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ ≤ ∑ z ∈ E, ((z.1:ℝ)^2)⁻¹ * mass z.2 := by
      apply sum_le_sum
      intro z hz
      simp only [decode,Nat.cast_mul,Nat.cast_pow,mul_inv,Nat.cast_prod,← prod_inv_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold mass
      apply prod_le_prod₀ (by intros; positivity)
      intro p hp
      have h : (1:ℝ) < p := by exact_mod_cast ((support_spec (mem_product.mp hz).2).1 p hp).1.one_lt
      rw [← one_div]
      exact one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_self _ zero_le_one)
    _ = (∑ j ∈ D, ((j:ℝ)^2)⁻¹) * normFactor R := by
      rw [sum_product, normFactor, sum_mul]
      exact sum_congr rfl fun j _ => (mul_sum (support R) mass (((j:ℝ)^2)⁻¹)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (zero_le_one.trans (norm_one hR))

private theorem prime_band (j : ℕ) (U : Finset ℕ)
    (hU : ∀ p ∈ U, Nat.Prime p ∧ 2^j < p ∧ p ≤ 2^(j+1)) :
    (∑ p ∈ U, log p / p) ≤ 4*log 2 ∧
    (∑ p ∈ U, (1:ℝ)/p) ≤ 8 / (j+1:ℝ) := by
  have ht : (∑ p ∈ U, log p) ≤ 4 * log 2 * (2:ℝ)^j := by
    have h := Chebyshev.theta_le_log4_mul_x (x := (↑(2^(j+1):ℕ):ℝ)) (by positivity)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    have hm : U ⊆ Nat.primesLE (2^(j+1)) := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(hU p hp).2.2,(hU p hp).1⟩
    refine (sum_le_sum_of_subset_of_nonneg hm (fun p _ _ => log_natCast_nonneg p)).trans
      (h.trans ?_)
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) j]
    exact le_of_eq (by ring)
  have hl : (∑ p ∈ U, log p / p) ≤ 4 * log 2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j by positivity)
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) ht
    intro p hp
    have hp' : (0:ℝ) < p := by exact_mod_cast (hU p hp).1.pos
    rw [div_mul_eq_mul_div,div_le_iff₀ hp']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hU p hp).2.1.le) (log_natCast_nonneg _)
  refine ⟨hl,?_⟩
  have he : (∑ p ∈ U, (1:ℝ)/p) * ((j+1)*log 2) ≤ 2 * ∑ p ∈ U, log p / p := by
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro p hp
    have h₁ : log 2 ≤ log p := log_le_log (by positivity) (by exact_mod_cast (hU p hp).1.two_le)
    have h₂ : (j:ℝ) * log 2 ≤ log p := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast (hU p hp).2.1.le)
    rw [div_mul_eq_mul_div,one_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
  linarith

theorem prime_sums (m : ℕ) (U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^m) :
    (∑ p ∈ U, log p / p) ≤ 4 * (m:ℝ) * log 2 ∧
    (∑ p ∈ U, (1:ℝ)/p) ≤ 8 * harmonic m := by
  induction m generalizing U with
  | zero =>
    have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := (hU p hp).1.two_le
      have := (hU p hp).2
      omega
    simp [he]
  | succ m ih =>
    obtain ⟨hl,hr⟩ := ih (U.filter (· ≤ 2^m)) fun p hp =>
      ⟨(hU p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    obtain ⟨hl',hr'⟩ := prime_band m (U.filter (fun p => ¬ p ≤ 2^m)) fun p hp =>
      ⟨(hU p (mem_filter.mp hp).1).1,lt_of_not_ge (mem_filter.mp hp).2,(hU p (mem_filter.mp hp).1).2⟩
    rw [← sum_filter_add_sum_filter_not U (· ≤ 2^m) (fun p => log p / p),
      ← sum_filter_add_sum_filter_not U (· ≤ 2^m) (fun p => (1:ℝ)/p)]
    constructor
    · push_cast; linarith
    · rw [harmonic_succ]
      push_cast
      rw [div_eq_mul_inv] at hr'
      linarith

theorem reciprocal_primes (m : ℕ) (U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^m) :
    (∑ p ∈ U, (1:ℝ)/p) ≤ 8*(1 + log m) :=
  (prime_sums m U hU).2.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by norm_num))

#print axioms reciprocal_primes
#print axioms norm_lower
end RandomizedDivisorBounds
