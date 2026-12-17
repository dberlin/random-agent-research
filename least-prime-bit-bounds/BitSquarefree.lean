module
public import BitSieve
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget
open scoped Classical
variable {m d : ℕ} {U Q : Finset ℕ}

def repeats (m d : ℕ) := univ.filter fun x : Input m =>
  ∃ p : ℕ, 2^d < p ∧ p*p ∣ number x

lemma repeats_bound (m d : ℕ) : ((repeats m d).card:ℝ) ≤ 8*2^m * (2/(2^d+1)) := by
  let X := 8*2^m
  let S (p : ℕ) := (Icc 1 (X/(p*p))).image fun t => p*p*t
  have sub : (repeats m d).image number ⊆ (Ioo (2^d) X).biUnion S := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨p,hp,hd⟩ := (mem_filter.mp hx).2
    obtain ⟨h1,h2⟩ := number_range x
    have he : p ≤ number x := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_right p p) hd)
    refine mem_biUnion.mpr ⟨p,mem_Ioo.mpr ⟨hp,he.trans_lt h2⟩,?_⟩
    have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp
    obtain ⟨t,ht⟩ := hd
    refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,ht.symm⟩
    · by_contra! h; have : t = 0 := by omega
      simp [this] at ht;omega
    · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,← ht]; exact h2.le
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ number_inj] at h
  have hc : ((repeats m d).card:ℝ) ≤ ∑ p ∈ Ioo (2^d) X, ((S p).card:ℝ) := by exact_mod_cast h
  apply hc.trans
  apply le_trans (b:=∑ p ∈ Ioo (2^d) X, (X:ℝ)*(p^2:ℝ)⁻¹)
  · apply sum_le_sum; intro p hp
    have pp := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp hp).1
    have h1 : (S p).card ≤ X/(p*p) := by simpa using (card_image_le (s:=Icc 1 (X/(p*p))) (f:=fun t=>p*p*t))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),sq]
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp h1
  rw [← mul_sum]
  simpa [X] using mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (α:=ℝ) (2^d) X) (Nat.cast_nonneg (α:=ℝ) X)

lemma all_primes (x : Input m) {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ number x) (hl : p ≤ 2^d) :
    p ∈ primes d := by
  refine mem_erase.mpr ⟨?_,Nat.mem_primesLE.mpr ⟨hl,hp⟩⟩
  rintro rfl; unfold number at hd; omega

lemma least_in (x : Input m) (part : Q ∪ U = primes d) (hu : Rough U (number x))
    (hq : ¬ Rough Q (number x)) : (number x).minFac ∈ Q := by
  unfold Rough at hq; push Not at hq
  obtain ⟨p,hp,hd⟩ := hq
  have pp := prime_set (show Q ⊆ primes d by rw [← part]; exact subset_union_left) p hp
  have h1 := Nat.minFac_prime (number_range x).1.ne'
  have h2 := Nat.minFac_dvd (number x)
  have h3 := all_primes x h1 h2 ((Nat.minFac_le_of_dvd pp.1.one_lt hd).trans pp.2)
  rw [← part] at h3
  exact (mem_union.mp h3).resolve_right (fun h => hu _ h h2)

lemma squarefree_or_repeat (x : Input m) (part : Q ∪ U = primes (1024*d))
    (hq : ∀ p ∈ Q, 2^d < p) (hu : Rough U (number x)) :
    Squarefree (number x) ∨ x ∈ repeats m d := by
  rw [Nat.squarefree_iff_prime_squarefree]
  by_cases hr : x ∈ repeats m d
  · exact .inr hr
  left; intro p hp hd
  have hl : p ≤ 2^d := le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _,p,h,hd⟩)
  have hv := dvd_trans (dvd_mul_right p p) hd
  have h := all_primes x hp hv (hl.trans (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 1024*d)))
  rw [← part] at h
  exact hu p ((mem_union.mp h).resolve_left (fun h => hl.not_gt (hq _ h))) hv

lemma light_bound (x : Input m) (hq : ∀ p ∈ Q, Nat.Prime p) : light Q (number x) ≤ m+3 := by
  let S := Q.filter (· ∣ number x)
  have sub : S ⊆ (number x).primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hq p (mem_filter.mp h).1,(mem_filter.mp h).2,by have := (number_range x).1;omega⟩
  have h1 : 2^S.card ≤ number x := calc
    _ = ∏ _ ∈ S, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod fun p h => (hq p (mem_filter.mp h).1).two_le
    _ ≤ _ := Nat.le_of_dvd (by have := (number_range x).1;omega) ((prod_dvd_prod_of_subset S _ id sub).trans
      (Nat.prod_primeFactors_dvd _))
  have h2 : S.card ≤ m+3 := by
    have h3 : 2^S.card ≤ 2^(m+3) := h1.trans (by rw [pow_add,mul_comm]; exact (number_range x).2.le)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h3
  unfold light hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h2

#print axioms repeats_bound
#print axioms least_in
end LeastPrimeBitBounds.SieveModel
