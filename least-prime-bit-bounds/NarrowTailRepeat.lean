module
public import NarrowTailCount

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget SieveModel
open scoped Classical

/-- On the exact sieve event for p, no other prime at most 2^d divides the input. -/
def bad (m d b : ℕ) (Q : Finset ℕ) := univ.filter fun x : Input m =>
  (∀ p ∈ Q, p ∣ number x → Rough ((primes d).erase p) (number x)) ∧ x ∉ D m d b Q

private def multiples (m a : ℕ) := univ.filter fun x : Input m => a ∣ number x

private lemma multiples_le (m a : ℕ) (ha : 0 < a) :
    ((multiples m a).card:ℝ) ≤ 8*2^m / a := by
  have sub : (multiples m a).image number ⊆ (Icc 1 (8*2^m/a)).image (a * ·) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨t,ht⟩ := (mem_filter.mp hx).2
    obtain ⟨h1,h2⟩ := number_range x
    refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,ht.symm⟩
    · by_contra! h
      have : t = 0 := by omega
      simp [this] at ht; omega
    · rw [Nat.le_div_iff_mul_le ha,mul_comm,← ht]; exact h2.le
  have hc := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ number_inj] at hc
  have h : (multiples m a).card ≤ 8*2^m/a := by simpa using hc
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le ha).mp h

private def repeated (m d p : ℕ) := multiples m (p*p) ∪
  (Ioo (2^d) (8*2^m)).biUnion (fun q => multiples m (p*(q*q)))

private lemma repeated_bound (m d p : ℕ) (hp : 2^(d-1) < p) :
    ((repeated m d p).card:ℝ) ≤ 32 * 2^m / (p * (2:ℝ)^d) := by
  have pp : 0 < p := lt_of_le_of_lt (by positivity) hp
  have h2 : (2:ℝ)^d ≤ 2*p := by
    have h : (2:ℕ)^d ≤ 2^(d-1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h
    exact_mod_cast (show 2^d ≤ 2*p by omega)
  let I := Ioo (2^d) (8*2^m)
  have hc : ((repeated m d p).card:ℝ) ≤ ((multiples m (p*p)).card:ℝ) +
      ∑ q ∈ I, ((multiples m (p*(q*q))).card:ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  refine hc.trans ?_
  calc
    _ ≤ 8 * 2^m / ↑(p*p) + ∑ q ∈ I, (8 * 2^m / p : ℝ) * (q^2:ℝ)⁻¹ := by
      refine add_le_add (multiples_le _ _ (by positivity)) (sum_le_sum ?_)
      intro q hq
      have hq' : 0 < q := lt_of_le_of_lt (by positivity) (mem_Ioo.mp hq).1
      apply (multiples_le _ _ (by positivity)).trans
      push_cast
      rw [← div_eq_mul_inv,div_div, sq]
    _ ≤ 8 * 2^m / ↑(p*p) + (8 * 2^m / p : ℝ) * (2/(↑(2^d:ℕ)+1)) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (α:=ℝ) _ _) (by positivity))
    _ ≤ 8 * 2^m / ↑(p*p) + (8 * 2^m / p : ℝ) * (2/2^d) := by
      push_cast; gcongr; simp
    _ ≤ _ := by
      push_cast
      field_simp
      linarith only [h2]

private lemma bad_subset (m d b p : ℕ) (Q : Finset ℕ) (hp : p ∈ Q) :
    ((bad m d b Q).filter fun x => p ∣ number x) ⊆ repeated m d p ∪ many m d b p := by
  intro x hx
  obtain ⟨hx,hdv⟩ := mem_filter.mp hx
  obtain ⟨hr,hD⟩ := (mem_filter.mp hx).2
  obtain ⟨u,hu⟩ := hdv
  by_cases hpu : p ∣ u
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      hu.symm ▸ mul_dvd_mul_left p hpu⟩))
  have high (q : ℕ) (hq : Nat.Prime q) (hqu : q ∣ u) : 2^d < q := by
    have hqx : q ∣ number x := hu.symm ▸ dvd_mul_of_dvd_right hqu _
    have hne : q ≠ p := by rintro rfl; exact hpu hqu
    exact lt_of_not_ge fun h => hr p hp ⟨u,hu⟩ q (mem_erase.mpr ⟨hne,all_primes x hq hqx h⟩) hqx
  by_cases hs : Squarefree u
  · have hV (q) (hq : q ∈ u.primeFactors) : Nat.Prime q ∧ 2^d < q :=
      ⟨Nat.prime_of_mem_primeFactors hq,high q (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq)⟩
    have he : number x = p * periodOf u.primeFactors := by
      rw [hu,periodOf,Nat.prod_primeFactors_of_squarefree hs]
    have hb : b < u.primeFactors.card := lt_of_not_ge fun h =>
      hD (mem_filter.mpr ⟨mem_univ _,p,hp,u.primeFactors,h,hV,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,hb,hV,he⟩)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q,hq,hqq⟩ := hs
  have hqu := dvd_trans (dvd_mul_right q q) hqq
  have hqx : q ∣ number x := hu.symm ▸ dvd_mul_of_dvd_right hqu _
  obtain ⟨hl,hupp⟩ := number_range x
  have hlt := (Nat.le_of_dvd (by omega) hqx).trans_lt hupp
  exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨q,mem_Ioo.mpr ⟨high q hq hqu,hlt⟩,
    mem_filter.mpr ⟨mem_univ _,hu.symm ▸ mul_dvd_mul_left p hqq⟩⟩))

theorem bad_count (m d b p : ℕ) (Q : Finset ℕ) (hp : p ∈ Q) (hl : 2^(d-1) < p) :
    (∑ x ∈ bad m d b Q, hit p (number x)) ≤
      32 * 2^m / (p * (2:ℝ)^d) + ((many m d b p).card:ℝ) := by
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (add_le_add (repeated_bound m d p hl) le_rfl)
  exact_mod_cast (card_le_card (bad_subset m d b p Q hp)).trans (card_union_le ..)

#print axioms bad_count
end LeastPrimeBitBounds.Narrow
