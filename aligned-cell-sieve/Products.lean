import Reduction
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b : ℕ}

def winning (D : Input b → Word b → Prop) := (primes b ×ˢ primes b).filter fun pq =>
  D (bits (2*b) (pq.1*pq.2)) (bits b pq.1) ∨ D (bits (2*b) (pq.1*pq.2)) (bits b pq.2)

def productBits (b : ℕ) (pq : ℕ × ℕ) := bits (2*b) (pq.1*pq.2)

def event (D : Input b → Word b → Prop) (x : Input b) := x ∈ (winning D).image (productBits b)

theorem event_mono {D E : Input b → Word b → Prop} {x : Input b} (h : event D x)
    (he : ∀ p, D x p → E x p) : event E x := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hq'⟩ := mem_filter.mp hu
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hq,Or.imp (he _) (he _) hq'⟩,rfl⟩

theorem event_density (D : Input b → Word b → Prop) : density (event D) =
    (((winning D).image (productBits b)).card:ℝ) / (2:ℝ)^(2*b) := by
  unfold density av event flag
  simp [sum_boole,Input]
  apply congrArg Finset.card
  ext; simp

theorem event_le (D : Input b → Word b → Prop) (hb : 21 ≤ b) :
    density (event D) ≤ success b D := by
  have h : (primes b).card ≤ 2^b := by
    unfold primes
    exact (card_le_card (filter_subset ..)).trans (by simp)
  have hc : (0:ℝ) < (primes b).card := Nat.cast_pos.mpr (prime_count_pos hb)
  rw [event_density]
  change _ ≤ ((winning D).card:ℝ) / ((primes b).card:ℝ)^2
  apply div_le_div₀ (by positivity) (Nat.cast_le.mpr card_image_le) (by positivity)
  rw [mul_comm 2 b,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2

theorem product_mult (D : Input b → Word b → Prop) :
    (winning D).card ≤ 2 * ((winning D).image (productBits b)).card := by
  let S := (winning D).image (productBits b)
  let enc := fun u : ℕ × ℕ => (productBits b u,decide (u.1 ≤ u.2))
  have info (p q) (h : (p,q) ∈ winning D) : Nat.Prime p ∧ Nat.Prime q ∧ p*q < 2^(2*b) := by
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    refine ⟨hp',hq',?_⟩
    rw [two_mul,pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hp).2 hq'.pos).trans_le
      (Nat.mul_le_mul_left _ (mem_Ico.mp hq).2.le)
  have inj : Set.InjOn enc ↑(winning D) := by
    rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
    obtain ⟨h1,h2,h3⟩ := info p q hp
    obtain ⟨h4,h5,h6⟩ := info r s hr
    have h := congrArg (fun a => value a.1) he
    simp only [enc,productBits,value_bits h3,value_bits h6] at h
    have e := congrArg Prod.snd he
    simp [enc] at e
    rcases h1.dvd_mul.mp (show p ∣ r*s by rw [← h]; exact dvd_mul_right ..) with hm|hm
    · have eq := (h4.eq_one_or_self_of_dvd p hm).resolve_left h1.ne_one
      subst r; rw [Nat.eq_of_mul_eq_mul_left h1.pos h]
    have eq := (h5.eq_one_or_self_of_dvd p hm).resolve_left h1.ne_one
    subst s; rw [mul_comm r p] at h
    have := Nat.eq_of_mul_eq_mul_left h1.pos h
    have : p = q := by omega
    grind
  have sub : (winning D).image enc ⊆ S ×ˢ (univ : Finset Bool) := by
    intro a ha; obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_univ _⟩
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_bool,mul_comm] at h
  exact h

theorem promise_cost (D : Input b → Word b → Prop) (hb : 21 ≤ b) :
    success b D ≤ 72 * (b:ℝ)^2 * density (event D) := by
  have hp := prime_count_pos hb
  have hv : (2:ℝ)^(2*b) ≤ (6*b*(primes b).card:ℝ)^2 := by
    rw [mul_comm 2 b,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast prime_density hb) 2
  rw [event_density,← mul_div_assoc]
  change ((winning D).card:ℝ) / ((primes b).card:ℝ)^2 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((winning D).card:ℝ) ≤ 2 * (((winning D).image (productBits b)).card:ℝ) := by exact_mod_cast product_mult D
  exact (mul_le_mul h hv (by positivity) (by positivity)).trans_eq (by ring)

#print axioms promise_cost
#print axioms event_le
end AlignedCells
