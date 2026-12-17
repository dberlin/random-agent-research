import NarrowPrimes
import NarrowBase

noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset Filter GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical

variable {m d : ℕ} {Q : Finset ℕ}

private def endpoint (m p : ℕ) : ℝ := 8 * 2^m / (p:ℝ)

private def partners (m p : ℕ) := primeBand (endpoint m p) (p : ZMod 4)

private theorem odd_class (h₃ : 3 ≤ d) (hQ : dyadic d Q) {p : ℕ} (hp : p ∈ Q) :
    (p:ZMod 4) = 1 ∨ (p:ZMod 4) = 3 := by
  have h : 2^1 ≤ (2:ℕ)^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hodd := (hQ p hp).1.eq_two_or_odd.resolve_left (ne_of_gt (h.trans_lt (hQ p hp).2.1))
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h|h
  · left; apply ZMod.val_injective 4; rw [ZMod.val_natCast]; exact h
  · right; apply ZMod.val_injective 4; rw [ZMod.val_natCast]; exact h

private theorem partner_bounds (h₃ : 3 ≤ d) (hd : 4*d ≤ m) (hQ : dyadic d Q) {p q : ℕ}
    (hp : p ∈ Q) (hq : q ∈ partners m p) :
    Nat.Prime q ∧ 2^d < q ∧ 4*2^m < p*q ∧ p*q < 8*2^m ∧ (p*q) % 4 = 1 := by
  obtain ⟨pp, _, pu⟩ := hQ p hp
  obtain ⟨pq, eq, lo, hi⟩ := mem_primeBand.mp hq
  have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
  unfold endpoint at lo hi
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ pos] at lo
  rw [lt_div_iff₀ pos] at hi
  have l : 4*2^m < p*q := by exact_mod_cast (show 4*(2:ℝ)^m < p*q by linarith)
  have u : p*q < 8*2^m := by exact_mod_cast (show (p:ℝ)*q < 8*(2:ℝ)^m by linarith)
  have big : 2^d < q := by
    by_contra! h
    have hh : p*q ≤ 2^m := (Nat.mul_le_mul pu.le h).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have e : ((p*q:ℕ):ZMod 4) = 1 := by
    rw [Nat.cast_mul, eq]
    rcases odd_class h₃ hQ hp with h|h <;> rw [h] <;> decide
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast] at h
  exact ⟨pq,big,l,u,h⟩

private theorem count_pairs (h₃ : 3 ≤ d) (hd : 4*d ≤ m) (hQ : dyadic d Q) :
    (∑ p ∈ Q, (partners m p).card) ≤ (Y m d Q).card := by
  let F := fun t : Σ _ : ℕ, ℕ => encode m (t.1*t.2/4)
  let S := Q.sigma (partners m)
  have key (t) (ht : t ∈ S) :
      t.1 ∈ Q ∧ Nat.Prime t.2 ∧ 2^d < t.2 ∧ number (F t) = t.1*t.2 := by
    obtain ⟨hp,hq⟩ := mem_sigma.mp ht
    obtain ⟨pq,big,l,u,e⟩ := partner_bounds h₃ hd hQ hp hq
    refine ⟨hp,pq,big,?_⟩
    unfold F number
    rw [value_encode (by omega) (by omega)]
    omega
  rw [← card_sigma]
  apply card_le_card_of_injOn F
  · intro t ht
    obtain ⟨hp, pq, big, e⟩ := key t ht
    exact mem_filter.mpr ⟨mem_univ _, t.1, hp, t.2, pq, big, e⟩
  rintro ⟨p,q⟩ ht ⟨r,s⟩ hu e
  obtain ⟨hp, _, _, ep⟩ := key _ ht
  obtain ⟨hr, ps, bs, er⟩ := key _ hu
  have prod : p*q = r*s := ep.symm.trans ((congrArg number e).trans er)
  obtain ⟨pp, _, pu⟩ := hQ p hp
  have pd : p ∣ r*s := prod ▸ dvd_mul_right p q
  have pe : p = r := by
    rcases pp.dvd_mul.mp pd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pp (hQ r hr).1).mp h
    have hps := (Nat.prime_dvd_prime_iff_eq pp ps).mp h
    exact False.elim ((pu.trans bs).ne hps)
  subst r
  have := Nat.eq_of_mul_eq_mul_left pp.pos prod
  subst s
  rfl

private theorem log_pow_two_le (k : ℕ) : log ((2:ℝ)^k) ≤ (k:ℝ) := by
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

private theorem classSet_eq {d : ℕ} (hd : 1 ≤ d) (a : Bool) :
    classSet d a = primeBand ((2:ℝ)^d) (residue a) := by
  have e : (2:ℝ)^d/2 = 2^(d-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  ext p
  rw [classSet, mem_filter, mem_Ioo, mem_primeBand, e]
  have l : (2:ℝ)^(d-1) < p ↔ 2^(d-1) < p := by norm_cast
  have u : (p:ℝ) < 2^d ↔ p < 2^d := by norm_cast
  rw [l,u]
  tauto

theorem dyadic_density : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ a : Bool, c*2^d/d ≤ ((classSet d a).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := dyadic_primes
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually h,
    eventually_ge_atTop 1] with d H hd a
  have h₁ := (H (residue a) (by cases a <;> decide)).1
  rw [classSet_eq hd, div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  exact h₁.trans (mul_le_mul_of_nonneg_left (log_pow_two_le d) (by positivity))

private theorem endpoint_bounds (hd : 4*d ≤ m) (hQ : dyadic d Q) {p : ℕ} (hp : p ∈ Q) :
    (2:ℝ)^(m/2) ≤ endpoint m p ∧ log (endpoint m p) ≤ (m:ℝ)+3 := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (hQ p hp).1.pos
  have hp₂ : (p:ℝ) ≤ 2^d := by exact_mod_cast (hQ p hp).2.2.le
  unfold endpoint
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < (p:ℝ))]
    calc
      _ ≤ (2:ℝ)^(m/2)*2^d := mul_le_mul_of_nonneg_left hp₂ (by positivity)
      _ ≤ 2^m := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by linarith [show 0 < (2:ℝ)^m by positivity]
  · refine le_trans (log_le_log (by positivity) (show 8*(2:ℝ)^m/p ≤ 2^(m+3) from ?_)) ?_
    · rw [pow_add]
      exact (div_le_self (by positivity) hp₁).trans_eq (by ring)
    · exact_mod_cast log_pow_two_le (m+3)

/-- Uniform over all dyadic subsets: the threshold depends only on the cube dimension. -/
theorem Y_density : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (d : ℕ) (Q : Finset ℕ), 3 ≤ d → 4*d ≤ m → dyadic d Q →
    c*2^m*LeastPrimeBitBounds.harmonic Q/(m+3) ≤ (Y m d Q).card := by
  obtain ⟨c,hc,h⟩ := dyadic_primes
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  have ht : Tendsto (fun m : ℕ => m/2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with m hm
    omega
  have ht' := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp ht
  refine ⟨c*8, by positivity, ?_⟩
  filter_upwards [ht'.eventually (eventually_ge_atTop X)] with m hm d Q h₃ hd hQ
  have hc' : (∑ p ∈ Q, ((partners m p).card:ℝ)) ≤ (Y m d Q).card := by
    exact_mod_cast count_pairs h₃ hd hQ
  refine le_trans ?_ hc'
  rw [LeastPrimeBitBounds.harmonic, mul_sum, sum_div]
  apply sum_le_sum
  intro p hp
  obtain ⟨l,u⟩ := endpoint_bounds hd hQ hp
  have h₁ := (hX (endpoint m p) (le_trans hm l) p (odd_class h₃ hQ hp)).1
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m+3)]
  calc
    _ = c * endpoint m p := by unfold endpoint; ring
    _ ≤ _ := h₁.trans (mul_le_mul_of_nonneg_left u (by positivity))

theorem dyadic_upper : ∀ᶠ d : ℕ in atTop, ∀ a : Bool,
    ((classSet d a).card:ℝ) ≤ (12/log 2)*2^d/d := by
  obtain ⟨_,_,h⟩ := dyadic_primes
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually h,
    eventually_ge_atTop 1] with d H hd a
  have h₂ := (H (residue a) (by cases a <;> decide)).2
  rw [log_pow] at h₂
  rw [classSet_eq hd, le_div_iff₀ (by positivity : 0 < (d:ℝ)), div_mul_eq_mul_div,
    le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact (mul_assoc _ _ _).le.trans h₂

/-- In particular, either of the two prescribed classes alone yields
`≫ 2^m / (d (m + 3))` promised inputs, uniformly in `m ≥ 4d`. -/
theorem Y_class_density : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, 4*d ≤ m →
    ∀ a : Bool, c*2^m/((d:ℝ)*(m+3)) ≤ (Y m d (classSet d a)).card := by
  obtain ⟨c,hc,h⟩ := dyadic_density
  obtain ⟨r,hr,h'⟩ := Y_density
  obtain ⟨M,hM⟩ := eventually_atTop.1 h'
  refine ⟨r*c, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop M, eventually_ge_atTop 3] with d hd hM' h₃ m hm a
  have hQ : dyadic d (classSet d a) := by
    intro p hp
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hp
    exact ⟨hp,mem_Ioo.mp hi⟩
  have hh : c / d ≤ LeastPrimeBitBounds.harmonic (classSet d a) := by
    calc
      _ = c*2^d/d * (1/2^d) := by field_simp
      _ ≤ ((classSet d a).card:ℝ) * (1/2^d) :=
        mul_le_mul_of_nonneg_right (hd a) (by positivity)
      _ ≤ _ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun p hp => one_div_le_one_div_of_le
          (by exact_mod_cast (hQ p hp).1.pos) (by exact_mod_cast (hQ p hp).2.2.le)
  refine le_trans ?_ (hM m (by omega) d _ h₃ hm hQ)
  rw [show r*c*2^m/((d:ℝ)*(m+3)) = r*2^m*(c/d)/(m+3) by
    rw [div_eq_mul_inv, mul_inv_rev]; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)

#print axioms dyadic_upper
#print axioms Y_class_density
#print axioms dyadic_density
#print axioms Y_density
end LeastPrimeBitBounds.Narrow
