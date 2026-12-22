import Mathlib

/-!
# Arithmetic of the positive side (Sections 5 to 7)

* `not_dvd_prime_pow`: a modulus with two distinct prime factors divides no prime power
  (Theorem 2, the case of two prime factors).
* `choose_prime_pow_digit`: `C(c, p^i) ≡ ⌊c / p^i⌋ mod p` (the `i`-th base-`p` digit of `c`).
* `prime_pow_dvd_iff_digits`: `p^h ∣ c` iff the digits `0, …, h-1` of `c` vanish.
* `prime_power_decision`: `1 - ∏_{i<h} (1 - C(c, p^i)^(p-1)) ≡ [p^h ∤ c] (mod p)` (Lemma 8).
* `residue_ne_zero_of_support`: a nonzero integer whose prime factors avoid `p` is nonzero
  modulo `p` (Corollary 1).
* `pow_base_change`, `pow_base_change'`: the scalings used for the classes `G_b` (Theorem 3).
* `mean_sign`: `∑_{i < 2K} (-1)^{f(i)} = 2K - 2 w`, so the return amplitude is `1 - w / K`.
* `digit_rotation`: the amplitudes of the exact digit preparation (Lemma 10).
-/

namespace LwppOracle

open Finset

/-- A modulus with two distinct prime factors divides no prime power. -/
theorem not_dvd_prime_pow {m p q₁ q₂ t : ℕ} (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) (h₁ : q₁ ∣ m) (h₂ : q₂ ∣ m) : ¬ m ∣ p ^ t := by
  intro hm
  have e₁ : q₁ = p := (Nat.prime_dvd_prime_iff_eq hq₁ hp).mp (hq₁.dvd_of_dvd_pow (h₁.trans hm))
  have e₂ : q₂ = p := (Nat.prime_dvd_prime_iff_eq hq₂ hp).mp (hq₂.dvd_of_dvd_pow (h₂.trans hm))
  exact hne (e₁.trans e₂.symm)

/-- `C(c, p^i)` is congruent to the `i`-th base-`p` digit of `c`. -/
theorem choose_prime_pow_digit (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    ∀ c : ℕ, c.choose (p ^ i) ≡ c / p ^ i % p [MOD p] := by
  induction i with
  | zero => intro c; simp [Nat.ModEq]
  | succ i ih =>
    intro c
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := c) (k := p ^ (i + 1))
      (p := p)
    have hpos : 0 < p := hp.out.pos
    have e1 : p ^ (i + 1) % p = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ _
    have e2 : p ^ (i + 1) / p = p ^ i := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ hpos
    rw [e1, e2, Nat.choose_zero_right, one_mul] at h
    have e3 : c / p ^ (i + 1) = c / p / p ^ i := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e3]
    exact h.trans (ih (c / p))

/-- `p^h ∣ c` iff the base-`p` digits `0, …, h-1` of `c` vanish. -/
theorem prime_pow_dvd_iff_digits (p : ℕ) [hp : Fact p.Prime] (h c : ℕ) :
    p ^ h ∣ c ↔ ∀ i < h, c / p ^ i % p = 0 := by
  have hpos : 0 < p := hp.out.pos
  induction h with
  | zero => simp
  | succ h ih =>
    constructor
    · intro hd i hi
      have hd' : p ^ h ∣ c := (pow_dvd_pow p (Nat.le_succ h)).trans hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih.mp hd' i hi
      · subst hi
        obtain ⟨m, rfl⟩ := hd
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hpos _)]
        exact Nat.mul_mod_right _ _
    · intro hall
      have hd' : p ^ h ∣ c := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      obtain ⟨m, rfl⟩ := hd'
      have hm : m % p = 0 := by
        have := hall h (Nat.lt_succ_self h)
        rwa [Nat.mul_div_cancel_left _ (pow_pos hpos _)] at this
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
      exact ⟨k, by ring⟩

/-- **The prime-power decision.** -/
theorem prime_power_decision (p : ℕ) [hp : Fact p.Prime] (h c : ℕ) :
    (1 - ∏ i ∈ range h, (1 - ((c.choose (p ^ i) : ℕ) : ZMod p) ^ (p - 1)) : ZMod p)
      = if p ^ h ∣ c then 0 else 1 := by
  have hfactor : ∀ i, (1 - ((c.choose (p ^ i) : ℕ) : ZMod p) ^ (p - 1))
      = if c / p ^ i % p = 0 then 1 else 0 := by
    intro i
    have hd : ((c.choose (p ^ i) : ℕ) : ZMod p) = ((c / p ^ i % p : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_prime_pow_digit p i c)
    rw [hd]
    have hzero : ((c / p ^ i % p : ℕ) : ZMod p) = 0 ↔ c / p ^ i % p = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt _ hp.out.pos)
      · intro h0; rw [h0]; exact dvd_zero p
    split_ifs with h0
    · rw [hzero.mpr h0, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (fun h' => h0 (hzero.mp h')), sub_self]
  simp_rw [hfactor, prod_boole]
  by_cases hd : p ^ h ∣ c
  · have hall := (prime_pow_dvd_iff_digits p h c).mp hd
    rw [if_pos (fun i hi => hall i (mem_range.mp hi)), if_pos hd, sub_self]
  · have hall : ¬ ∀ i ∈ range h, c / p ^ i % p = 0 := fun h' =>
      hd ((prime_pow_dvd_iff_digits p h c).mpr (fun i hi => h' i (mem_range.mpr hi)))
    rw [if_neg hall, if_neg hd, sub_zero]

/-- A nonzero integer whose prime factors all lie in `S` is nonzero modulo every prime `p ∉ S`. -/
theorem residue_ne_zero_of_support (p : ℕ) [hp : Fact p.Prime] (S : Finset ℕ) (g : ℤ)
    (hg : g ≠ 0) (hS : ∀ q : ℕ, q.Prime → q ∣ g.natAbs → q ∈ S) (hpS : p ∉ S) :
    (g : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have : p ∣ g.natAbs := Int.natCast_dvd.mp h
  exact hpS (hS p hp.out this)

/-- In particular a value `c * b ^ u` with `p ∤ c b` is nonzero modulo `p`. -/
theorem power_target_ne_zero (p : ℕ) [hp : Fact p.Prime] (c b u : ℕ) (hpc : ¬ p ∣ c * b) :
    (((c * b ^ u : ℕ) : ℤ) : ZMod p) ≠ 0 := by
  intro h
  rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
  rcases (Nat.Prime.dvd_mul hp.out).mp h with h1 | h1
  · exact hpc (Dvd.dvd.mul_right h1 b)
  · exact hpc (Dvd.dvd.mul_left (hp.out.dvd_of_dvd_pow h1) c)

/-- `p ^ t * (b / p) ^ t = b ^ t` for `p ∣ b`. -/
theorem pow_base_change {p b : ℕ} (h : p ∣ b) (t : ℕ) : p ^ t * (b / p) ^ t = b ^ t := by
  rw [← mul_pow, Nat.mul_div_cancel' h]

/-- `b ^ t * (c ^ k / b) ^ t = c ^ (k t)` for `b ∣ c ^ k`. -/
theorem pow_base_change' {b c k : ℕ} (h : b ∣ c ^ k) (t : ℕ) :
    b ^ t * (c ^ k / b) ^ t = c ^ (k * t) := by
  rw [← mul_pow, Nat.mul_div_cancel' h, pow_mul]

/-- If every prime factor of `b > 0` divides `c`, then `b ∣ c ^ b`. -/
theorem dvd_pow_of_support {b c : ℕ} (hb : 0 < b)
    (h : ∀ q : ℕ, q.Prime → q ∣ b → q ∣ c) : b ∣ c ^ b := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [zero_pow hb.ne']; exact dvd_zero b
  rw [← Nat.factorization_le_iff_dvd hb.ne' (pow_ne_zero _ hc.ne'), Nat.factorization_pow]
  intro q
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q.Prime ∧ q ∣ b
  · have hqc := h q hq.1 hq.2
    have h1 : 1 ≤ c.factorization q := (hq.1.dvd_iff_one_le_factorization hc.ne').mp hqc
    have h2 : b.factorization q < b :=
      lt_of_lt_of_le (Nat.lt_pow_self hq.1.one_lt) (Nat.ordProj_le q hb.ne')
    nlinarith
  · have : b.factorization q = 0 := by
      rcases not_and_or.mp hq with h' | h'
      · exact Nat.factorization_eq_zero_of_not_prime b h'
      · exact Nat.factorization_eq_zero_of_not_dvd h'
    rw [this]; exact Nat.zero_le _

/-- **Mean sign.** With `w` marked indices among `2K`, the sum of signs is `2K - 2w`. -/
theorem mean_sign (N : ℕ) (f : ℕ → Bool) :
    (∑ i ∈ range N, (if f i then (-1 : ℚ) else 1))
      = N - 2 * ((range N).filter (fun i => f i)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, range_add_one, filter_insert]
    by_cases hf : f N
    · rw [if_pos hf, if_pos hf, card_insert_of_notMem (by simp)]
      push_cast; ring
    · rw [if_neg hf, if_neg hf]
      push_cast; ring

/-- The return amplitude of the mean-sign test: `1` for `w = 0` and `0` for `w = K`. -/
theorem mean_sign_endpoints (K : ℕ) (hK : 0 < K) (f : ℕ → Bool)
    (hw : ((range (2 * K)).filter (fun i => f i)).card = 0 ∨
      ((range (2 * K)).filter (fun i => f i)).card = K) :
    (∑ i ∈ range (2 * K), (if f i then (-1 : ℚ) else 1)) / (2 * K)
      = if ((range (2 * K)).filter (fun i => f i)).card = 0 then 1 else 0 := by
  rw [mean_sign]
  have hK' : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  rcases hw with h | h
  · rw [h, if_pos rfl, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    exact div_self (mul_ne_zero two_ne_zero hK')
  · rw [h, if_neg hK.ne']; push_cast; ring

/-- **Exact digit preparation, amplitudes.** For `p ≤ R < 2p` put `a = √(1 - R/(4p))` and
`d = √(R/(4p))`.  Then `a² + d² = 1`; the amplitude `d / √R` of each good basis state satisfies
`p (d/√R)² = 1/4`; the overlap `1 - 2 · (1/4)` is `1/2`; doubling the good part gives amplitude
`1/√p` on each of `p` states, of total weight one.  Also `a = √((4p - R) p) / (2p)` and
`d = √(R p) / (2p)`. -/
theorem digit_rotation (p R : ℝ) (hp : 0 < p) (hpR : p ≤ R) (hR : R < 2 * p) :
    let a := Real.sqrt (1 - R / (4 * p))
    let d := Real.sqrt (R / (4 * p))
    a ^ 2 + d ^ 2 = 1 ∧ p * (d / Real.sqrt R) ^ 2 = 1 / 4 ∧ 1 - 2 * (1 / 4 : ℝ) = 1 / 2 ∧
      p * (2 * (d / Real.sqrt R)) ^ 2 = 1 ∧
      a = Real.sqrt ((4 * p - R) * p) / (2 * p) ∧ d = Real.sqrt (R * p) / (2 * p) := by
  intro a d
  have hRpos : 0 < R := by linarith
  have h1 : 0 ≤ R / (4 * p) := by positivity
  have h2 : 0 ≤ 1 - R / (4 * p) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have ha : a ^ 2 = 1 - R / (4 * p) := Real.sq_sqrt h2
  have hd : d ^ 2 = R / (4 * p) := Real.sq_sqrt h1
  have hsR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hRpos.le
  have hsRne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
  have hg : p * (d / Real.sqrt R) ^ 2 = 1 / 4 := by
    rw [div_pow, hd, hsR]; field_simp
  refine ⟨by rw [ha, hd]; ring, hg, by norm_num, ?_, ?_, ?_⟩
  · have : p * (2 * (d / Real.sqrt R)) ^ 2 = 4 * (p * (d / Real.sqrt R) ^ 2) := by ring
    rw [this, hg]; norm_num
  · have h2p : 0 < 2 * p := by positivity
    rw [eq_div_iff h2p.ne']
    have e : 1 - R / (4 * p) = (4 * p - R) * p / (2 * p) ^ 2 := by field_simp; ring
    show Real.sqrt (1 - R / (4 * p)) * (2 * p) = _
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h2p.le, div_mul_cancel₀ _ h2p.ne']
  · have h2p : 0 < 2 * p := by positivity
    rw [eq_div_iff h2p.ne']
    have e : R / (4 * p) = R * p / (2 * p) ^ 2 := by field_simp; ring
    show Real.sqrt (R / (4 * p)) * (2 * p) = _
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h2p.le, div_mul_cancel₀ _ h2p.ne']

end LwppOracle

#print axioms LwppOracle.not_dvd_prime_pow
#print axioms LwppOracle.prime_power_decision
#print axioms LwppOracle.residue_ne_zero_of_support
#print axioms LwppOracle.power_target_ne_zero
#print axioms LwppOracle.pow_base_change
#print axioms LwppOracle.pow_base_change'
#print axioms LwppOracle.dvd_pow_of_support
#print axioms LwppOracle.mean_sign_endpoints
#print axioms LwppOracle.digit_rotation
