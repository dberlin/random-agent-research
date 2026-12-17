import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
A uniform lower bound for the support of `(1-X)^M` at both prime factors.
All counts are finite. We use fifth powers so the cutoff is exactly `2^(b/5)`,
without rounding the support size or requiring real powers.
-/

namespace Sparsification

open Finset Polynomial

/-- Indices of binomial coefficients not divisible by `p`. -/
def row (p n : ℕ) : Finset ℕ := (range (n + 1)).filter fun k => ¬p ∣ n.choose k

def S (p n : ℕ) : ℕ := (row p n).card

lemma mem_row {p n k : ℕ} : k ∈ row p n ↔ ¬p ∣ n.choose k := by
  simp only [row, mem_filter, mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun h => le_of_not_gt fun hlt => h (Nat.choose_eq_zero_of_lt hlt ▸ dvd_zero _)

/-- The signs in the binomial expansion do not change the support, even at `p = 2`. -/
theorem support_eq_row (p n : ℕ) :
    ((1 - X : (ZMod p)[X]) ^ n).support = row p n := by
  ext k
  have he : (1 - X : (ZMod p)[X]) = C (-1) * (X + C (-1)) := by simp [sub_eq_add_neg, add_comm]
  rw [mem_support_iff, mem_row, he, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
  simp [ZMod.natCast_eq_zero_iff]

theorem support_card (p n : ℕ) :
    ((1 - X : (ZMod p)[X]) ^ n).support.card = S p n := by
  rw [support_eq_row]; rfl

private lemma row_step {p n k : ℕ} (hp : p.Prime) :
    k ∈ row p n ↔ k % p ≤ n % p ∧ k / p ∈ row p (n / p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [mem_row, mem_row, (Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := n) (k := k) (p := p)).dvd_iff (dvd_refl p), hp.dvd_mul, not_or]
  refine and_congr_left' ⟨fun h => le_of_not_gt fun hlt => h ?_, fun h hd => ?_⟩
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact dvd_zero _
  · apply (Nat.mod_lt n hp.pos).not_ge
    rw [← hp.dvd_factorial, ← Nat.choose_mul_factorial_mul_factorial h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

/-- Fine's digit-product formula, in one-digit recursive form. -/
theorem fine_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    S p n = (n % p + 1) * S p (n / p) := by
  unfold S
  rw [← card_range (n % p + 1), ← card_product]
  refine card_bij (fun k _ => (k % p, k / p)) ?_ ?_ ?_
  · intro k hk
    simpa only [mem_product, mem_range, Nat.lt_succ_iff] using (row_step hp).mp hk
  · intro a _ b _ hab
    rw [Prod.mk.injEq] at hab
    exact (Nat.mod_add_div a p).symm.trans (by rw [hab.1, hab.2, Nat.mod_add_div])
  · rintro ⟨a, c⟩ hac
    simp only [mem_product, mem_range, Nat.lt_succ_iff] at hac
    have ha := hac.1.trans_lt (Nat.mod_lt n hp.pos)
    have hmod : (a + p * c) % p = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (a + p * c) / p = c := by
      rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt ha, zero_add]
    exact ⟨a + p * c, by rwa [row_step hp, hmod, hdiv], Prod.ext hmod hdiv⟩

lemma S_zero {p : ℕ} (hp : p.Prime) : S p 0 = 1 := by
  have eq : row p 0 = {0} := by
    ext k
    simp only [row, mem_filter, mem_range, Nat.zero_add, Nat.lt_one_iff, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by simpa [h] using hp.not_dvd_one⟩⟩
  rw [S, eq, card_singleton]

lemma S_pos {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 < S p n :=
  card_pos.mpr ⟨0, mem_row.mpr (by simpa using hp.not_dvd_one)⟩

theorem fine {p n d : ℕ} (hp : p.Prime) (hn : n < p ^ d) :
    S p n = ∏ i ∈ range d, (n / p ^ i % p + 1) := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, S_zero hp]
  | succ d ih =>
    rw [pow_succ] at hn
    rw [fine_step hp n, ih ((Nat.div_lt_iff_lt_mul hp.pos).mpr hn), prod_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul, mul_comm]

private def digitWeight (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1) ^ 3

/-- A finite head and a telescoping `1/(2n²)` majorant for the tail. -/
lemma digit_sum (p : ℕ) : (∑ i ∈ range p, digitWeight i) < 121 / 100 := by
  have bound (n : ℕ) (hn : 4 ≤ n) :
      (∑ i ∈ range n, digitWeight i) + 1 / (2 * (n : ℚ) ^ 2) < 121 / 100 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [sum_range_succ, digitWeight]
    | succ n hn ih =>
      have hn' : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      have ht : digitWeight n + 1 / (2 * ((n : ℚ) + 1) ^ 2) ≤ 1 / (2 * (n : ℚ) ^ 2) := by
        unfold digitWeight
        field_simp
        nlinarith
      rw [sum_range_succ, Nat.cast_succ, add_assoc]
      exact (add_le_add_right ht _).trans_lt ih
  have h := bound (max 4 p) (le_max_left _ _)
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
    (range_mono (le_max_right 4 p)) (fun i _ _ => ?_)) ?_
  · unfold digitWeight; positivity
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h

private lemma sum_blocks (f : ℕ → ℚ) (p m : ℕ) :
    ∑ n ∈ range (m * p), f n = ∑ j ∈ range m, ∑ i ∈ range p, f (j * p + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Summing over padded strings factors the inverse third moment exactly. -/
theorem moment {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (∑ n ∈ range (p ^ d), 1 / (S p n : ℚ) ^ 3) = (∑ i ∈ range p, digitWeight i) ^ d := by
  induction d with
  | zero => simp [S_zero hp]
  | succ d ih =>
    rw [pow_succ, sum_blocks, pow_succ (∑ i ∈ range p, digitWeight i), ← ih, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [fine_step hp (j * p + i), add_comm (j * p), mul_comm j p, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hp.pos, Nat.mod_eq_of_lt hi', Nat.div_eq_of_lt hi', zero_add]
    unfold digitWeight
    push_cast
    rw [mul_pow, one_div, mul_inv_rev, one_div, one_div]

/-- Positive sparse rows in the admissible interval. -/
def sparse (b p H : ℕ) : Finset ℕ :=
  (range (2 ^ (b ^ 2))).filter fun n => 0 < n ∧ S p n ≤ H

def primes (b : ℕ) : Finset ℕ :=
  (range (2 ^ b)).filter fun p => p.Prime ∧ 2 ^ (b - 1) ≤ p

lemma mem_primes {b p : ℕ} : p ∈ primes b ↔ p.Prime ∧ 2 ^ (b - 1) ≤ p ∧ p < 2 ^ b := by
  simp only [primes, mem_filter, mem_range]; tauto

lemma sparse_bound {b p : ℕ} (hb : 2 ≤ b) (hp : p ∈ primes b) (H : ℕ) :
    ((sparse b p H).card : ℚ) ≤ (H : ℚ) ^ 3 * (121 / 100) ^ (b + 2) := by
  obtain ⟨hpp, hlo, _⟩ := mem_primes.mp hp
  have digits : 2 ^ (b ^ 2) ≤ p ^ (b + 2) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hlo (b + 2))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have he : b - 1 + 1 = b := by omega
    nlinarith
  have sub : sparse b p H ⊆ range (p ^ (b + 2)) :=
    (filter_subset _ _).trans (range_mono digits)
  calc
    _ = ∑ _ ∈ sparse b p H, (1 : ℚ) := by simp
    _ ≤ ∑ n ∈ sparse b p H, (H : ℚ) ^ 3 * (1 / (S p n : ℚ) ^ 3) := by
      refine sum_le_sum fun n hn => ?_
      have hpos : (0 : ℚ) < S p n := by exact_mod_cast S_pos hpp n
      rw [← mul_div_assoc, mul_one, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hpos.le (by exact_mod_cast (mem_filter.mp hn).2.2) _
    _ ≤ ∑ n ∈ range (p ^ (b + 2)), (H : ℚ) ^ 3 * (1 / (S p n : ℚ) ^ 3) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, moment hpp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg (fun _ _ => by unfold digitWeight; positivity)) (digit_sum p).le _) (by positivity)

/-- The largest integer at or below the exact fifth-root threshold. -/
def cutoff (b : ℕ) : ℕ := Nat.findGreatest (fun h => h ^ 5 ≤ 2 ^ b) (2 ^ b)

lemma cutoff_pow (b : ℕ) : cutoff b ^ 5 ≤ 2 ^ b :=
  Nat.findGreatest_spec (P := fun h => h ^ 5 ≤ 2 ^ b) (Nat.zero_le _) (by simp)

lemma le_cutoff {x b : ℕ} (h : x ^ 5 ≤ 2 ^ b) : x ≤ cutoff b :=
  Nat.le_findGreatest ((Nat.le_self_pow (by decide : 5 ≠ 0) x).trans h) h

/-- Distinct prime divisors cost at least one bit each. -/
lemma divisor_count {n d : ℕ} (hn : 0 < n) (hlt : n < 2 ^ d) :
    n.primeFactors.card ≤ d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _ ∈ n.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn n.prod_primeFactors_dvd
    _ ≤ _ := hlt.le

private def oriented (b : ℕ) : Finset (ℕ × ℕ) :=
  (primes b).biUnion fun p =>
    ((sparse b p (cutoff b)).biUnion Nat.primeFactors).image (fun q => (p, q))

private lemma oriented_bound {b : ℕ} (hb : 2 ≤ b) :
    ((oriented b).card : ℚ) ≤
      (primes b).card * (b : ℚ) ^ 2 * (cutoff b : ℚ) ^ 3 * (121 / 100) ^ (b + 2) := by
  let f (p : ℕ) := ((sparse b p (cutoff b)).biUnion Nat.primeFactors).image (fun q => (p, q))
  have hc : (oriented b).card ≤ ∑ p ∈ primes b, (f p).card := card_biUnion_le
  calc
    _ ≤ ∑ p ∈ primes b, ((f p).card : ℚ) := by exact_mod_cast hc
    _ ≤ ∑ _ ∈ primes b, ((cutoff b : ℚ) ^ 3 * (121 / 100) ^ (b + 2)) * (b : ℚ) ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      have h : (f p).card ≤ (sparse b p (cutoff b)).card * b ^ 2 := by
        refine card_image_le.trans (card_biUnion_le_card_mul _ _ _ fun n hn => ?_)
        obtain ⟨h₁, h₂, _⟩ := mem_filter.mp hn
        exact divisor_count h₂ (mem_range.mp h₁)
      exact le_trans (by exact_mod_cast h : ((f p).card : ℚ) ≤
        ((sparse b p (cutoff b)).card : ℚ) * (b : ℚ) ^ 2)
        (mul_le_mul_of_nonneg_right (sparse_bound hb hp _) (by positivity))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private lemma mem_oriented {p q n b : ℕ} (hp : p ∈ primes b) (hq : q.Prime)
    (hn : 0 < n) (hlt : n < 2 ^ (b ^ 2)) (hd : q ∣ n) (hs : S p n ^ 5 ≤ 2 ^ b) :
    (p, q) ∈ oriented b := by
  refine mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨q, ?_, rfl⟩⟩
  exact mem_biUnion.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hlt, hn, le_cutoff hs⟩,
    hq.mem_primeFactors hd hn.ne'⟩

/-- A *single* pair must work simultaneously at both primes for *all* multipliers. -/
def Good (b p q : ℕ) : Prop :=
  ∀ e : ℕ, 0 < e → e * p * q < 2 ^ (b ^ 2) →
    2 ^ b < ((1 - X : (ZMod p)[X]) ^ (e * p * q)).support.card ^ 5 ∧
    2 ^ b < ((1 - X : (ZMod q)[X]) ^ (e * p * q)).support.card ^ 5

open scoped Classical

/-- Exactly the failing ordered pairs of distinct `b`-bit primes. -/
noncomputable def exceptional (b : ℕ) : Finset (ℕ × ℕ) :=
  (primes b).offDiag.filter fun x => ¬Good b x.1 x.2

lemma outside_exceptional {b p q : ℕ} (hp : p ∈ primes b) (hq : q ∈ primes b) (hne : p ≠ q)
    (h : (p, q) ∉ exceptional b) : Good b p q := by
  by_contra hg
  exact h (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp, hq, hne⟩, hg⟩)

/-- Finite exceptional-pair bound; no prime-distribution estimate is used here. -/
theorem exceptional_bound {b : ℕ} (hb : 2 ≤ b) :
    ((exceptional b).card : ℚ) ≤ 2 * (primes b).card * (b : ℚ) ^ 2 *
      (cutoff b : ℚ) ^ 3 * (121 / 100) ^ (b + 2) := by
  have sub : exceptional b ⊆ oriented b ∪ (oriented b).image Prod.swap := by
    rintro ⟨p,q⟩ hx
    obtain ⟨hpq, hbad⟩ := mem_filter.mp hx
    obtain ⟨hp, hq, _⟩ := mem_offDiag.mp hpq
    have hpp := (mem_primes.mp hp).1
    have hqp := (mem_primes.mp hq).1
    apply mem_union.mpr
    by_contra! h
    apply hbad
    intro e he hlt
    have hn := Nat.mul_pos (Nat.mul_pos he hpp.pos) hqp.pos
    rw [support_card, support_card]
    exact ⟨lt_of_not_ge fun hs =>
      h.1 (mem_oriented hp hqp hn hlt (dvd_mul_left _ _) hs),
      lt_of_not_ge fun hs => h.2 (mem_image.mpr ⟨(q,p),
        mem_oriented hq hpp hn hlt (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hs, rfl⟩)⟩
  have hc : (exceptional b).card ≤ (oriented b).card + (oriented b).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hc' : ((exceptional b).card : ℚ) ≤ (oriented b).card + ((oriented b).card : ℚ) := by
    exact_mod_cast hc
  linarith only [hc', oriented_bound hb]

/-! ## An elementary count of primes in the dyadic interval

Retain the contribution of the primes above `m` in the Erdős argument for
Bertrand's postulate (as in `Mathlib.NumberTheory.Bertrand`).
-/

open Nat in
private lemma central_bound {b m : ℕ} (hm : 2 < m)
    (hlo : m = 2 ^ (b - 1)) (hhi : 2 * m = 2 ^ b) :
    centralBinom m ≤ (2 * m) ^ (sqrt (2 * m) + (primes b).card) * 4 ^ (2 * m / 3) := by
  let T := (range (2 * m + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  let special (p : ℕ) := p ≤ sqrt (2 * m) ∨ m < p
  have hpos : 0 < 2 * m := by omega
  have eq : ∏ p ∈ T, f p = m.centralBinom := by
    rw [← Nat.prod_pow_factorization_centralBinom m]
    -- Filter the full factorization before splitting it into two groups.
    exact prod_filter_of_ne fun p _ h => by
      by_contra hn
      exact h (by simp [f, factorization_eq_zero_of_not_prime _ hn])
  rw [← eq, ← prod_filter_mul_prod_filter_not T special]
  apply Nat.mul_le_mul
  · have sub : T.filter special ⊆ Icc 1 (sqrt (2 * m)) ∪ primes b := by
      intro p hp
      obtain ⟨hpT, hs⟩ := mem_filter.mp hp
      obtain ⟨hr, hpp⟩ := mem_filter.mp hpT
      apply mem_union.mpr
      rcases hs with h | h
      · exact Or.inl (mem_Icc.mpr ⟨hpp.one_lt.le, h⟩)
      · have hne : p ≠ 2 * m := by
          rintro rfl
          rcases Nat.prime_mul_iff.mp hpp with h' | h' <;> omega
        exact Or.inr (mem_primes.mpr ⟨hpp, hlo ▸ h.le, by rw [← hhi]; have := mem_range.mp hr; omega⟩)
    refine (prod_le_prod (fun p _ => (show f p ≤ 2 * m from
      Nat.pow_factorization_choose_le hpos))).trans ?_
    rw [prod_const]
    apply Nat.pow_le_pow_right hpos
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  · let R := T.filter fun p => ¬special p
    have eqR : ∏ p ∈ R with p ≤ 2 * m / 3, f p = ∏ p ∈ R, f p := by
      refine prod_filter_of_ne fun p hp h => ?_
      have hns : ¬(p ≤ sqrt (2 * m) ∨ m < p) := (mem_filter.mp hp).2
      by_contra hbig
      apply h
      unfold f
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm (by omega : p ≤ m)
        (by omega), pow_zero]
    change ∏ p ∈ R, f p ≤ _
    rw [← eqR]
    refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
    refine (prod_le_prod (fun p hp => (show f p ≤ p from ?_))).trans ?_
    · obtain ⟨hpR, _⟩ := mem_filter.mp hp
      obtain ⟨hpT, hns⟩ := mem_filter.mp hpR
      have hpp := (mem_filter.mp hpT).2
      have hlt : sqrt (2 * m) < p := lt_of_not_ge fun h => hns (Or.inl h)
      exact (Nat.pow_le_pow_right hpp.pos
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hlt))).trans (pow_one p).le
    · apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        obtain ⟨hpR, hle⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
          (mem_filter.mp (mem_filter.mp hpR).1).2⟩
      · exact fun _ hp _ => (mem_filter.mp hp).2.one_lt.le

private lemma sqrt_error {b : ℕ} (hb : 20 ≤ b) :
    6 * b * (2 + Nat.sqrt (2 ^ b)) ≤ 2 ^ b := by
  have h : (18 * b) ^ 2 ≤ 2 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      rw [pow_succ 2 b]
      nlinarith [Nat.mul_le_mul_right b hb]
  have hs : 1 ≤ Nat.sqrt (2 ^ b) := by
    apply Nat.le_sqrt'.mpr
    rw [one_pow]
    exact Nat.succ_le_of_lt (by positivity : 0 < 2 ^ b)
  refine le_trans (show 6 * b * (2 + Nat.sqrt (2 ^ b)) ≤ 18 * b * Nat.sqrt (2 ^ b) by
    nlinarith) ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_two (2 ^ b)]
  exact Nat.mul_le_mul h (Nat.sqrt_le' _)

/-- The number of *other* primes available for each first prime is at least `2^b/(6b)`. -/
theorem prime_count {b : ℕ} (hb : 20 ≤ b) :
    2 ^ b + 6 * b ≤ 6 * b * (primes b).card := by
  let m := 2 ^ (b - 1)
  have hm : 4 ≤ m := by
    change 2 ^ 2 ≤ 2 ^ (b - 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2 * m = 2 ^ b := by
    unfold m
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hc := Nat.four_pow_lt_mul_centralBinom m hm
  have hbound := central_bound (show 2 < m by omega) rfl he
  have hx : 4 ^ m < 2 ^ b *
      ((2 ^ b) ^ (Nat.sqrt (2 ^ b) + (primes b).card) * 4 ^ (2 ^ b / 3)) := by
    rw [← he]
    exact hc.trans_le (Nat.mul_le_mul (by omega) hbound)
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    Nat.pow_lt_pow_iff_right (by decide : 1 < 2), he] at hx
  have herr := sqrt_error hb
  rw [mul_add b] at hx
  rw [mul_add, mul_assoc 6 b (Nat.sqrt _)] at herr
  rw [mul_assoc 6 b]
  omega

/-! ## Exponential decay among ordered distinct pairs -/

private lemma cutoff_cube (b : ℕ) : (cutoff b : ℚ) ^ 3 ≤ (38 / 25) ^ b := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp
  have hc : (cutoff b : ℚ) ^ 5 ≤ 2 ^ b := by exact_mod_cast cutoff_pow b
  rw [← pow_mul, mul_comm 3 5, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hc 3).trans ?_
  rw [← pow_mul, mul_comm b 3, pow_mul, ← pow_mul (38 / 25 : ℚ), mul_comm b 5, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma two_primes {b : ℕ} (hb : 20 ≤ b) : 1 < (primes b).card := by
  by_contra! hsmall
  have h := prime_count hb
  have h₁ := Nat.mul_le_mul_left (6 * b) hsmall
  have h₂ : 0 < 2 ^ b := by positivity
  omega

private lemma pair_count {b : ℕ} (hb : 20 ≤ b) :
    ((primes b).card : ℚ) * 2 ^ b ≤ (primes b).offDiag.card * (6 * (b : ℚ)) := by
  have h := prime_count hb
  have hk := two_primes hb
  have hsub : (primes b).card ≤ (primes b).card * (primes b).card :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hp : (2 : ℚ) ^ b + 6 * b ≤ 6 * b * ((primes b).card : ℚ) := by exact_mod_cast h
  rw [offDiag_card, Nat.cast_sub hsub, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℚ) (primes b).card)]

/-- More precise than a pure exponential for moderate bit lengths. -/
theorem relative_bound {b : ℕ} (hb : 20 ≤ b) :
    ((exceptional b).card : ℚ) ≤
      (primes b).offDiag.card * (18 * (b : ℚ) ^ 3 * (23 / 25) ^ b) := by
  have hr : (38 / 25 : ℚ) * (121 / 100) ≤ 2 * (23 / 25) := by norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) hr b
  rw [mul_pow, mul_pow] at hpow
  calc
    _ ≤ 2 * (primes b).card * (b : ℚ) ^ 2 * (38 / 25) ^ b * (121 / 100) ^ (b + 2) := by
      refine (exceptional_bound (show 2 ≤ b by omega)).trans ?_
      gcongr
      exact cutoff_cube b
    _ = ((primes b).card : ℚ) * (b : ℚ) ^ 2 * (2 * (121 / 100) ^ 2) *
        ((38 / 25) ^ b * (121 / 100) ^ b) := by rw [pow_add]; ring
    _ ≤ ((primes b).card : ℚ) * (b : ℚ) ^ 2 * 3 * (2 ^ b * (23 / 25) ^ b) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
        hpow (by positivity) (by positivity)
    _ = ((primes b).card * (2 : ℚ) ^ b) * (3 * (b : ℚ) ^ 2 * (23 / 25) ^ b) := by ring
    _ ≤ ((primes b).offDiag.card * (6 * (b : ℚ))) * (3 * (b : ℚ) ^ 2 * (23 / 25) ^ b) :=
      mul_le_mul_of_nonneg_right (pair_count hb) (by positivity)
    _ = _ := by ring

private lemma absorb_cubic {b : ℕ} (hb : 512 ≤ b) :
    18 * (b : ℚ) ^ 3 ≤ (21 / 20) ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    have h : (2 : ℚ) ≤ (21 / 20) ^ 16 := by norm_num
    refine le_trans (b := (2 : ℚ) ^ 32) (by norm_num) ?_
    exact (pow_le_pow_left₀ (by norm_num) h 32).trans_eq (pow_mul _ 16 32).symm
  | succ b hb ih =>
    have h : (512 : ℚ) ≤ b := by exact_mod_cast hb
    have hstep : (b : ℚ) + 1 ≤ b * (513 / 512 : ℚ) := by linarith
    rw [pow_succ (21 / 20 : ℚ), Nat.cast_succ]
    calc
      _ ≤ 18 * ((b : ℚ) * (513 / 512)) ^ 3 := by gcongr
      _ = 18 * (b : ℚ) ^ 3 * (513 / 512) ^ 3 := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

/-- Simultaneous binomial sparsification. The denominator is positive; outside one
exceptional set of relative size at most `0.966^b`, *every* positive admissible
multiple has more than `2^(b/5)` nonzero coefficients at *each* of the two primes. -/
theorem simultaneous {b : ℕ} (hb : 512 ≤ b) :
    0 < (primes b).offDiag.card ∧
    ((exceptional b).card : ℚ) / (primes b).offDiag.card ≤ (483 / 500) ^ b ∧
    ∀ p ∈ primes b, ∀ q ∈ primes b, p ≠ q → (p,q) ∉ exceptional b →
      ∀ e : ℕ, 0 < e → e * p * q < 2 ^ (b ^ 2) →
        2 ^ b < ((1 - X : (ZMod p)[X]) ^ (e * p * q)).support.card ^ 5 ∧
        2 ^ b < ((1 - X : (ZMod q)[X]) ^ (e * p * q)).support.card ^ 5 := by
  have hb' : 20 ≤ b := by omega
  have hpos : 0 < (primes b).offDiag.card := by
    have hk := two_primes hb'
    rw [offDiag_card]
    exact Nat.sub_pos_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hk (show 0 < (primes b).card by omega))
  refine ⟨hpos, ?_, fun _ hp _ hq hne hx => outside_exceptional hp hq hne hx⟩
  rw [div_le_iff₀ (by exact_mod_cast hpos : (0 : ℚ) < (primes b).offDiag.card), mul_comm]
  refine (relative_bound hb').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show (483 / 500 : ℚ) = 21 / 20 * (23 / 25) by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_right (absorb_cubic hb) (by positivity)

#print axioms fine
#print axioms exceptional_bound
#print axioms prime_count
#print axioms simultaneous

end Sparsification
