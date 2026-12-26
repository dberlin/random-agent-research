module

public import Mathlib

@[expose] public section

namespace PrimeLookup

open Finset

variable {f : ℕ → ℤ} {p a q n k : ℕ}

/-- Order `n` integer forward difference at `x`, with step one. -/
abbrev difference (f : ℕ → ℤ) (n x : ℕ) : ℤ := (fwdDiff 1)^[n] f x

private theorem periodic_difference (hf : Function.Periodic f q) (n : ℕ) :
    Function.Periodic (difference f n) q := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    simp only [difference, Function.iterate_succ_apply', fwdDiff]
    rw [Nat.add_right_comm x q 1]
    exact congrArg₂ (· - ·) (ih (x + 1)) (ih x)

/-- The shift by one period fixes every difference. Remove the zeroth and last terms. -/
theorem difference_recurrence (hf : Function.Periodic f q) (hq : 0 < q) (m x : ℕ) :
    difference f (q + m) x = -∑ k ∈ (range q).erase 0,
      (q.choose k : ℤ) * difference f (k + m) x := by
  have h := shift_eq_sum_fwdDiff_iter 1 (difference f m) q x
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, periodic_difference hf m x, sum_range_succ,
    Nat.choose_self, Nat.cast_one, one_mul] at h
  rw [← sum_erase_add _ _ (mem_range.mpr hq)] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply] at h
  simp only [difference, Function.iterate_add_apply]
  unfold difference at h
  linarith

private theorem choose_times_index (hk : k ≤ q) (hq : 0 < q) :
    q.choose k * k = (q - 1).choose (q - k) * q := by
  have h := Nat.choose_mul_succ_eq (q - 1) (q - k)
  rw [Nat.sub_add_cancel hq, Nat.choose_symm hk, Nat.sub_sub_self hk] at h
  exact h.symm

/-- Only the two valuation levels 1 and ≥2 are needed: `φ(q) ≥ q/2`. -/
theorem square_dvd_choose_below (hp : p.Prime) (ha : 0 < a)
    (hk : 0 < k) (hl : k < p ^ (a - 1)) : p ^ 2 ∣ (p ^ a).choose k := by
  have he : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have hlt : k < p ^ a := hl.trans_le (by rw [he]; exact Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨c, hc⟩ := hp.dvd_choose_pow hk.ne' hlt.ne
  have h := choose_times_index hlt.le (pow_pos hp.pos _)
  rw [hc, mul_assoc, he, mul_comm (p ^ (a - 1)) p, mul_left_comm _ p] at h
  have hd : p ^ (a - 1) ∣ c * k := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [h]
    exact mul_dvd_mul_left _ (dvd_mul_left _ _)
  have hpc : p ∣ c := by
    by_contra hn
    have hd' := ((hp.coprime_iff_not_dvd.mpr hn).pow_left (a - 1)).dvd_of_dvd_mul_left hd
    exact (Nat.not_le.mpr hl) (Nat.le_of_dvd hk hd')
  rw [hc, sq]
  exact mul_dvd_mul_left p hpc

private theorem unit_row (hp : p.Prime) (hk : k < p ^ a) :
    ¬p ∣ (p ^ a - 1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    intro h
    have hd := hp.dvd_choose_pow (Nat.succ_ne_zero k) hk.ne
    have he := Nat.choose_succ_succ (p ^ a - 1) k
    rw [Nat.succ_eq_add_one (p ^ a - 1), Nat.sub_add_cancel (pow_pos hp.pos _)] at he
    rw [he] at hd
    exact ih (by omega) ((Nat.dvd_add_left h).mp hd)

/-- The extremal recurrence coefficient is exactly `p` times a unit modulo `p`. -/
theorem pivot_choose (hp : p.Prime) (ha : 0 < a) :
    ∃ u : ℕ, (p ^ a).choose (p ^ (a - 1)) = p * u ∧ ¬p ∣ u := by
  have he : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have hr : 0 < p ^ (a - 1) := pow_pos hp.pos _
  have hl : p ^ (a - 1) ≤ p ^ a := by rw [he]; exact Nat.le_mul_of_pos_right _ hp.pos
  refine ⟨(p ^ a - 1).choose (p ^ a - p ^ (a - 1)), ?_, unit_row hp (by omega)⟩
  apply Nat.eq_of_mul_eq_mul_right hr
  rw [choose_times_index hl (pow_pos hp.pos _), he]
  ring

private theorem power_geometry (hp : p.Prime) (ha : 0 < a) :
    p ^ a = p ^ (a - 1) + (p ^ a).totient ∧ p ^ (a - 1) ≤ (p ^ a).totient := by
  rw [Nat.totient_prime_pow hp ha]
  constructor
  · calc
      p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
      _ = _ := by
        rw [Nat.mul_sub, mul_one]
        have := Nat.le_mul_of_pos_right (p ^ (a - 1)) hp.pos
        omega
  · exact Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)

private theorem step_term (hp : p.Prime) (ha : 0 < a) (x m s : ℕ)
    (ih : ∀ t ≤ s, ∀ j, p ^ a - 1 + t * (p ^ a).totient < j →
      (p : ℤ) ^ (t + 1) ∣ difference f j x)
    (hm : p ^ a - 1 + (s + 1) * (p ^ a).totient < p ^ a + m ∨
      (p ^ a - 1 + (s + 1) * (p ^ a).totient = p ^ a + m ∧ k ≠ p ^ (a - 1)))
    (hk : k ∈ (range (p ^ a)).erase 0) :
    (p : ℤ) ^ (s + 2) ∣ ((p ^ a).choose k : ℤ) * difference f (k + m) x := by
  obtain ⟨hk0, hkq⟩ := mem_erase.mp hk
  have hlt := mem_range.mp hkq
  obtain ⟨he, hφ⟩ := power_geometry hp ha
  rw [Nat.succ_mul] at hm
  by_cases hl : k < p ^ (a - 1)
  · have hd : (p : ℤ) ^ 2 ∣ ((p ^ a).choose k : ℤ) := by
      exact_mod_cast square_dvd_choose_below hp ha (Nat.pos_of_ne_zero hk0) hl
    rw [add_comm s 2, pow_add]
    refine mul_dvd_mul hd ?_
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.succ_mul] at hm
      exact ih s (by omega) _ (by omega)
  · rw [pow_succ]
    rw [mul_comm ((p : ℤ) ^ (s + 1))]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_pow hk0 hlt.ne))
      (ih s le_rfl _ (by omega))

/-- Vanishing above the weighted-degree cutoff for every periodic integer function. -/
theorem difference_dvd (hp : p.Prime) (ha : 0 < a) (hf : Function.Periodic f (p ^ a))
    (s x : ℕ) (hn : p ^ a - 1 + s * (p ^ a).totient < n) :
    (p : ℤ) ^ (s + 1) ∣ difference f n x := by
  induction s using Nat.strong_induction_on generalizing n with
  | ind s ih =>
    have hq := pow_pos hp.pos a
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show p ^ a ≤ n by omega)
    rw [difference_recurrence hf hq, dvd_neg]
    apply Finset.dvd_sum
    intro k hk
    cases s with
    | zero =>
      obtain ⟨hk0, hkq⟩ := mem_erase.mp hk
      rw [pow_one]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
        (hp.dvd_choose_pow hk0 (mem_range.mp hkq).ne)) _
    | succ s =>
      exact step_term hp ha x m s (fun t ht j => ih t (by omega) (n := j)) (.inl hn) hk

/-- At the cutoff only the `k = q/p` summand survives, even for general `f`. -/
theorem difference_boundary (hp : p.Prime) (ha : 0 < a) (hf : Function.Periodic f (p ^ a))
    (s x : ℕ) : difference f (p ^ a - 1 + s * (p ^ a).totient) x ≡
      (-((p ^ a).choose (p ^ (a - 1)) : ℤ)) ^ s * difference f (p ^ a - 1) x
        [ZMOD (p : ℤ) ^ (s + 1)] := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨he, hφ⟩ := power_geometry hp ha
    have hr := pow_pos hp.pos (a - 1)
    have hq := pow_pos hp.pos a
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show p ^ a ≤
        p ^ a - 1 + (s + 1) * (p ^ a).totient by rw [Nat.succ_mul]; omega)
    have hidx : p ^ (a - 1) + m = p ^ a - 1 + s * (p ^ a).totient := by
      rw [Nat.succ_mul] at hm
      omega
    let g (k : ℕ) := ((p ^ a).choose k : ℤ) * difference f (k + m) x
    have hs : (p : ℤ) ^ (s + 2) ∣ ∑ k ∈ ((range (p ^ a)).erase 0).erase (p ^ (a - 1)), g k := by
      apply Finset.dvd_sum
      intro k hk
      obtain ⟨hne, hmem⟩ := mem_erase.mp hk
      exact step_term hp ha x m s (fun t _ _ hn => difference_dvd hp ha hf t x hn)
        (.inr ⟨hm, hne⟩) hmem
    have hmem : p ^ (a - 1) ∈ (range (p ^ a)).erase 0 :=
      mem_erase.mpr ⟨hr.ne', mem_range.mpr (by omega)⟩
    rw [hm, difference_recurrence hf hq, ← sum_erase_add _ g hmem]
    apply Int.ModEq.trans (b := -g (p ^ (a - 1)))
    · rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_left_comm, neg_add_cancel, add_zero]
      exact hs
    · unfold g
      rw [hidx, ← neg_mul, pow_succ' _ s, mul_assoc]
      apply Int.ModEq.of_dvd _ (Int.ModEq.mul_left' ih)
      rw [pow_succ' (p : ℤ) (s + 1)]
      exact mul_dvd_mul (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr
        (hp.dvd_choose_pow hr.ne' (by omega)))) (dvd_refl _)

/-- The gate testing the final residue in one period. -/
def lastResidue (q x : ℕ) : ℤ := if x % q = q - 1 then 1 else 0

theorem lastResidue_periodic (q : ℕ) : Function.Periodic (lastResidue q) q := by
  intro x
  simp [lastResidue]

theorem lastResidue_boundary (hp : p.Prime) (ha : 0 < a) (s : ℕ) :
    difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 ≡
      (-((p ^ a).choose (p ^ (a - 1)) : ℤ)) ^ s [ZMOD (p : ℤ) ^ (s + 1)] := by
  have base : difference (lastResidue (p ^ a)) (p ^ a - 1) 0 = 1 := by
    have hq := pow_pos hp.pos a
    rw [difference, fwdDiff_iter_eq_sum_shift, sum_eq_single_of_mem (p ^ a - 1)
      (mem_range.mpr (by omega))]
    · simp [lastResidue, Nat.mod_eq_of_lt (show p ^ a - 1 < p ^ a by omega)]
    · intro k hk hne
      have hlt := mem_range.mp hk
      simp [lastResidue, Nat.mod_eq_of_lt (show k < p ^ a by omega), hne]
  simpa only [base, mul_one] using difference_boundary hp ha (lastResidue_periodic _) s 0

/-- A normalized boundary coefficient for the conjunction construction. -/
theorem lastResidue_unit (hp : p.Prime) (ha : 0 < a) (s : ℕ) :
    ∃ u : ℤ, ¬(p : ℤ) ∣ u ∧
      difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 ≡
        (p : ℤ) ^ s * u [ZMOD (p : ℤ) ^ (s + 1)] := by
  obtain ⟨c, hc, hpc⟩ := pivot_choose hp ha
  refine ⟨(-(c : ℤ)) ^ s, ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpc (Int.natCast_dvd_natCast.mp (dvd_neg.mp (hprime.dvd_of_dvd_pow h)))
  · have h := lastResidue_boundary hp ha s
    rw [hc, Nat.cast_mul, ← mul_neg, mul_pow] at h
    exact h

end PrimeLookup
