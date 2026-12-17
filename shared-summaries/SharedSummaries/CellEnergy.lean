module
public import SharedSummaries.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Primorial

/-! Counting residue collisions for the ternary digit polynomial. -/
@[expose] public section
namespace SharedSummaries.Cell
open Finset
noncomputable section

private theorem collision_lt {b a d : ℕ} (hb : 21 ≤ b) (had : a < d) (hd : d < 4^b) :
    ((primes b).filter fun p => a % p = d % p).card ≤ 2 := by
  let s := (primes b).filter fun p => a % p = d % p
  have sub : s ⊆ (d-a).primeFactors := by
    intro p hp
    obtain ⟨h, he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2, (Nat.modEq_iff_dvd' had.le).mp he, by omega⟩
  by_contra! h
  have bad : 4^b ≤ d-a := calc
    4^b = (2:ℕ)^(2*b) := by rw [pow_mul]; norm_num
    _ ≤ 2^((b-1)*s.card) := by
      apply Nat.pow_le_pow_right (by decide)
      have : 3 ≤ s.card := h
      exact le_trans (show 2*b ≤ (b-1)*3 by omega) (Nat.mul_le_mul_left _ this)
    _ = ∏ _p ∈ s, (2:ℕ)^(b-1) := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp =>
      (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    _ ≤ d-a := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ sub).trans
      (Nat.prod_primeFactors_dvd _))
  omega

private theorem count {b a d : ℕ} (hb : 21 ≤ b) (ha : a < 4^b) (hd : d < 4^b) (h : a ≠ d) :
    ((primes b).filter fun p => a % p = d % p).card ≤ 2 := by
  rcases lt_or_gt_of_ne h with e|e
  · exact collision_lt hb e hd
  · simp_rw [eq_comm (a := a % _)]
    exact collision_lt hb e ha

variable {V : Type} [Fintype V]

def poly (E : ℝ → ℂ) (q : V → ℕ) (w : V → ℝ) (t : ℝ) : ℂ := ∑ i, w i * E (q i * t)

private theorem residue (E : ℝ → ℂ) (q : V → ℕ) (w : V → ℝ) (p : ℕ)
    (ho : ∀ a d : ℕ, (∑ j ∈ range p, E (a * ((j:ℝ)/p)) * star (E (d * ((j:ℝ)/p)))) =
      if a % p = d % p then (p : ℂ) else 0) :
    (∑ j ∈ range p, ‖poly E q w ((j:ℝ)/p)‖^2) =
      ∑ i, ∑ k, if q i % p = q k % p then (p:ℝ) * (w i * w k) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, apply_ite (Complex.ofReal), Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [poly, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  convert congrArg (fun z : ℂ => z * (w i * (w k : ℂ))) (ho (q k) (q i)) using 1
  · rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    change _ * (_ * star _) = _
    ring
  · simp only [eq_comm (a := q i % p)]; split <;> simp

theorem energy {b : ℕ} (hb : 21 ≤ b) (E : ℝ → ℂ)
    (ho : ∀ {p : ℕ}, 0 < p → ∀ a d : ℕ,
      (∑ j ∈ range p, E (a * ((j:ℝ)/p)) * star (E (d * ((j:ℝ)/p)))) =
      if a % p = d % p then (p : ℂ) else 0)
    (q : V → ℕ) (hq : Function.Injective q) (hr : ∀ i, q i < 4^b) (w : V → ℝ) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖poly E q w ((j:ℝ)/p)‖^2) ≤
      (2:ℝ)^b * (2^b * (∑ i, w i ^ 2) + 2 * (∑ i, |w i|)^2) := by
  classical
  have ub : ∀ p ∈ primes b, (p:ℝ) ≤ 2^b := fun p h => by
    exact_mod_cast (mem_Ico.mp (mem_filter.mp h).1).2.le
  have card : ((primes b).card:ℝ) ≤ 2^b := by
    have h : primes b ⊆ range (2^b) := fun p hp =>
      mem_range.mpr (mem_Ico.mp (mem_filter.mp hp).1).2
    exact_mod_cast (card_le_card h).trans_eq (card_range _)
  calc
    _ ≤ ∑ p ∈ primes b, ∑ i, ∑ k, if q i % p = q k % p then (p:ℝ) * (w i * w k) else 0 := by
      refine sum_le_sum fun p hp => ?_
      rw [← residue E q w p (ho (mem_filter.mp hp).2.pos)]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ i, ∑ k, (2:ℝ)^b * ((if i = k then 2^b * w i^2 else 0) + 2 * (|w i| * |w k|)) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter]
      let s := (primes b).filter fun p => q i % p = q k % p
      calc
        _ ≤ ∑ _p ∈ s, (2:ℝ)^b * (|w i| * |w k|) := by
          refine sum_le_sum fun p hp => ?_
          rw [← abs_mul]
          exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg p)).trans
            (mul_le_mul_of_nonneg_right (ub p (mem_filter.mp hp).1) (abs_nonneg _))
        _ = (2:ℝ)^b * ((s.card:ℝ) * (|w i| * |w k|)) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          split
          · subst k
            have c : (s.card:ℝ) ≤ 2^b := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans card
            rw [← sq, sq_abs]
            exact (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
          · rename_i h
            have c : (s.card:ℝ) ≤ 2 := by exact_mod_cast count hb (hr i) (hr k) (hq.ne h)
            rw [zero_add]
            exact mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, sq (∑ i, |w i|)]

end
end SharedSummaries.Cell
