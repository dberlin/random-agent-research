module
public import GoodPrimeCount
public import LiftedTrace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-! A uniformly shifted grid has small mean absolute digit transform once
its unshifted second moment is small. The exceptional primes are independent
of the shift. -/
@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset Real
open scoped ComplexConjugate
variable {m q : ℕ}

private theorem grid_mod (hq : 0 < q) (a b : ℕ) :
    (∑ j ∈ range q, phase (a * ((j:ℝ)/q)) * star (phase (b * ((j:ℝ)/q)))) =
      if a % q = b % q then (q : ℂ) else 0 := by
  have hle : b ≤ a + b*q := by nlinarith
  have eq (j : ℕ) : phase (a * ((j:ℝ)/q)) * star (phase (b * ((j:ℝ)/q))) =
      phase (((a+b*q-b : ℕ) : ℝ) * ((j:ℝ)/q)) := by
    rw [← phase_sub, Nat.cast_sub hle]
    push_cast
    rw [show ((a:ℝ)+b*q-b)*(j/q) = (a*((j:ℝ)/q)-b*((j:ℝ)/q)) +
      ((b*j:ℕ):ℝ) by push_cast; field_simp; ring, phase_add, phase_nat, mul_one]
  have hiff : q ∣ a+b*q-b ↔ a % q = b % q := by
    rw [← Nat.modEq_iff_dvd' hle]
    change b % q = (a+b*q) % q ↔ _
    rw [Nat.add_mul_mod_self_right, eq_comm]
  simp only [eq, ortho hq, hiff]

private theorem shifted (hq : 0 < q) (a b : ℕ) (v : ℚ) :
    ‖∑ k ∈ range q, phase (a * (((k:ℚ)/q+v:ℚ):ℝ)) *
        conj (phase (b * (((k:ℚ)/q+v:ℚ):ℝ)))‖ =
      (if a % q = b % q then (1:ℝ) else 0) * q := by
  have eq (k : ℕ) : phase (a * (((k:ℚ)/q+v:ℚ):ℝ)) * conj (phase (b * (((k:ℚ)/q+v:ℚ):ℝ))) =
      (phase (a * ((k:ℝ)/q)) * star (phase (b * ((k:ℝ)/q)))) * phase ((a-b:ℝ)*v) := by
    push_cast
    rw [show ∀ z : ℂ, conj z = star z from fun _ => rfl, ← phase_sub, ← phase_sub, ← phase_add]
    congr 1; ring
  simp only [eq, ← sum_mul, grid_mod hq, norm_mul, norm_phase, mul_one]
  split <;> simp

private theorem shifted_energy {ι : Type} [Fintype ι] (f : ι → ℕ) (hq : 0 < q) (v : ℚ) :
    ∑ k ∈ range q, ‖∑ u, phase (f u * (((k:ℚ)/q+v:ℚ):ℝ))‖^2 ≤
      ((∑ u, ∑ z, if f u % q = f z % q then 1 else 0 : ℕ) : ℝ) * q := by
  let t k u := phase (f u * (((k:ℚ)/q+v:ℚ):ℝ))
  let T (k : ℕ) := ∑ u, t k u
  have ex : ((∑ k ∈ range q, ‖T k‖^2 : ℝ) : ℂ) =
      ∑ u, ∑ z, ∑ k ∈ range q, t k u * conj (t k z) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    unfold T
    simp only [map_sum,Finset.sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  change (∑ k ∈ range q, ‖T k‖^2) ≤ _
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ ∑ k ∈ range q, ‖T k‖^2),
    ← Complex.norm_real,ex]
  push_cast
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  exact (shifted hq (f u) (f z) v).le

private theorem grid_mean (E : Finset (Fin m)) (hq : 0 < q) (v : ℚ)
    (h : (∑ u, ∑ z, if bitSum E u % q = bitSum E z % q then 1 else 0) ≤ 2 * Fintype.card (Bits E)) :
    ∑ k ∈ range q, digitCos E ((k:ℚ)/q+v) ≤ q * exp ((1-(E.card:ℝ)/2)*log 2) := by
  let x (k : ℕ) := digitCos E ((k:ℚ)/q+v)
  have base : Fintype.card (Bits E) = 2^E.card := by simp [Bits]
  have moment := shifted_energy (bitSum E) hq v
  simp only [bitSum_norm, mul_pow, ← mul_sum] at moment
  rw [base] at h
  have card : ((∑ u, ∑ z, if bitSum E u % q = bitSum E z % q then 1 else 0 : ℕ):ℝ) ≤
      2 * (2:ℝ)^E.card := by exact_mod_cast h
  have eng : (2:ℝ)^E.card * (∑ k ∈ range q, x k ^ 2) ≤ 2 * q := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^E.card)
    rw [← mul_assoc, ← sq]
    exact moment.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans (by ring_nf; exact le_rfl))
  have cs := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ)) x
  simp only [one_mul, one_pow, sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  have simplify : (2:ℝ)^E.card * exp ((1-(E.card:ℝ)/2)*log 2)^2 = 4 := by
    rw [← exp_log (by positivity : 0 < (2:ℝ)^E.card),log_pow, ← exp_nat_mul, ← exp_add]
    push_cast
    rw [show (E.card:ℝ)*log 2 + 2*((1-E.card/2)*log 2) = (2:ℕ)*log 2 by push_cast; ring,
      exp_nat_mul,exp_log (by norm_num)]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^E.card)
  calc
    _ ≤ (q:ℝ) * (2^E.card * (∑ k ∈ range q, x k ^ 2)) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left cs (by positivity)
    _ ≤ (q:ℝ) * (2 * q) := mul_le_mul_of_nonneg_left eng (by positivity)
    _ ≤ (2:ℝ)^E.card * (q * exp ((1-(E.card:ℝ)/2)*log 2))^2 := by
      rw [mul_pow,mul_left_comm ((2:ℝ)^E.card),simplify]; nlinarith [sq_nonneg (q:ℝ)]

theorem good_primes {m d : ℕ} (A B : Finset (Fin m)) (hab : A.card ≤ B.card) (_hd : 21 ≤ d) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*2^B.card*m ∧ ∀ q ∈ bin d, q ∉ bad →
      ∀ E : Finset (Fin m), E = A ∨ E = B → ∀ v : ℚ,
      (∑ k ∈ range q, digitCos E ((k:ℚ)/q+v)) ≤ q * exp ((1-(E.card:ℝ)/2)*log 2) := by
  obtain ⟨S,hs,ha⟩ := typical_collisions d (bitSum A) (bitSum_inj A) (fun u => bitSum_lt u)
  obtain ⟨T,ht,hb⟩ := typical_collisions d (bitSum B) (bitSum_inj B) (fun u => bitSum_lt u)
  refine ⟨S ∪ T,?_,?_⟩
  · simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hs ht
    have h := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
    have := card_union_le S T
    rw [mul_assoc]
    omega
  intro q hq hn E eq v
  have pos := (show Nat.Prime q from (mem_filter.mp hq).2).pos
  rcases eq with rfl | rfl
  · exact grid_mean _ pos v (ha q (fun h => hn (mem_union_left _ h)) hq)
  · exact grid_mean _ pos v (hb q (fun h => hn (mem_union_right _ h)) hq)

#print axioms good_primes
end GrowingBudget.FreqModel
