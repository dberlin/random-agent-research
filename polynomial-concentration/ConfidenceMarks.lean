module

public import ConfidenceSlice

@[expose] public section
noncomputable section
namespace Confidence
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

/-- Charge for retaining `i` exactly once; all remaining inclusions still
    have their independent law. This identity includes p = 0 and p = 1. -/
theorem force_site {V : Finset I} {i : I} (hi : i ∈ V) (p : ℝ) (f : Finset I → ℝ) :
    splitAvg V p (fun H => if i ∈ H then f H else 0) =
      p * splitAvg V p (fun H => f (insert i H)) := by
  have z : splitAvg (V.erase i) p (fun H => if i ∈ H then f H else 0) = 0 := by
    apply sum_eq_zero
    intro H hH
    simp only [ite_eq_right (notMem_mono (mem_powerset.mp hH) (notMem_erase i V)), mul_zero]
  rw [← insert_erase hi, split_insert (notMem_erase i V), split_insert (notMem_erase i V)]
  simp only [z, mem_insert_self, ite_true, insert_idem]
  ring

variable [Fintype I] {P : Cube I → ℝ} {d : ℕ} {p s : ℝ}

open scoped Classical in
def rejected (P : Cube I → ℝ) (zero : Bool) (s : ℝ) (A H : Finset I) (x : Cube I) : ℝ :=
  if CloseToSimple P zero s A H x then 0 else 1

/-- All retained inputs of this gate are marked together, precisely when
    neither a constant nor a signed literal attains the prescribed error. -/
def marked (P : Cube I → ℝ) (zero : Bool) (s : ℝ) (A H : Finset I) (x : Cube I) :=
  ((A ∩ H).card : ℝ) * rejected P zero s A H x

/-- Probability that one specified gate input is marked. -/
theorem site_marked (hp : Poly univ d P) (hd : 1 ≤ d) (zero : Bool)
    (h : 0 ≤ p) (h' : p ≤ 1) (hs : 1 ≤ s) {A : Finset I} {i : I} (hi : i ∈ A) :
    splitAvg univ p (fun H => 𝔼 x, if i ∈ H then rejected P zero s A H x else 0) ≤
      1920 * factor 192 32 * (d : ℝ)^2 * p * Real.sqrt (p*s) := by
  let miss (b : Bool) (H : Finset I) (x : Cube I) :=
    if Real.exp (-2*s) < error (pinBit P i b) zero H x then (1 : ℝ) else 0
  have bound (b : Bool) : splitAvg univ p (fun H => 𝔼 x, miss b H x) ≤
      960 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (p*s) :=
    high_confidence (hp.overwrite (fun _ => b) (univ.erase i)) hd zero h h' hs
  have point (H : Finset I) (x : Cube I) : rejected P zero s A (insert i H) x ≤
      miss false H x + miss true H x := by
    unfold rejected miss
    split
    · split_ifs <;> norm_num
    · rename_i hn
      split
      · split <;> norm_num
      · rename_i hf
        split
        · norm_num
        · rename_i ht
          exact (hn (glue hi (not_lt.mp hf) (not_lt.mp ht))).elim
  have he (H : Finset I) : (𝔼 x, if i ∈ H then rejected P zero s A H x else 0) =
      if i ∈ H then (𝔼 x, rejected P zero s A H x) else 0 := by
    by_cases hm : i ∈ H <;> simp [hm]
  simp_rw [he]
  rw [force_site (mem_univ i)]
  have hu := split_mono h h' (H := univ) fun H _ =>
    expect_le_expect (s := univ) fun x _ => point H x
  simp only [expect_add_distrib, split_add] at hu
  exact (mul_le_mul_of_nonneg_left (hu.trans (add_le_add (bound false) (bound true))) h).trans_eq
    (by ring)

/-- Paper, high-confidence gate marking. For b = |A| inputs the bound is
    O(b d² √s p^(3/2)). No assumptions on inputs outside A are necessary. -/
theorem expected_marked (hp : Poly univ d P) (hd : 1 ≤ d) (zero : Bool)
    (h : 0 ≤ p) (h' : p ≤ 1) (hs : 1 ≤ s) (A : Finset I) :
    splitAvg univ p (fun H => 𝔼 x, marked P zero s A H x) ≤
      1920 * factor 192 32 * A.card * (d : ℝ)^2 * Real.sqrt s * p * Real.sqrt p := by
  have expand (H : Finset I) (x : Cube I) : marked P zero s A H x =
      ∑ i ∈ A, if i ∈ H then rejected P zero s A H x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, marked]
  have hu := sum_le_sum (s := A) fun i hi => site_marked hp hd zero h h' hs hi
  rw [sum_const, nsmul_eq_mul, Real.sqrt_mul h] at hu
  simp only [expand, expect_sum_comm, splitAvg, mul_sum]
  rw [sum_comm]
  exact hu.trans_eq (by ring)

end Confidence
