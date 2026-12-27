module

public import Mathlib

/-! # Theorem 6: the nonconstant coefficient count and its real interpolation -/

@[expose] public section
namespace SelectiveLookup.Thm6
open Finset Filter

/-- Number of nonconstant squarefree monomials of degree at most `k`. -/
def coeffCount (k z : ℕ) : ℕ := ∑ j ∈ range k, z.choose (j + 1)

theorem coeffCount_step (k z : ℕ) :
    coeffCount k (z + 1) = coeffCount k z + ∑ j ∈ range k, z.choose j := by
  simp only [coeffCount, Nat.choose_succ_succ, sum_add_distrib]
  exact add_comm _ _

theorem coeffCount_mono (k : ℕ) : Monotone (coeffCount k) := by
  apply monotone_nat_of_le_succ
  intro z
  rw [coeffCount_step]
  omega

theorem coeffCount_jump {k : ℕ} (hk : 2 ≤ k) (z : ℕ) :
    coeffCount k z + (1 + z) ≤ coeffCount k (z + 1) := by
  rw [coeffCount_step]
  apply Nat.add_le_add_left
  have h := sum_le_sum_of_subset (f := z.choose) (range_mono hk)
  simpa [sum_range_succ] using h

theorem coeffCount_reached {k : ℕ} (hk : 0 < k) (M : ℕ) : ∃ z, M ≤ coeffCount k z := by
  refine ⟨M, ?_⟩
  simpa [coeffCount] using (single_le_sum (f := fun j => M.choose (j + 1)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hk))

/-- The first crossing, with value zero by convention at degree zero. -/
noncomputable def a₀ (k M : ℕ) : ℕ := if h : 0 < k then Nat.find (coeffCount_reached h M) else 0

theorem a₀_le_iff {k M z : ℕ} (hk : 0 < k) : a₀ k M ≤ z ↔ M ≤ coeffCount k z := by
  simp only [a₀, hk, ↓reduceDIte]
  exact ⟨fun h => (Nat.find_spec (coeffCount_reached hk M)).trans (coeffCount_mono k h),
    Nat.find_min' (coeffCount_reached hk M)⟩

theorem a₀_two (M : ℕ) : a₀ 2 M = ⌈(Real.sqrt (1 + 8 * M) - 1) / 2⌉₊ := by
  apply eq_of_forall_ge_iff
  intro z
  rw [a₀_le_iff (by decide), Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    sub_le_iff_le_add, Real.sqrt_le_iff]
  have h : 2 * coeffCount 2 z = z * (z + 1) := by
    simp [coeffCount, sum_range_succ, Nat.choose_two_right]
    have he := Nat.even_mul_pred_self z
    have e := Nat.mul_div_cancel' he.two_dvd
    cases z with
    | zero => simp
    | succ z => simp only [Nat.succ_sub_one] at *; nlinarith
  have hr : 2 * (coeffCount 2 z : ℝ) = z * ((z : ℝ) + 1) := by exact_mod_cast h
  rw [← Nat.cast_le (α := ℝ)]
  constructor
  · intro hM
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨_, hM⟩
    nlinarith

noncomputable def falling (n : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range n, (x - j)

noncomputable def realCount (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, falling (j + 1) x / (j + 1).factorial

theorem realCount_nat (k z : ℕ) : realCount k z = coeffCount k z := by
  have e (n : ℕ) : falling n z = (z.descFactorial n : ℝ) := by
    induction n with
    | zero => simp [falling]
    | succ n ih =>
      rw [falling, prod_range_succ, ← falling, ih, Nat.descFactorial_succ]
      by_cases h : n ≤ z
      · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
  rw [realCount, coeffCount, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [e, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hp : 0 < ((j + 1).factorial : ℝ) := by positivity
  field_simp

theorem realCount_strict {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (realCount k) (Set.Ici (k : ℝ)) := by
  intro x hx y _ hxy
  change (k : ℝ) ≤ x at hx
  refine sum_lt_sum (fun j hj => ?_) ⟨0, mem_range.mpr hk, ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    unfold falling
    refine prod_le_prod₀ ?_ (fun i _ => sub_le_sub hxy.le le_rfl)
    intro i hi
    apply sub_nonneg.mpr
    exact le_trans (by exact_mod_cast (show i ≤ k from by
      have := mem_range.mp hi; have := mem_range.mp hj; omega)) hx
  · simpa [falling] using hxy

/-- On the increasing branch, the real crossing lies in `(a₀-1,a₀]`. -/
theorem realCount_crossing {k M : ℕ} (hk : 0 < k) (h : k < a₀ k M) :
    ∃ r : ℝ, ((a₀ k M - 1 : ℕ) : ℝ) < r ∧ r ≤ a₀ k M ∧ realCount k r = M ∧
      ∀ y : ℝ, k ≤ y → realCount k y = M → y = r := by
  have lo : realCount k (a₀ k M - 1 : ℕ) < M := by
    rw [realCount_nat, Nat.cast_lt, ← not_le, ← a₀_le_iff hk]; omega
  have hi : (M : ℝ) ≤ realCount k (a₀ k M) := by
    rw [realCount_nat, Nat.cast_le, ← a₀_le_iff hk]
  have hc : Continuous (realCount k) := by unfold realCount falling; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (f := realCount k)
    (show ((a₀ k M - 1 : ℕ) : ℝ) ≤ a₀ k M by exact_mod_cast Nat.sub_le _ _)
    hc.continuousOn (show (M : ℝ) ∈ Set.Icc _ _ from ⟨lo.le, hi⟩)
  have hl := hr.1.lt_of_ne (fun e => lo.ne ((congrArg (realCount k) e).trans he))
  refine ⟨r, hl, hr.2, he, fun y hy ey => (realCount_strict hk).injOn hy ?_ (ey.trans he.symm)⟩
  exact le_trans (by exact_mod_cast (show k ≤ a₀ k M - 1 by omega)) hr.1

#print axioms a₀_le_iff
#print axioms a₀_two
#print axioms realCount_crossing
end SelectiveLookup.Thm6
