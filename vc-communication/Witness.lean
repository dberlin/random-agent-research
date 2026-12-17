module

public import Area
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace VC
open Finset
noncomputable section
variable {X Y : Type} [Fintype Y]

structure Signs (f : X → Y → ℝ) : Prop where
  unit : ∀ x y, |f x y| = 1
  orth : ∀ x z, x ≠ z → ∑ y, f x y * f z y = 0

theorem energy {f : X → Y → ℝ} (s : Signs f) (A : Finset X) :
    (∑ y, (∑ x ∈ A, f x y) ^ 2) = (A.card : ℝ) * Fintype.card Y := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g := fun _ => (Fintype.card Y : ℝ)) ?_) (by simp)
  intro x hx
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · have eq (y : Y) : f x y * f x y = 1 := by
      rw [← sq, ← sq_abs, s.unit]; norm_num
    simp [eq]
  · intro z _ hzx; exact s.orth z x hzx

theorem energy_bound {f : X → Y → ℝ} {q L : ℝ} (hl : 0 ≤ L)
    (e : ∀ A : Finset X, (∑ y, (∑ x ∈ A, f x y) ^ 2) ≤ L^2 * ((A.card : ℝ)^q)^2) :
    Bound f q L := by
  intro A B
  apply le_of_sq_le_sq _ (by unfold cost; positivity)
  unfold rect cost
  rw [sq_abs, sum_comm]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun y => ∑ x ∈ A, f x y)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans ?_
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (f := fun y => (∑ x ∈ A, f x y) ^ 2) (fun _ _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (le.trans (e A)) (Nat.cast_nonneg B.card)).trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; ring

theorem signs_bound {f : X → Y → ℝ} (s : Signs f) {q : ℝ} (hq : 1/2 ≤ q) :
    Bound f q (Real.sqrt (Fintype.card Y)) := by
  apply energy_bound (Real.sqrt_nonneg _)
  intro A
  rw [energy s, Real.sq_sqrt (by positivity), mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : A.card = 0
  · rw [h, Nat.cast_zero]; positivity
  have ha : (1:ℝ) ≤ A.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have e := pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le ha hq) 2
  rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)] at e

variable {U V : Type} [Fintype V]

def tensor (n : ℕ) (f : U → V → ℝ) (x : Fin n → U) (y : Fin n → V) : ℝ :=
  ∏ i, f (x i) (y i)

theorem tensor_signs (n : ℕ) {f : U → V → ℝ} (s : Signs f) : Signs (tensor n f) := by
  constructor
  · intro x y; simp [tensor, Finset.abs_prod, s.unit]
  · intro x z hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    simp only [tensor, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i y => f (x i) y * f (z i) y)]
    exact prod_eq_zero (mem_univ i) (s.orth _ _ hi)

def phase (b : Bool) : ℝ := if b then -1 else 1

def ip (n : ℕ) := tensor n (fun a b : Bool => phase (a && b))

theorem ip_signs (n : ℕ) : Signs (ip n) := by
  apply tensor_signs
  constructor
  · intro x y; cases x <;> cases y <;> norm_num [phase]
  · intro x z h; cases x <;> cases z <;> first | contradiction | norm_num [Fintype.sum_bool, phase]


end
end VC
