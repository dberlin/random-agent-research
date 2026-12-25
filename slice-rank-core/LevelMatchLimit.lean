module

public import LevelMatch
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Filter Topology

variable {r L : ℕ} {α : ℝ}

def polynomial (r L : ℕ) (x : ℝ) := ∑ j ∈ Icc 1 (min r L),
  (r.choose j : ℝ) * (L-1).choose (j-1) * x^(r-j)

def coefficient (r L : ℕ) (α : ℝ) := ((r : ℝ)/(L+r*α))^r * polynomial r L α

def zeroSize (α : ℝ) (n : ℕ) := ⌊α*n⌋₊

theorem mark_polynomial (r L v n : ℕ) (hn : 0 < n) :
    (#(marks r v n L) : ℝ) = (n : ℝ)^r * polynomial r L ((v : ℝ)/n) := by
  rw [mark_count, polynomial, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  have hjr := (le_min_iff.mp (mem_Icc.mp hj).2).1
  have eq : (n : ℝ)^r = (n : ℝ)^j * (n : ℝ)^(r-j) := by
    rw [← pow_add, Nat.add_sub_of_le hjr]
  rw [eq,div_pow]
  push_cast
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem core_scale (r L : ℕ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => ((budget r (zeroSize α n) n L + 1 : ℕ) : ℝ) / n)
      atTop (𝓝 (L+r*α : ℝ)) := by
  have hzero : Tendsto (fun n : ℕ => (zeroSize α n : ℝ)/n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα.le).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (L : ℝ))).add
    ((hzero.sub hi).const_mul (r : ℝ))).add hi
  rw [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_mul_atTop α hα).eventually
    (eventually_ge_atTop 1)] with n hn hv
  change 1 ≤ zeroSize α n at hv
  simp only [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hv,Nat.cast_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Normalizing by the exact core price (before any tensor gadget cost)
gives precisely the coefficient in the level construction. -/
theorem core_limit (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (#(marks r (zeroSize α n) n L) : ℝ) /
      (((budget r (zeroSize α n) n L + 1 : ℕ) : ℝ)/r)^r) atTop (𝓝 (coefficient r L α)) := by
  have hzero : Tendsto (fun n : ℕ => (zeroSize α n : ℝ)/n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα.le).comp tendsto_natCast_atTop_atTop
  have hpoly : Tendsto (fun n : ℕ => polynomial r L ((zeroSize α n : ℝ)/n)) atTop
      (𝓝 (polynomial r L α)) := by
    unfold polynomial
    exact tendsto_finsetSum _ fun j _ => (hzero.pow (r-j)).const_mul _
  have hden : (L : ℝ)+r*α ≠ 0 := by positivity
  apply (((tendsto_const_nhds (x := (r : ℝ))).div (core_scale r L hα) hden).pow r |>.mul hpoly).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mark_polynomial _ _ _ _ hn]
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq : ((budget r (zeroSize α n) n L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply,div_div_eq_mul_div,div_pow,mul_pow]
  field_simp

#check core_scale
#print axioms core_scale
#check core_limit
#print axioms core_limit
end SliceCore.LevelMatch
