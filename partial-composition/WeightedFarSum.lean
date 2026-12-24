module

public import WeightedGrowth
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

/-- Summing over arbitrary far scales costs at most sixteen times the cap. -/
theorem far_sum {N : ℕ} {v : Fin N → ℝ} {B : ℝ} (pos : ∀ i, 0 ≤ v i)
    (cap : ∀ i, v i ≤ B) (hb : 0 ≤ B) (S : Finset (Fin (N+1)))
    (bound : ∀ k ∈ S, gauge v (2^k.val) ≤ B * (↑(2^k.val : ℕ) : ℝ)) :
    ∑ k ∈ S, gauge v (2^k.val) / (↑(2^k.val : ℕ) : ℝ) ≤ 16*B := by
  obtain h | h := S.eq_empty_or_nonempty
  · rw [h, sum_empty]; positivity
  let a := S.min' h
  let d (k : Fin (N+1)) := k.val - a.val
  have lo (k) (hk : k ∈ S) : a.val ≤ k.val := S.min'_le k hk
  have decay (k) (hk : k ∈ S) :
      √((↑(2^a.val : ℕ) : ℝ) / ↑(2^k.val : ℕ)) ≤ (3/4 : ℝ) ^ d k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have split : k.val = a.val + d k := (Nat.add_sub_of_le (lo k hk)).symm
    push_cast
    rw [split, pow_add, ← div_div, div_self (by positivity : (2 : ℝ)^a.val ≠ 0),
      ← one_pow (d k) (M := ℝ), ← div_pow, pow_right_comm (3/4 : ℝ)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have inj : Set.InjOn d S := by
    intro i hi j hj eq
    have := lo i hi
    have := lo j hj
    apply Fin.ext; unfold d at eq; omega
  have sub : S.image d ⊆ range (N+1) := by
    intro n hn
    obtain ⟨k, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt k.isLt)
  have geom : ∑ j ∈ range (N+1), (3/4 : ℝ)^j ≤ 4 := by
    have aux := geom_sum_mul_neg (3/4 : ℝ) (N+1)
    linarith [show 0 ≤ (3/4 : ℝ)^(N+1) by positivity]
  calc
    _ ≤ ∑ k ∈ S, 4 * B * (3/4 : ℝ)^d k := by
      refine sum_le_sum fun k hk => ?_
      exact (gauge_far_le pos cap hb (by positivity) (by positivity) (bound a (S.min'_mem h))).trans
        (mul_le_mul_of_nonneg_left (decay k hk) (by positivity))
    _ = 4 * B * ∑ j ∈ S.image d, (3/4 : ℝ)^j := by rw [sum_image inj, mul_sum]
    _ ≤ 4 * B * 4 := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans geom) (by positivity)
    _ = 16 * B := by ring

#check far_sum
#print axioms far_sum
end PartialComposition.Weighted
