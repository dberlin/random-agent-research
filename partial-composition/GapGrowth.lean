module

public import GapBuckets
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
variable {m k : ℕ}

/-- A single inner block at the accuracy forced by the central layers. -/
theorem gap_precision (hm : 1 ≤ m) (hk : 1 ≤ k) :
    min k (Nat.log 2 m + 1) ≤ 16 * udeg (ordinary (Fin k)) (gapOr k) (1/(6*m)) := by
  let d := udeg (ordinary (Fin k)) (gapOr k) (1/(6*m))
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have small : (1:ℝ)/(6*m) < 1 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    linarith
  have hd : 0 < d := udeg_pos (gapOr_nonconstant hk) (by positivity) small
  change _ ≤ 16*d
  by_cases h : 8*d ≤ k
  · obtain ⟨p,hp,good⟩ := udeg_spec (ordinary (Fin k)) (gapOr k) (show (0:ℝ) ≤ 1/(6*m) by positivity)
    have bound := GapFace.obstruction hd h hp good
    have gt : (1:ℝ) < 3^(8*d) * (1/(6*m)) := by linarith only [bound,small]
    rw [mul_one_div,one_lt_div (by positivity)] at gt
    have h3 : m < 3^(8*d) := by exact_mod_cast (show (m:ℝ) < 3^(8*d) by linarith only [pos,gt])
    have h4 : m < 2^(16*d) := by
      rw [show 16*d = 2*(8*d) by omega,pow_mul]
      exact h3.trans_le (Nat.pow_le_pow_left (by decide) _)
    have := Nat.log_lt_of_lt_pow (by omega : m ≠ 0) h4
    omega
  · omega

/-- Proposition 15, lower bound. Together with `slice_gap_upper` this
    gives the sharp order for k≥16. The lower bound also holds below it. -/
theorem slice_gap_lower (hm : 1 ≤ m) (hk : 1 ≤ k) :
    min k (Nat.log 2 m + 1) ≤ 48 * udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3) := by
  have h := (slice_composition hm (gapOr k)).2.2
  rw [show 48 = 16*3 from rfl,mul_assoc]
  exact (gap_precision hm hk).trans (Nat.mul_le_mul_left _ h)

/-- Proposition 15, logarithmic bounded-degree consequence for the
    outer promise, whose unbounded approximate degree is one. -/
theorem slice_bdeg_growth : ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    Nat.log 2 m + 1 ≤ C * bdeg (slice (2*m-1)) := by
  obtain ⟨C,hC,upper⟩ := unbounded_upper
  refine ⟨48*C,by positivity,fun m hm => ?_⟩
  let k := Nat.log 2 m + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have h := upper (Fin (2*m-1)) (fun _ => Fin k) (slice (2*m-1)) (fun _ => gapOr k)
  have inner : (univ : Finset (Fin (2*m-1))).sup (fun _ => udeg (ordinary (Fin k)) (gapOr k) (1/3)) ≤ 1 :=
    Finset.sup_le_iff.mpr fun _ _ => (gapOr_udeg hk).le
  have bound := h.trans (Nat.mul_le_mul_left _ inner)
  rw [mul_one] at bound
  have lower := slice_gap_lower hm hk
  change min k k ≤ _ at lower
  rw [min_self] at lower
  rw [mul_assoc]
  exact lower.trans (Nat.mul_le_mul_left _ bound)

end PartialComposition.Unbounded
