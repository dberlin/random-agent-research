module

public import ConfidenceMoment
public import MoveTail
public import RationalIntegration

@[expose] public section
noncomputable section
namespace Confidence
open scoped BigOperators
open Finset JumpCharge SpectralThinning TransportPin

variable {I : Type*} [Fintype I] [DecidableEq I] {P : Cube I → ℝ} {d m : ℕ}

private def centered (c : Finset I → ℝ) (S : Finset I) := if S = ∅ then 0 else c S

private theorem expand (hp : Poly univ d P) (H : Finset I) (x z : Cube I) :
    series H (centered (conditional P H x)) z = P (overwrite x H z) - conditional P H x ∅ := by
  have hi : (∑ S ∈ H.powerset, walsh S z * conditional P H x S) = P (overwrite x H z) := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) ?_
    · intro S _ hs
      rw [conditional_support hp H x (mt mem_powerset.mpr hs), mul_zero]
    · exact RationalWalsh.inversion (fun y => P (overwrite x H y)) z
  rw [← hi, series, ← sum_erase_add _ _ (show ∅ ∈ H.powerset by simp),
    ← sum_erase_add _ (fun S => walsh S z * conditional P H x S) (show ∅ ∈ H.powerset by simp)]
  simp only [centered, ite_true, mul_zero, add_zero, show walsh (∅ : Finset I) z = 1 by simp [walsh],
    one_mul, add_sub_cancel_right]
  apply sum_congr rfl
  intro S hs
  rw [ite_eq_right (mem_erase.mp hs).1]

omit [Fintype I] in
private theorem compare (H : Finset I) (c : Finset I → ℝ) (hm : 0 < m) :
    mass H (energy c) ≤ (c ∅)^2 + budget H (centered c) m ∧
    budget H (centered c) m ≤ 2 * raw H (energy c) (gen (4*m)) := by
  have hv : (1:ℝ) ≤ 1+4*m := by simp
  constructor
  · unfold mass budget
    rw [← sum_erase_add _ _ (show ∅ ∈ H.powerset by simp),
      ← sum_erase_add _ (fun S => centered c S ^ 2 * (1+4*(m:ℝ))^S.card)
        (show ∅ ∈ H.powerset by simp)]
    simp only [centered, ite_true, energy, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero]
    rw [add_comm _ ((c ∅)^2)]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro S hs
    rw [ite_eq_right (mem_erase.mp hs).1]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hv)
  · unfold budget raw
    rw [mul_sum]
    apply sum_le_sum
    intro S _
    by_cases hs : S = ∅
    · simp [hs, centered, gen]
    have hj : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    have h : (2:ℝ) ≤ (1+4*(m:ℝ))^S.card := by
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      exact le_trans (by rw [pow_one]; linarith : (2:ℝ) ≤ (1+4*(m:ℝ))^1)
        (pow_le_pow_right₀ hv hj)
    simp only [centered, ite_eq_right hs, energy, Real.norm_eq_abs, sq_abs, gen]
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Fraction of all live completions classified differently from the conditional mean. -/
def error (P : Cube I → ℝ) (zero : Bool) (H : Finset I) (x : Cube I) : ℝ :=
  𝔼 z, if Move.threshold zero (P (overwrite x H z)) = Move.threshold zero (conditional P H x ∅)
    then (0:ℝ) else 1

private theorem wrong (zero : Bool) (a b : ℝ) (h : Move.threshold zero a ≠ Move.threshold zero b) :
    b^2 ≤ (a-b)^2 := by
  have ht : a*b ≤ 0 := by
    by_contra! hp
    rcases mul_pos_iff.mp hp with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [Move.threshold,ha.ne',hb.ne',ha,hb] at h
    · simp [Move.threshold,ha.ne,hb.ne,ha.not_gt,hb.not_gt] at h
  nlinarith [sq_nonneg a]

theorem good (hp : Poly univ d P) (hm : 0 < m) (zero : Bool) (H : Finset I) (x : Cube I)
    (hs : score H (energy (conditional P H x)) (gen (4*m)) ≤ 1/32) :
    error P zero H x ≤ (1/8:ℝ)^m := by
  let c := conditional P H x
  let M := mass H (energy c)
  have hM : 0 ≤ M := mass_nonneg H c
  rcases hM.eq_or_lt with hM|hM
  · have he := conditional_mass hp H x
    have h0 (z : Cube I) : P (overwrite x H z) = 0 := by
      by_contra hz
      have hp' : 0 < 𝔼 y, ‖P (overwrite x H y)‖ ^ 2 := expect_pos' (fun _ _ => sq_nonneg _)
        ⟨z,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hz)⟩
      rw [← he] at hp'
      exact (ne_of_lt hp') hM
    have hc : conditional P H x ∅ = 0 := by simp [conditional, TransportPin.coeff, h0]
    simp only [error, h0, hc, ite_true, expect_const univ_nonempty]
    positivity
  obtain ⟨h₁,h₂⟩ := compare H c hm
  change raw H (energy c) (gen (4*m)) / M ≤ 1/32 at hs
  have hr := (div_le_iff₀ hM).mp hs
  change M ≤ _ at h₁
  have hc : 0 < (c ∅)^2 := by linarith
  have hb : budget H (centered c) m ≤ 1/8 * (c ∅)^2 := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hc m)
  rw [error, expect_mul, ← mul_pow]
  refine le_trans ?_ ((moment H (centered c) hm).trans (pow_le_pow_left₀
    (by unfold budget; positivity) hb m))
  apply expect_le_expect
  intro z _
  rw [show series H (centered c) z = _ from expand hp H x z]
  split
  · rw [zero_mul]; positivity
  · rename_i hn
    rw [one_mul]
    exact pow_le_pow_left₀ hc.le (wrong zero _ _ hn) m

end Confidence
#check Confidence.good
#print axioms Confidence.good
