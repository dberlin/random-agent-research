module

public import AllJumpExpansion
public import AllJumpTransfer

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move TransportPin
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {W : Cube I → F} {d k : ℕ} {q : ℝ}

def trigger (P : Cube I → E) (H : Finset I) (x : Cube I) :=
  if 0 < Z P H x ∧ ‖P x‖^2 ≤ Z P H x then (1 : ℝ) else 0

theorem trigger_bounds (P : Cube I → E) (H : Finset I) (x : Cube I) :
    0 ≤ trigger P H x ∧ trigger P H x ≤ 1 := by unfold trigger; split <;> norm_num

theorem trigger_fiber (hp : Poly univ d P) (H : Finset I) (x : Cube I) :
    (𝔼 z, trigger P H (overwrite x H z)) ≤ 12 * cap P 4 H x := by
  let m := mass H (energy (conditional P H x))
  have hm : m = liveSigma P x H ^ 2 + ‖liveMean P x H‖ ^ 2 := by
    rw [show m = _ from conditional_mass hp H x]
    simpa only [sub_zero] using live_second_moment P x H 0
  have ht : (𝔼 z, trigger P H (overwrite x H z)) ≤ 1 :=
    (expect_le_expect (g := fun _ => (1 : ℝ)) fun _ _ => (trigger_bounds _ _ _).2).trans_eq
      (expect_const univ_nonempty _)
  unfold cap
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]
  refine le_min (by linarith) ?_
  have hz (z : Cube I) : 0 ≤ Z P H (overwrite x H z) := sum_nonneg fun _ _ => sq_nonneg _
  rcases (mass_nonneg H (conditional P H x)).eq_or_lt with h0 | hmpos
  · have he := (live_energy hp H x).trans (raw_zero (fun _ => sq_nonneg _) h0.symm (gen 4))
    rw [expect_eq_sum_div_card, div_eq_zero_iff] at he
    have hv (z : Cube I) := (sum_eq_zero_iff_of_nonneg fun y _ => hz y).mp
      (he.resolve_right (by simp)) z (mem_univ z)
    simp [trigger, hv, score_zero h0.symm]
  rw [score, ← mul_div_assoc, le_div_iff₀ hmpos, mul_comm, mul_expect]
  have point (z : Cube I) : m * trigger P H (overwrite x H z) ≤
      liveSigma P x H ^ 2 + 2 * ‖P (overwrite x H z) - liveMean P x H‖ ^ 2 +
      2 * Z P H (overwrite x H z) := by
    have h := norm_pair (liveMean P x H) (P (overwrite x H z))
    rw [norm_sub_rev] at h
    rw [hm,trigger]
    split
    · rename_i he; linarith only [h,he.2]
    · rw [mul_zero]; have := hz z; positivity
  refine (expect_le_expect fun z _ => point z).trans ?_
  have hσ := live_second_moment P x H (liveMean P x H)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hσ
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, hσ, live_energy hp]
  linarith only [poincare P x H, spectrum_pay hp x H (by norm_num : (0 : ℝ) ≤ 4),
    sq_nonneg (liveSigma P x H)]

theorem trigger_uniform (hp : Poly univ d P) (hd : 1 ≤ d) :
    Uniform (trigger P) (C * (d : ℝ)^2) where
  bounds := trigger_bounds P
  large := degree_one hd
  restricted q hq hq' G x := by
    rw [← split_inter (subset_univ G)]
    have h (H : Finset I) : (𝔼 y, trigger P (G ∩ H) (overwrite x G y)) ≤
        12 * (𝔼 y, cap (fun z => P (overwrite x G z)) 4 H y) := by
      rw [← fresh H (fun y => trigger P (G ∩ H) (overwrite x G y)), mul_expect]
      apply expect_le_expect
      intro y _
      simp only [nested, cap_nested hp]
      exact trigger_fiber hp _ _
    refine (split_mono hq hq' (H := univ) (fun H _ => h H)).trans ?_
    rw [split_mul]
    refine (mul_le_mul_of_nonneg_left
      (RationalTilt.iid_fraction_on_masks (hp.overwrite x G) hd hq hq' (by norm_num : (0 : ℝ) ≤ 4)).2
      (by norm_num : (0 : ℝ) ≤ 12)).trans ?_
    rw [Real.sqrt_mul hq, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    unfold C
    have hf : 0 ≤ factor 192 32 := by unfold factor; positivity
    linarith only [show 0 ≤ factor 192 32 * (d : ℝ)^2 * Real.sqrt q by positivity]

theorem iid_trigger (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    iid W q (trigger P) ≤ 18 * (C * (d : ℝ)^2) * Real.sqrt (((k : ℝ)+1)*q) * size W :=
  (trigger_uniform hp hd).transfer hw hq hq'

end AllJump
#check AllJump.iid_trigger
#print axioms AllJump.iid_trigger
