module

public import MoveEnergy

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ} {v q : ℝ}

def cap (P : Cube I → E) (v : ℝ) (H : Finset I) (x : Cube I) :=
  min 1 (score H (energy (conditional P H x)) (gen v))

/-- Pay for a bounded test by the edge energy on each live cube, before applying transport. -/
structure Paid (P : Cube I → E) (v : ℝ) (f : Finset I → Cube I → ℝ) : Prop where
  bounds : ∀ H z, 0 ≤ f H z ∧ f H z ≤ 1
  vanish : ∀ H x, (∀ z, P (overwrite x H z) = 0) → ∀ z, f H (overwrite x H z) = 0
  cost : ∀ H x, (𝔼 z, ‖P (overwrite x H z)‖ ^ 2 * f H (overwrite x H z)) ≤
    v * (𝔼 z, edges P H (overwrite x H z))

variable {f : Finset I → Cube I → ℝ}

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
theorem norm_pair (a b : E) : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a-b‖ ^ 2 := by
  nlinarith [sq_nonneg (‖a-b‖ - ‖b‖), (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (norm_le_norm_sub_add a b)]

theorem Paid.fiber (hf : Paid P v f) (hp : Poly univ d P) (hv : 1 ≤ v)
    (H : Finset I) (x : Cube I) :
    (𝔼 z, f H (overwrite x H z)) ≤ 12 * cap P v H x := by
  let m := mass H (energy (conditional P H x))
  have hm : m = liveSigma P x H ^ 2 + ‖liveMean P x H‖ ^ 2 := by
    rw [show m = _ from conditional_mass hp H x]
    simpa only [sub_zero] using live_second_moment P x H 0
  have ht : (𝔼 z, f H (overwrite x H z)) ≤ 1 :=
    (expect_le_expect (g := fun _ => (1 : ℝ)) fun _ _ => (hf.bounds _ _).2).trans_eq
      (expect_const univ_nonempty _)
  unfold cap
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]
  refine le_min (by linarith) ?_
  rcases (mass_nonneg H (conditional P H x)).eq_or_lt with hz | hmpos
  · have he := hz.trans (conditional_mass hp H x)
    rw [expect_eq_sum_div_card, eq_comm, div_eq_zero_iff] at he
    have hc (z : Cube I) : P (overwrite x H z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (he.resolve_right (by simp)) z (mem_univ z)))
    simp only [hf.vanish H x hc, expect_const univ_nonempty, score_zero hz.symm, mul_zero, le_refl]
  rw [score, ← mul_div_assoc, le_div_iff₀ hmpos, mul_comm, mul_expect]
  have hv' : 0 ≤ v := by linarith
  have point (z : Cube I) : m * f H (overwrite x H z) ≤
      liveSigma P x H ^ 2 + 2 * ‖P (overwrite x H z) - liveMean P x H‖ ^ 2 +
      2 * (‖P (overwrite x H z)‖ ^ 2 * f H (overwrite x H z)) := by
    obtain ⟨h₀,h₁⟩ := hf.bounds H (overwrite x H z)
    have h := norm_pair (liveMean P x H) (P (overwrite x H z))
    rw [norm_sub_rev] at h
    rw [hm]
    linarith only [mul_le_mul_of_nonneg_right h h₀,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg (liveSigma P x H)),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖P (overwrite x H z) - liveMean P x H‖)]
  refine (expect_le_expect fun z _ => point z).trans ?_
  have hσ := live_second_moment P x H (liveMean P x H)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hσ
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, hσ]
  have ha := mul_le_mul_of_nonneg_left (poincare P x H) hv'
  linarith only [ha, mul_le_mul_of_nonneg_right hv (sq_nonneg (liveSigma P x H)),
    hf.cost H x, spectrum_pay hp x H hv', sq_nonneg (liveSigma P x H)]

omit [Fintype I] in
theorem nested (x y z : Cube I) (G H : Finset I) :
    overwrite x G (overwrite y H z) = overwrite (overwrite x G y) (G ∩ H) z := by
  funext i
  by_cases hi : i ∈ G <;> by_cases hj : i ∈ H <;> simp [overwrite, hi, hj]

theorem cap_nested (hp : Poly univ d P) (x y : Cube I) (G H : Finset I) :
    cap (fun z => P (overwrite x G z)) v H y = cap P v (G ∩ H) (overwrite x G y) := by
  have eq (Q : Cube I → E) (hQ : Poly univ d Q) (B : Finset I) (z : Cube I) :
      cap Q v B z = min 1 (score univ (energy (conditional Q B z)) (gen v)) := by
    rw [cap, ← score_encode hQ, test_score hQ, spectrum_encode]
  rw [eq _ (hp.overwrite x G), eq _ hp]
  simp only [conditional, nested]

theorem Paid.restricted (hf : Paid P v f) (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (G : Finset I) (x : Cube I) :
    splitAvg G q (fun H => 𝔼 y, f H (overwrite x G y)) ≤
      120 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (q*v) := by
  rw [← split_inter (subset_univ G)]
  have h (H : Finset I) : (𝔼 y, f (G ∩ H) (overwrite x G y)) ≤
      12 * (𝔼 y, cap (fun z => P (overwrite x G z)) v H y) := by
    rw [← fresh H (fun y => f (G ∩ H) (overwrite x G y)), mul_expect]
    apply expect_le_expect
    intro y _
    simp only [nested, cap_nested hp]
    exact hf.fiber hp hv _ _
  refine (split_mono hq hq' (H := univ) (fun H _ => h H)).trans ?_
  rw [split_mul]
  exact (mul_le_mul_of_nonneg_left
    (RationalTilt.iid_fraction_on_masks (hp.overwrite x G) hd hq hq' (by linarith : 0 ≤ v)).2
    (by norm_num : (0 : ℝ) ≤ 12)).trans_eq (by ring)

end Move
#print axioms Move.Paid.restricted
