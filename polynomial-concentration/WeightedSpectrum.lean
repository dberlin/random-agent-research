module

public import AllJumpTransfer

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators

variable {I E F : Type*} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {W : Cube I → F} {d k : ℕ} {p v : ℝ}

/-- The degree-weighted conditional spectrum, normalized by d and the live mass.
    As for `cap`, a zero-mass fiber has score zero. -/
def firstScore (P : Cube I → E) (d : ℕ) (H : Finset I) (x : Cube I) :=
  score H (energy (conditional P H x)) (first d)

private theorem first_nested (hp : Poly univ d P) (x y : Cube I) (G H : Finset I) :
    firstScore (fun z => P (overwrite x G z)) d H y =
      firstScore P d (G ∩ H) (overwrite x G y) := by
  have eq (Q : Cube I → E) (hQ : Poly univ d Q) (B : Finset I) (z : Cube I) :
      firstScore Q d B z = score univ (energy (conditional Q B z)) (first d) := by
    rw [firstScore, ← score_encode hQ, test_score hQ, spectrum_encode]
  rw [eq _ (hp.overwrite x G), eq _ hp]
  simp only [conditional, nested]

private theorem large_factor (hd : 1 ≤ d) :
    1 ≤ factor 192 32 * (d : ℝ)^2 / Real.sqrt d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : 1 ≤ factor 192 32 := by unfold factor; linarith [Real.sqrt_nonneg (2*(4+192)*32)]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hd'))).mpr
  rw [one_mul]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hd']⟩ : Real.sqrt d ≤ d).trans
    ((show (d : ℝ) ≤ (d : ℝ)^2 by nlinarith only [hd']).trans
      (le_mul_of_one_le_left (sq_nonneg _) h))

/-- The comparison is applied on all pinned cubes before weighting the start. -/
theorem first_uniform (hp : Poly univ d P) (hd : 1 ≤ d) :
    AllJump.Uniform (firstScore P d) (factor 192 32 * (d : ℝ)^2 / Real.sqrt d) where
  bounds H x := score_first_bounds fun S _ => coeff_degree (hp.overwrite x H) S
  large := large_factor hd
  restricted q hq hq' G x := by
    rw [← split_inter (subset_univ G)]
    simp_rw [← first_nested hp]
    refine (RationalTilt.iid_fraction_on_masks (hp.overwrite x G) hd hq hq' zero_le_one).1.trans_eq ?_
    rw [Real.sqrt_div hq]; ring

/-- Above the linear regime the square-root prefactor is at least one, as
    required by the bounded-test comparison. -/
theorem cap_uniform (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 0 ≤ v) (hdv : 1 ≤ d*v) :
    AllJump.Uniform (cap P v) (10 * factor 192 32 * (d : ℝ)^2 * Real.sqrt v) where
  bounds H x := ⟨le_min zero_le_one (gen_nonneg _ _ hv), min_le_left ..⟩
  large := by
    have hs : 1 ≤ Real.sqrt d * Real.sqrt v := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ))]
      simpa using Real.sqrt_le_sqrt hdv
    have h₀ := one_le_mul_of_one_le_of_one_le (large_factor hd) hs
    have hd' : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    refine (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10) h₀).trans_eq ?_
    field_simp
  restricted q hq hq' G x := by
    rw [← split_inter (subset_univ G)]
    simp_rw [← cap_nested hp]
    refine (RationalTilt.iid_fraction_on_masks (hp.overwrite x G) hd hq hq' hv).2.trans_eq ?_
    rw [Real.sqrt_mul hq]; ring

/-- Weighted first moment, at the sharper rate with the factor `1/√d`. -/
theorem weighted_first (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) :
    iid W p (firstScore P d) / size W ≤
      18 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p/d) := by
  have hf : 0 ≤ factor 192 32 := by unfold factor; positivity
  apply normalize (by positivity)
  refine ((first_uniform hp hd).transfer hw h h').trans_eq ?_
  rw [Real.sqrt_div (by positivity : 0 ≤ ((k : ℝ)+1)*p)]; ring

omit [InnerProductSpace ℝ F] in
private theorem cap_linear (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 0 ≤ v) (hdv : d*v ≤ 1)
    (h : 0 ≤ p) (h' : p ≤ 1) (W : Cube I → F) :
    iid W p (cap P v) / size W ≤ 2*(d*v)*(iid W p (firstScore P d) / size W) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (size_nonneg W)
  rw [iid, iid, ← split_mul]
  apply split_mono h h'
  intro H _
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_left_comm (2*(d*v))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (min_le_right ..).trans ?_
  rw [firstScore, ← score_encode hp, ← score_encode hp]
  exact linear_point hp hd hv hdv _

private theorem small_scale {a : ℝ} (ha : 0 ≤ a) (hd : 1 ≤ d) (hv : 0 ≤ v) (hdv : d*v ≤ 1) :
    d*v*Real.sqrt (a/d) ≤ Real.sqrt (a*v) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (show (d*v)^2 ≤ d*v by
    rw [sq]; exact mul_le_of_le_one_right (by positivity) hdv) (by positivity : 0 ≤ a/d)).trans_eq ?_
  field_simp

/-- Independent live set, arbitrary polynomial starting density. The cap is
    applied before averaging. No lower bound on `v` is needed. -/
theorem weighted_cap (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) (hv : 0 ≤ v) :
    iid W p (cap P v) / size W ≤
      180 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p*v) := by
  have hf : 0 ≤ factor 192 32 := by unfold factor; positivity
  rcases le_total 1 (d*v) with hdv|hdv
  · apply normalize (by positivity)
    refine ((cap_uniform hp hd hv hdv).transfer hw h h').trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ ((k : ℝ)+1)*p)]; ring
  refine (cap_linear hp hd hv hdv h h' W).trans
    ((mul_le_mul_of_nonneg_left (weighted_first hp hd hw h h') (by positivity)).trans ?_)
  have hs := small_scale (by positivity : 0 ≤ ((k : ℝ)+1)*p) hd hv hdv
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ factor 192 32 * (d : ℝ)^2)
  linarith only [hm, show 0 ≤ factor 192 32 * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p*v) by positivity]

end Move
