module

public import RationalProduct
public import RationalScores

@[expose] public section
noncomputable section
namespace RationalTilt
open Finset SignedPairing SpectralThinning TransportPin RationalScores
open JumpCharge (Cube Poly)

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ} {a v : ℝ}

/-- All coordinates share the mass denominator. -/
theorem bias_fractional (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 1 ≤ d) (hP : Poly univ d P) :
    (∑ i, fractional a (bias P i)) ≤ 192 * (d : ℝ)^2 := by
  have h := RationalProduct.vector ha ha'
    (mono (mass_degree hP) (Nat.le_succ _)) (mass_pos P) (bias_degree hP)
    (b := bias P) (fun x hx i => by simp [bias, hx]) (bias_size hP)
  have he : ((d+d+1 : ℕ) : ℝ) ≤ 3 * d := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast; linarith
  have hs : Real.sqrt 3 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * (d : ℝ))) (by positivity)
    (by positivity)).trans_eq ?_)
  ring

/-- Fractional moment for `J`, the degree-weighted live spectrum divided by mass. -/
theorem first_fractional (ha : 0 ≤ a) (ha' : a ≤ 1) (_hd : 1 ≤ d) (hP : Poly univ d P) :
    fractional a (test P (first d)) ≤ 32 * d := by
  have h := RationalProduct.scalar ha ha' (mass_degree hP) (mass_pos P)
    (g := test P (first d)) (first_degree hP _) (fun x hx => by simp [test, hx]) (by
      intro x
      rw [test_score hP]
      exact score_first_bounds fun S _ => coeff_degree (poly_fill hP x) S)
  exact h.trans_eq (by push_cast; ring)

/-- The smoothed statistic has denominator `M + N`, also at zero mass. -/
theorem smoothed_fractional (ha : 0 ≤ a) (ha' : a ≤ 1) (_hd : 1 ≤ d) (hP : Poly univ d P)
    (hv : 0 ≤ v) : fractional a (smoothed P v) ≤ 32 * d := by
  have h := RationalProduct.scalar ha ha' ((mass_degree hP).add (numerator_degree hP (gen v)))
    (fun x => add_nonneg (mass_pos P x) (RationalScores.gen_pos hv P x))
    (g := smoothed P v) (smooth_degree hP hv) (by
      intro x hx
      have hz : SignedPairing.mass P x = 0 := by
        linarith only [hx, mass_pos P x, RationalScores.gen_pos hv P x]
      simp [smoothed, smooth, test, hz]) (by
      intro x
      have hn : 0 ≤ test P (gen v) x := div_nonneg (RationalScores.gen_pos hv P x) (mass_pos P x)
      rw [smoothed, smooth]
      exact ⟨div_nonneg hn (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩)
  exact h.trans_eq (by push_cast; ring)

/-- Signed tilt cost for the actual first score. -/
theorem first_cost (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 1 ≤ d) (hP : Poly univ d P) :
    |mean a (fun x => ∑ i, bias P i x * contrast i (test P (first d)) x)| ≤
      Real.sqrt (2 * (4+192) * 32) * (d * Real.sqrt d) * Real.sqrt a := by
  have h : a ≤ 1 := by linarith
  exact polynomial_tilt_cost ha ha' hd (B := 192) (F := 32) (by norm_num) (by norm_num)
    hP _ (bias_fractional ha h hd hP) (first_fractional ha h hd hP)

/-- Signed tilt cost for the actual smoothed generating score. -/
theorem smoothed_cost (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 1 ≤ d) (hP : Poly univ d P)
    (hv : 0 ≤ v) :
    |mean a (fun x => ∑ i, bias P i x * contrast i (smoothed P v) x)| ≤
      Real.sqrt (2 * (4+192) * 32) * (d * Real.sqrt d) * Real.sqrt a := by
  have h : a ≤ 1 := by linarith
  exact polynomial_tilt_cost ha ha' hd (B := 192) (F := 32) (by norm_num) (by norm_num)
    hP _ (bias_fractional ha h hd hP) (smoothed_fractional ha h hd hP hv)

end RationalTilt

#print axioms RationalTilt.bias_fractional
#print axioms RationalTilt.first_fractional
#print axioms RationalTilt.smoothed_fractional
#print axioms RationalTilt.first_cost
#print axioms RationalTilt.smoothed_cost
