module

public import TransportBounds
public import TransportCoupling
public import TransportRate
public import SpectralTransport

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning SpectralTransport

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ} {B F : ℝ}

/-- The only Fourier inputs: fractional energies of the specified bias vector
and two scalar statistics, under the product ternary law. -/
structure Fractional (P : Cube I → E) (d : ℕ) (B F : ℝ) : Prop where
  bias_bound : ∀ a, 0 < a → a ≤ 1/2 → (∑ i, fractional a (bias P i)) ≤ B * (d : ℝ)^2
  first_bound : ∀ a, 0 < a → a ≤ 1/2 → fractional a (test P (first d)) ≤ F * d
  smooth_bound : ∀ a v, 0 < a → a ≤ 1/2 → 0 ≤ v → fractional a (smoothed P v) ≤ F * d

def factor (B F : ℝ) := 2 + 8 * Real.sqrt (2 * (4+B) * F)

def budget (B F : ℝ) (d : ℕ) := factor B F * (d * Real.sqrt d)

theorem estimates (hp : Poly univ d P) (hd : 1 ≤ d) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (fr : Fractional P d B F) : Estimates (1/4) (budget B F d) d (J P d) (U P) := by
  let C := Real.sqrt (2 * (4+B) * F) * (d * Real.sqrt d)
  have hc : 0 ≤ C := by unfold C; positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbudget : 2 ≤ budget B F d := by
    unfold budget factor
    have hs : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd'
    exact (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) (one_le_mul_of_one_le_of_one_le hd' hs)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have herr (h : ℝ) : C * Real.sqrt h / 2 ≤ 1/4/4 * (budget B F d * Real.sqrt h) := by
    unfold C budget factor
    linarith only [show 0 ≤ (d : ℝ) * Real.sqrt d * Real.sqrt h by positivity]
  refine ⟨by norm_num, le_rfl, hbudget, hd', first_zero P d, fun v _ => smooth_zero P v,
    fun _ ha ha' => first_le hp ha ha', fun _ _ ha ha' hv => smooth_le hp ha ha' hv,
    fun _ _ ha ha' hv hdv => smooth_linear hp hd ha ha' hv hdv, ?_, ?_⟩
  · intro h hh hh'
    refine (first_increment hp hc hh hh' ?_).trans (add_le_add le_rfl (herr h))
    intro a ha ha'
    exact polynomial_tilt_cost ha.le ha' hd hb hf hp _ (fr.bias_bound a ha ha')
      (fr.first_bound a ha ha')
  · intro h v hh hh' hv
    refine (smooth_increment hp hc hh hh' hv ?_).trans (add_le_add le_rfl (herr h))
    intro a w ha ha' hw
    exact polynomial_tilt_cost ha.le ha' hd hb hf hp _ (fr.bias_bound a ha ha')
      (fr.smooth_bound a w ha ha' hw)

/-- Uniform-start bounds at all rates, with the literal cap on the generating
statistic. The same absolute constant may be used in both inequalities. -/
theorem iid_fraction (hp : Poly univ d P) (hd : 1 ≤ d) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (fr : Fractional P d B F) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    J P d a ≤ factor B F * (d : ℝ)^2 * Real.sqrt (a/d) ∧
    capped P a v ≤ 10 * factor B F * (d : ℝ)^2 * Real.sqrt (a*v) := by
  have e := estimates hp hd hb hf fr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  constructor
  · refine (SpectralTransport.first_bound e a ha ha').trans_eq ?_
    rw [budget, Real.sqrt_div ha]
    have hs : 0 < Real.sqrt d := by positivity
    rw [← mul_div_assoc, eq_div_iff hs.ne']
    calc
      _ = factor B F * (d : ℝ) * (Real.sqrt d)^2 * Real.sqrt a := by ring
      _ = _ := by rw [Real.sq_sqrt hd'.le]; ring
  · refine (capped_smooth hp ha ha' hv).trans ((mul_le_mul_of_nonneg_left
      (SpectralTransport.capped_bound e a v ha ha' hv) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
    rw [budget, show a*(d*v) = (d : ℝ)*(a*v) by ring, Real.sqrt_mul hd'.le]
    calc
      _ = 10 * factor B F * (d : ℝ) * (Real.sqrt d)^2 * Real.sqrt (a*v) := by ring
      _ = _ := by rw [Real.sq_sqrt hd'.le]; ring

end TransportPin

#print axioms TransportPin.estimates
#print axioms TransportPin.iid_fraction
