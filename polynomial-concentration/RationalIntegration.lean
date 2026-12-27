module

public import RationalTilt
public import TransportSpectrum

@[expose] public section
noncomputable section
namespace RationalTilt
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ} {a v : ℝ}

theorem inputs (hp : Poly univ d P) (hd : 1 ≤ d) : Fractional P d 192 32 where
  bias_bound _ ha ha' := bias_fractional ha.le (by linarith) hd hp
  first_bound _ ha ha' := first_fractional ha.le (by linarith) hd hp
  smooth_bound _ _ ha ha' hv := smoothed_fractional ha.le (by linarith) hd hp hv

/-- Transport at all independent live rates, without any external analytic estimates. -/
theorem iid_fraction (hp : Poly univ d P) (hd : 1 ≤ d) (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    J P d a ≤ factor 192 32 * (d : ℝ)^2 * Real.sqrt (a/d) ∧
    capped P a v ≤ 10 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (a*v) :=
  TransportPin.iid_fraction hp hd (by norm_num : (0 : ℝ) ≤ 192) (by norm_num : (0 : ℝ) ≤ 32)
    (inputs hp hd) ha ha' hv

/-- The same bounds in terms of the conditional spectrum of the overwritten cube. -/
theorem iid_fraction_on_masks (hp : Poly univ d P) (hd : 1 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    splitAvg univ a (fun H => 𝔼 z, score H (energy (conditional P H z)) (first d)) ≤
        factor 192 32 * (d : ℝ)^2 * Real.sqrt (a/d) ∧
    splitAvg univ a (fun H => 𝔼 z, min 1 (score H (energy (conditional P H z)) (gen v))) ≤
        10 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (a*v) :=
  TransportPin.iid_fraction_on_masks hp hd (by norm_num : (0 : ℝ) ≤ 192) (by norm_num : (0 : ℝ) ≤ 32)
    (inputs hp hd) ha ha' hv

end RationalTilt

#check RationalProduct.fractional_product
#check RationalTilt.first_cost
#check RationalTilt.smoothed_cost
#check RationalTilt.iid_fraction_on_masks
#print axioms RationalTilt.inputs
#print axioms RationalTilt.iid_fraction
#print axioms RationalTilt.iid_fraction_on_masks
