module

public import TransportEstimates

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning TransportLaw
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

/-- Conditional Walsh expansion when exactly `H` is left live. -/
def conditional (P : Cube I → E) (H : Finset I) (z : Cube I) :=
  coeff (fun w => P (overwrite z H w))

theorem spectrum_encode (P : Cube I → E) (H : Finset I) (z : Cube I) :
    spectrum P (encode H z) = conditional P H z := by
  have h (w : Cube I) : fill (encode H z) w = overwrite z H w := by
    funext i
    by_cases hi : i ∈ H <;> simp [fill, encode, overwrite, hi]
  simp only [conditional, spectrum, h]

theorem conditional_eq (hp : Poly univ d P) (H : Finset I) (z : Cube I) :
    conditional P H z = SpectralThinning.coeff univ (coeff P) Hᶜ z := by
  have h (w : Cube I) : overwrite z H w = overwrite w Hᶜ z := by
    funext i
    by_cases hi : i ∈ H <;> simp [overwrite, hi]
  funext S
  simp only [conditional, h, coeff_overwrite hp]

theorem conditional_support (hp : Poly univ d P) (H : Finset I) (z : Cube I) {S : Finset I}
    (hs : ¬ S ⊆ H) : conditional P H z S = 0 := by
  rw [conditional_eq hp]
  apply coeff_outside
  simpa using hs

/-- Restricting the summation domain to the actual live powerset loses no
mass and changes neither numerator nor denominator at zero mass. -/
theorem score_encode (hp : Poly univ d P) (H : Finset I) (z : Cube I) (k : ℕ → ℝ) :
    test P k (encode H z) = score H (SpectralThinning.energy (conditional P H z)) k := by
  rw [test_score hp, spectrum_encode]
  unfold score raw SpectralThinning.mass
  have h := powerset_mono.mpr (subset_univ H)
  congr 1
  · symm
    apply sum_subset h
    intro S _ hn
    simp [SpectralThinning.energy, conditional_support hp H z (mt mem_powerset.mpr hn)]
  · symm
    apply sum_subset h
    intro S _ hn
    simp [SpectralThinning.energy, conditional_support hp H z (mt mem_powerset.mpr hn)]

theorem conditional_mass (hp : Poly univ d P) (H : Finset I) (z : Cube I) :
    SpectralThinning.mass H (SpectralThinning.energy (conditional P H z)) =
      𝔼 w, ‖P (overwrite z H w)‖ ^ 2 := by
  refine Eq.trans ?_ (parseval (hp.overwrite z H))
  unfold SpectralThinning.mass
  apply sum_subset (powerset_mono.mpr (subset_univ H))
  intro S _ hn
  change SpectralThinning.energy (conditional P H z) S = 0
  simp [SpectralThinning.energy, conditional_support hp H z (mt mem_powerset.mpr hn)]

/-- The first and capped estimates written directly as the independent mask
law and a uniform starting point, with sums over the live Walsh sets. -/
theorem iid_fraction_on_masks (hp : Poly univ d P) (hd : 1 ≤ d) {B F : ℝ}
    (hb : 0 ≤ B) (hf : 0 ≤ F) (fr : Fractional P d B F) {a v : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    splitAvg univ a (fun H => 𝔼 z, score H (SpectralThinning.energy (conditional P H z)) (first d)) ≤
        factor B F * (d : ℝ)^2 * Real.sqrt (a/d) ∧
    splitAvg univ a (fun H => 𝔼 z, min 1 (score H (SpectralThinning.energy (conditional P H z)) (gen v))) ≤
        10 * factor B F * (d : ℝ)^2 * Real.sqrt (a*v) := by
  simpa only [J, capped, mean_split, score_encode hp] using iid_fraction hp hd hb hf fr ha ha' hv

end TransportPin

#print axioms TransportPin.conditional_mass
#print axioms TransportPin.iid_fraction_on_masks
