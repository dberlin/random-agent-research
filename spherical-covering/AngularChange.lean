module

public import AngularMean
public import AngularMoments

@[expose] public section

namespace SphericalCovering.AngularLoss

open Module MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {B : Basis (Fin n) ℝ E} {r K : ℝ} {R : Band}

/-- Change of measure at small deformation. Both reference moments use the
actual deformation, so they need not vanish under the reference law. -/
def ChangeOfLaw (B : Basis (Fin n) ℝ E) (K : ℝ) : Prop :=
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  let ρ := density (gram D d a) K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let q₂ := energy (gram D d a) K D
  let q₂star := energy (gram 0 d a) K D
  2*K*d * hellingerSq ρ τ ≤ q₂ ∧
    (q₂ ≤ 1/25 → q₂star ≤ 3*q₂ ∧
      (∫ x, τ x * Real.log (τ x / ρ x) ∂orthant (Fin n)) ≤ 2*q₂/5)

theorem chamber_change_of_law (hr : R.Covers n K) (hs : SignedCondition B r)
    (hK : K = n * Real.cos r ^ 2) : ChangeOfLaw B K := by
  unfold ChangeOfLaw
  intro d a D ρ τ q₂ q₂star
  obtain ⟨hn, hk, _, hd, _, hkd, he⟩ := hr.bounds
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have hk' : 0 < K := by linarith
  have hd' : 0 < d := by unfold d; linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have he' : d + (Fintype.card (Fin n) : ℝ)*a = K := by rwa [Fintype.card_fin]
  have hm := chamber_signed hs hK d a
  have h := density_law hm (gram_continuous D d a) hk' hn' D
  have h₀ := density_law (regular_signed hd'.le he') (gram_continuous 0 d a) hk' hn' D
  have hell := hellinger_le h h₀ (by linarith only [hkd]) (chamber_forward_entropy hr hs hK)
  refine ⟨hell, fun hsmall => ?_⟩
  obtain ⟨_, hf, hf₀⟩ := chamber_moments hr hs hK
  have ht : q₂star ≤ 3*q₂ := energy_transfer h h₀ hf hf₀ hsmall hkd hell
  have hrb := gaussian_reverse_entropy hm (chamber_symmetric _ _ _) hn' hk' hd' ha he'
  change 2*K*d * (∫ x, τ x * Real.log (τ x / ρ x) ∂orthant (Fin n)) ≤ q₂ + q₂star at hrb
  refine ⟨ht, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*K*d by positivity)
  have hq : 0 ≤ q₂ := h.nonneg
  have hkd' : 5 ≤ K*d := hkd
  linarith only [hrb, ht, mul_le_mul_of_nonneg_right hkd' hq]

end SphericalCovering.AngularLoss
