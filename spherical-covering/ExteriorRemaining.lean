module

public import ExteriorCostFirst
public import ExteriorCostSecond
public import ExteriorCostThird
public import ExteriorConeRootPrice

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior

/-- Both signs of the cost comparison, without hypotheses on the analytical
parameters. The cell conditions are part of each scalar implication. -/
theorem FieldCost.verified (s : Strip) (τ x : ℝ) :
    FieldCost.Test s τ x ∧ FieldCost.Upper s τ x := by
  apply FieldCost.Grid.accept_sound
  cases s with
  | first => exact FieldCost.Grid.checkedFirst
  | second => exact FieldCost.Grid.checkedSecond
  | third => exact FieldCost.Grid.checkedThird

namespace C16

/-- Aquila (C2), expectation at the regular reference, together with the
opposite bound used for the two tails. No numerical hypothesis remains. -/
theorem root_correction {s : Strip} {n : ℕ} {K t : ℝ} (hs : s.Covers n K)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t) (he : SignedTangent.H n t = K*SignedTangent.L n t) :
    let φ := Slope.corrected hs ((profile hs).complete hs) (centerPrice s n K) (reference n K t)
    let D := diagonalCorrection n K (reference n K t) t φ.H
    (-(n:ℝ)*D ≤ s.b.delta-0.001) ∧ (n:ℝ)*D ≤ 0.4 := by
  dsimp only
  have hr := (Roots.result hs ht ht₀ he).ref (ε := bias)
    (by norm_num [bias_exact,Slope.nano]) (by norm_num [bias_exact,Slope.nano])
  rw [Slope.corrected_cost hs _ ht ht₀ he hr]
  obtain ⟨hl,hu⟩ := FieldCost.verified s (1/n) t
  exact ⟨FieldCost.cost hs ht ht₀ he hl,FieldCost.correction_upper hs ht ht₀ he hu⟩

def Remaining (n : ℕ) (K : ℝ) : Prop :=
  ∀ (s : Strip) (hs : s.Covers n K), Bounds s n K ∧
    ∀ t, t ∈ SignedTangent.band n → 0 < t → SignedTangent.H n t = K*SignedTangent.L n t →
      Cones hs t

theorem Remaining.inputs {n : ℕ} {K : ℝ} (h : Remaining n K)
    (hn : 41 ≤ n) (hk : 1 < K) (hu : 400*K ≤ 2401) : Inputs n K := by
  apply Tests.inputs _ hn hk hu
  intro s hs
  obtain ⟨b,f⟩ := h s hs
  exact ⟨b,fun t ht ht₀ he => ⟨(FieldCost.verified s _ t).1,f t ht ht₀ he⟩⟩

end C16
end SphericalCovering.AngularLoss.Exterior
