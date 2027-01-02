module

public import ExteriorConeSnap
public import ExteriorConeLeftBridge

public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Set Real

/-- A certificate checks the Chebyshev head and tail once per row. Both
subsequent calculations use the same outward-rounded control intervals. -/
def Certified (s : Strip) : Prop :=
  ∃ p : Net, p.Valid s ∧ ∀ k < count s, ∃ w : Witness,
    envCheck s k (p.box s k) w = true ∧ cornerCheck s k (p.box s k) w = true

theorem Certified.left {s : Strip} {n : ℕ} {K t T : ℝ} (hc : Certified s)
    (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : Bounds s n K)
    (hT : T ∈ Icc (0:ℝ) 1) : Nonempty (LeftCheck hs t T) := by
  obtain ⟨p,hp,h⟩ := hc
  obtain ⟨k,hk⟩ := cover hs
  obtain ⟨w,henv,hcorn⟩ := h k hk.index
  have r := realize_net hp (realize hs ht ht₀ he hb hk (mass hs.1))
  exact ⟨checked hs ht ht₀ he hb hT hk r w henv hcorn⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
