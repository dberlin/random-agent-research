module

public import ExteriorConeHermite

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite

/-- Triangular multiplication by x has norm at most 3.5 on all six domains. -/
def norm (p : Hermite) := max |p.v| (max (|p.b|/4) (|p.d|/16))

structure Domain (t u T a x : ℝ) : Prop where
  t₀ : 0 ≤ t
  t₁ : t ≤ 1/41
  u₀ : 0 ≤ u
  u₁ : u ≤ 0.06
  u₂ : u ≤ 2.45*t
  T₀ : 0 ≤ T
  T₁ : T ≤ 1
  center : |a| ≤ 3.25
  arg : |x| ≤ 3.25

def qRow (t u T a x : ℝ) (P Q : ℕ → Hermite) (m : ℕ) :=
  (1+(m:ℝ)*t) • radial t a x (Q (m+2)) -
    ((1-t) • (T • P m - u • timesX a x (P m)) +
      (m:ℝ) • ((t*T^2+u^2) • Q m - (2*t*u*T) • timesX a x (Q m)))

def yRow (t u a x : ℝ) (P Q Y : ℕ → Hermite) (k : ℕ) :=
  (1+((k:ℝ)-1)*t) • (Y (k+1) + timesX a x (Q (k+1))) - ((k:ℝ)*u) • P (k-1)

/-- Homogeneous defect equations for exact minus approximating rows. When
m=0 the coefficient of Q₀ vanishes and its value is immaterial. -/
structure Defects (D : ℕ) (t u T a x : ℝ) (P Q Y : ℕ → Hermite) : Prop where
  degree_le : D ≤ 24
  seedP : (P 0).norm ≤ 1/10^14
  seedQ : (Q 1).norm ≤ 1/10^14
  exactP : ∀ k ≤ D, P (k+1) = T • Q (k+1) + u • Y (k+1)
  rowY : ∀ k ≤ D, (yRow t u a x P Q Y k).norm ≤ 1/10^14
  rowQ : ∀ k < D, (qRow t u T a x P Q k).norm ≤ 1/10^14

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
