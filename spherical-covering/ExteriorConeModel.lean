module

public import ExteriorConeHermiteFields
public import ExteriorConeFieldBudget
public import ExteriorConeResidual

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Finset Real

/-- A single signed polynomial model. Only the first two moments and G
need independent seeds; all higher orders obey the mixed recurrence. -/
structure Model where
  p : ℕ → Hermite
  q : ℕ → Hermite
  y : ℕ → Hermite
  g : Hermite

namespace Model

def exactRows (n : ℕ) (K T a x : ℝ) : Model where
  p i := hermite a x (fun z => P n K T z i)
  q i := hermite a x (fun z => Q n K T z i)
  y i := hermite a x (fun z => Y n K T z i)
  g := hermite a x (angularG₀ n)

structure Close (s : Strip) (u v : Model) : Prop where
  p : ∀ i ≤ degree s, (u.p i - v.p i).norm ≤ 1/10^8
  q : ∀ i ≤ degree s, (u.q (i+1) - v.q (i+1)).norm ≤ 1/10^8
  y : ∀ i ≤ degree s, (u.y (i+1) - v.y (i+1)).norm ≤ 1/10^7
  m : (u.p 0 - v.p 0).norm ≤ 1/10^14
  n : (u.q 1 - v.q 1).norm ≤ 1/10^14
  g : (u.g-v.g).norm ≤ 1/10^14

def price (s : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) :=
  L s n K * v.g.d - T * (∑ i ∈ range (degree s+1), C16.H s n K i * (v.q (i+1)).d) +
    (1-1/(n:ℝ))*√K * (∑ i ∈ range (degree s+1), C16.H s n K i * (v.y (i+1)).d) -
    (v.p 0).d - √K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.first a x (v.q (i+1)))

def aux (s : Strip) (n : ℕ) (K a x : ℝ) (v : Model) :=
  √K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.first a x (v.y (i+1))) -
    (∑ i ∈ range (degree s+1), C16.B s n K i * Hermite.first a x (v.p i)) +
    s.b.theta*√K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.value a x (v.q (i+1)))

def loss (s : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) :=
  (Left.dhShift s:ℝ) * |T*(v.q 1).d - (1-1/(n:ℝ))*√K*(v.y 1).d| +
    0.00001*(v.p 0).d + ((Left.dcShift s:ℝ)+0.00001)*|√K*Hermite.first a x (v.q 1)|

def charge (s : Strip) (K a x : ℝ) (v : Model) :=
  0.005*|Hermite.first a x (v.p 0)| + (Left.dcShift s:ℝ)*
    |√K*(Hermite.first a x (v.y 1) + s.b.theta*Hermite.value a x (v.q 1))|

def velocity (K a x : ℝ) (v : Model) := √K * Hermite.value a x (v.q 1)

def weight (s : Strip) (n : ℕ) (K a x : ℝ) (v : Model) :=
  let m := Hermite.value a x (v.p 0)
  let d := √K*((K-1)/(1-1/(n:ℝ))-√K*x*v.velocity K a x)
  if 0 ≤ x then m else m + s.b.ap*(L s n K*Hermite.value a x v.g - 1.01*m + s.b.beta*d)

end Model
end SphericalCovering.AngularLoss.Exterior.C16.Cone
