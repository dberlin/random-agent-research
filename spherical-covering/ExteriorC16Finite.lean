module

public import ExteriorC16Guide
public import ExteriorC14Arithmetic

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Finset C14 Slope

/-- A monomial in S, with additional powers of Z and yZ. -/
def mixedPoly (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (T^(i-j)*series n (i+a+b) (j+b) 182 x)

def mixedPolyX (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (T^(i-j)*deriv (series n (i+a+b) (j+b) 182) x)

def expandPoly (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixedPoly n K T x i a b

def expandPolyX (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixedPolyX n K T x i a b

/-- Truncated raw residual numerators. The second is a partial x
derivative, not the derivative of N1 along the diagonal. -/
def N1 (s : Strip) (n : ℕ) (K L γ : ℝ) (k : ℕ) (H : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  L*Gseries n 182 x - (T*expandPoly n K T x k H 1 0 -
    (1-1/(n:ℝ))*√K*expandPoly n K T x k H 0 1) - series n 0 0 182 x*guide s γ T

def N2 (s : Strip) (n : ℕ) (K L γ : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  L*deriv (Gseries n 182) x - (T*expandPolyX n K T x k H 1 0 -
    (1-1/(n:ℝ))*√K*expandPolyX n K T x k H 0 1) -
    √K*expandPoly n K T x k C 1 0 - deriv (series n 0 0 182) x*guide s γ T

def N3 (n : ℕ) (K : ℝ) (k : ℕ) (C B : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  √K*expandPoly n K T x k C 0 1 - expandPoly n K T x k B 0 0

end SphericalCovering.AngularLoss.Exterior.C16
