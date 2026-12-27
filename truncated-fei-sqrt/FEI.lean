module

public import Mathlib

/-! Spectral probability, influence and information. The analytic estimates
use natural logarithms; the public bit bounds divide by `Real.log 2`. -/

@[expose] public section
namespace FEI
open Finset Real
open scoped Classical
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Spectrum (n : ℕ) := Finset (Fin n) → ℝ
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def walsh (x : Cube n) (S : Finset (Fin n)) : ℝ := ∏ i ∈ S, sign (x i)

def coeff (f : Cube n → Bool) (S : Finset (Fin n)) : ℝ :=
  univ.expect fun x => sign (f x) * walsh x S

def spectrum (f : Cube n → Bool) : Spectrum n := fun S => coeff f S ^ 2

def Law (p : Spectrum n) : Prop := (∀ S, 0 ≤ p S) ∧ ∑ S, p S = 1

def marginal (p : Spectrum n) (i : Fin n) : ℝ := ∑ S : Finset (Fin n), if i ∈ S then p S else 0

def influence (p : Spectrum n) : ℝ := ∑ i, marginal p i

def info (x : ℝ) : ℝ := -log x

def entropy (p : Spectrum n) : ℝ := ∑ S, p S * info (p S)

def capped (p : Spectrum n) (M : ℝ) : Prop := ∀ S, 0 < p S → info (p S) ≤ M

def weight (p : Spectrum n) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, info (marginal p i)

def budget (p : Spectrum n) (M : ℝ) : ℝ := ∑ S, p S * min M (weight p S)

def envelope (c M x : ℝ) : ℝ := (x + √(x^2 + 4*c*M)) / 2

def kappa : ℝ := 3 * √3 / 8

end
end FEI
