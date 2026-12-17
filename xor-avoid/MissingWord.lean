module
public import SquareGrid
public import Spectrum
@[expose] public section

/-! Factorization lower bound for distributions with decaying polynomial moments.
A single index z denotes a possible output; a single index i denotes a character. -/
namespace MissingWord
noncomputable section
open Finset Polynomial
variable {X I U Z : Type} [Fintype X] [Fintype I] [Fintype U] [Fintype Z] [DecidableEq X]

/-- At least one of the two factor energy bounds must fail if the spectral tail
is small enough to preserve the gap on the three calibration points. -/
theorem planted_bound {S : Finset ℝ} {H : ℝ → ℝ} {ε L τ k m r h G ρ : ℝ} {d : ℕ}
    (bands : Bands S H ε L τ k m r) (hh : 0 < h)
    (room : ∀ x ∈ S, ∃ a : ℝ, h ≤ |a| ∧
      ∀ j : ℕ, j < d+1 → x + a * ((j:ℝ)+1)^2 ∈ S)
    (sep : (k - 2) * (48 * L / h * (m - k)) + (r - 2) * (48 * L / h * (r - m)) < τ)
    (W : I → X → ℝ) (μ : X → ℝ) (o : Ortho W μ)
    (support : I → ℕ) (t : Z → I → ℝ[X]) (deg : ∀ z i, (t z i).natDegree ≤ support i)
    (hρ : 0 ≤ ρ) (tail : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x ∈ S →
      ∀ z i, d < support i → |(t z i).eval x| ≤ ρ)
    (A B : Z → U → X → ℝ)
    (a : ∀ z, ∑ u, ∑ x, μ x * (A z u x * A z u x) ≤ G)
    (b : ∀ z, ∑ u, ∑ x, μ x * (B z u x * B z u x) ≤ G)
    (law : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x ∈ S → H x =
      ∑ z, ∑ y, ∑ w, kernel W (fun i => (t z i).eval x) y w * pair (A z) (B z) y w) :
    ε < Fintype.card Z * (G * ρ) := by
  by_contra! small
  let c (z : Z) := coeff W (A z) (B z)
  have cost (z : Z) : ∑ i, |c z i| ≤ G := spectral_budget W μ o _ _ (a z) (b z)
  apply not_le.mpr sep
  apply grid_gap bands (square_smooth bands.nonneg hh room) _ (truncate_degree d support c t deg)
  intro x hx
  rw [law x hx]
  simp only [diagonalize]
  exact (truncate_error d support c t hρ cost (tail x hx)).trans small

/-- Comparing the planted sums at zero and one to their common base law.
The default probability has already been included in `a` and `b`. -/
theorem calibration {a b H₀ H₁ good success failure : ℝ}
    (pa : 0 < a) (pb : 0 < b) (valid : good * success ≤ a * H₀)
    (invalid : b * H₁ ≤ failure) (gap : a * failure < b * (good * success)) : H₁ < H₀ := by
  apply lt_of_mul_lt_mul_left _ (mul_nonneg pa.le pb.le)
  linarith [mul_le_mul_of_nonneg_left valid pb.le, mul_le_mul_of_nonneg_left invalid pa.le]

#print axioms planted_bound
#print axioms calibration
end
end MissingWord
