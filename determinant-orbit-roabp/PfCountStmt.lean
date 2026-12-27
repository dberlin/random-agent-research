module

public import Mathlib
public import CutDef
public import Pfaffian
public import PfShift
public import PfStrips
public import Entropy

@[expose] public section

/-!
# Statements of the three counting bounds for shifted pairs (subsection "Matching tests and
counting" of the paper)

These are `Prop`-valued definitions only.  They are proved in `PfCount.lean`
(`mixedBound_holds`, `sparseBound_holds`, `denseBound_holds`) and used in `PfLower.lean`.
The parameter `K0` is the trimming parameter of the paper (`10^9` there) and `n0` the size
threshold; both are existentially quantified.
-/

namespace DetOrbit

/-- The number of centers `c = 2 ⌊(a n - K₀)/2⌋`. -/
noncomputable def cntC (a : ℝ) (K0 n : ℕ) : ℕ := 2 * ⌊(a * n - K0) / 2⌋₊

/-- The rim size `r = 2 ⌊(b - a) n / 2⌋`. -/
noncomputable def cntR (a b : ℝ) (n : ℕ) : ℕ := 2 * ⌊(b - a) * n / 2⌋₊

/-- The both-dense window `m = 2 ⌊(0.70 n - K₀)/2⌋`. -/
noncomputable def cntD (K0 n : ℕ) : ℕ := 2 * ⌊((0.70 : ℝ) * n - K0) / 2⌋₊

/-- Mixed pair (sparse first, dense second), `(a, b) = (a₀, b₀)` or `(a_*, b_*)`:
`R ≥ (3/4) binom(m, c)`. -/
def MixedBound.{u} : Prop :=
  ∃ K0 n0 : ℕ, ∀ (a b : ℝ), ((a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar)) →
    ∀ n : ℕ, n0 ≤ n → Even n → ∀ (K : Type u) [Field K] (G₁ G₂ : Finset (Edge n)) (w : ℕ),
      IsShiftedE G₁ → IsShiftedE G₂ → ¬ IsDenseE G₁ → IsDenseE G₂ →
      (2 * a - a ^ 2) * pfNr n - 1 ≤ G₁.card → b ^ 2 * pfNr n - 1 ≤ G₂.card →
      CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w →
      (3 / 4 : ℝ) * ((cntC a K0 n + cntR a b n).choose (cntC a K0 n) : ℕ) ≤ w

/-- Two sparse graphs with at least `N/2 - 1` edges each (`(a, b) = (a₀, 0.74)`):
`R ≥ (3/4) binom(c, c/2) binom(r, c/2)`. -/
def SparseBound.{u} : Prop :=
  ∃ K0 n0 : ℕ, ∀ n : ℕ, n0 ≤ n → Even n → ∀ (K : Type u) [Field K] (G₁ G₂ : Finset (Edge n))
    (w : ℕ), IsShiftedE G₁ → IsShiftedE G₂ → ¬ IsDenseE G₁ → ¬ IsDenseE G₂ →
      (2 * a0 - a0 ^ 2) * pfNr n - 1 ≤ G₁.card → (2 * a0 - a0 ^ 2) * pfNr n - 1 ≤ G₂.card →
      CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w →
      (3 / 4 : ℝ) * ((cntC a0 K0 n).choose (cntC a0 K0 n / 2) *
        (cntR a0 0.74 n).choose (cntC a0 K0 n / 2) : ℕ) ≤ w

/-- Two dense graphs with at least `0.70² N - 1` edges each: `R ≥ 2^m / 4`. -/
def DenseBound.{u} : Prop :=
  ∃ K0 n0 : ℕ, ∀ n : ℕ, n0 ≤ n → Even n → ∀ (K : Type u) [Field K] (G₁ G₂ : Finset (Edge n))
    (w : ℕ), IsShiftedE G₁ → IsShiftedE G₂ → IsDenseE G₁ → IsDenseE G₂ →
      (0.70 : ℝ) ^ 2 * pfNr n - 1 ≤ G₁.card → (0.70 : ℝ) ^ 2 * pfNr n - 1 ≤ G₂.card →
      CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w →
      (2 : ℝ) ^ cntD K0 n / 4 ≤ w

end DetOrbit
