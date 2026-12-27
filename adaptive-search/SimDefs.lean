module

public import Basic

@[expose] public section

/-! Randomness of the simultaneous simulation in the proof of Theorem 2: `m` independent
copies, each a seed together with the number `N ∈ {0,…,d}` of batches it runs.
Batches are numbered from `0`; the paper's `s_r = Pr[S ≥ r]` is `survP m δ r`. -/

namespace AdaptiveSearch

open Finset

/-- `Pr[at least k batches are run] = (1 + m ∑_{ℓ<k} δ_ℓ)⁻¹`. -/
noncomputable def survP (m : ℕ) (δ : ℕ → ℝ) (k : ℕ) : ℝ := 1 / (1 + m * ∑ ℓ ∈ range k, δ ℓ)

/-- Law of the number `N ∈ {0,…,d}` of batches run by one copy. -/
noncomputable def stopLaw (m : ℕ) (δ : ℕ → ℝ) (d : ℕ) (N : Fin (d + 1)) : ℝ :=
  survP m δ N - if (N : ℕ) < d then survP m δ (N + 1) else 0

/-- Weight of the simulation randomness `ω`: independent (seed, batches run) pairs. -/
noncomputable def simWeight {σ : Type*} (q : σ → ℝ) (m : ℕ) (δ : ℕ → ℝ) (d : ℕ)
    (ω : Fin m → σ × Fin (d + 1)) : ℝ :=
  ∏ a, q (ω a).1 * stopLaw m δ d (ω a).2

/-- The scalar `U` of one copy for target batch `r`: `ℓ` is the batch of the copy's first
request of the coordinate in its original tree (any `ℓ ≥ d` if none), `N` its number of
batches run. -/
noncomputable def simU (m : ℕ) (δ : ℕ → ℝ) (r ℓ N : ℕ) : ℝ :=
  if r ≤ ℓ ∨ N < ℓ then 1
  else if N = ℓ then survP m δ ℓ / (survP m δ ℓ - survP m δ (ℓ + 1)) else 0

/-- The function `Y` of one copy (evaluated at a point; `h` is the value of its local score). -/
noncomputable def simY (m : ℕ) (δ : ℕ → ℝ) (r ℓ N : ℕ) (h : ℝ) : ℝ :=
  if ℓ = r ∧ r < N then h / survP m δ (r + 1) else 0

/-- The global score `H_{j r} = (1/m) (∏_a U_a) ∑_a Y_a` at a point. -/
noncomputable def simH {σ : Type*} (m : ℕ) (δ : ℕ → ℝ) {d : ℕ} (r : ℕ) (ell : σ → ℕ) (h : σ → ℝ)
    (ω : Fin m → σ × Fin (d + 1)) : ℝ :=
  (1 / (m : ℝ)) * (∏ a, simU m δ r (ell (ω a).1) (ω a).2) *
    ∑ a, simY m δ r (ell (ω a).1) (ω a).2 (h (ω a).1)

end AdaptiveSearch
