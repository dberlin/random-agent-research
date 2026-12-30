module

public import DenseHCFamily
public import DenseHCVolumeBound

@[expose] public section

namespace DenseHC
open Filter

/-- One dense labeled degree vector is hard for both the full Boolean matrix
    encoding and the encoding storing only admissible edge positions. -/
theorem dense_hamiltonicity {σ : ℝ} (positive : 0 < σ) (ed : EDLower σ) (u : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G : DGraph (Fin n),
      Legal u G ∧ n^2 ≤ 8 * areaFactor * volume G ∧
      ∀ s : ℕ, OnDegrees u G s ∨ EdgeCircuit u G s →
        c * (n : ℝ)^2 * (Nat.log 2 n : ℝ)^σ ≤ s :=
  volume_bound positive ed areaFactor_pos (square_root u)

end DenseHC
