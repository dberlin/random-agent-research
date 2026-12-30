module

public import DenseHCScale
public import DenseHCEdges

@[expose] public section

namespace DenseHC
open Filter

/-- The same legal labeled graph works for both adjacency encodings.
    Volume counts ordered arcs, twice the edge count in symmetric inputs. -/
theorem volume_bound {σ : ℝ} (hσ : 0 < σ) (ed : EDLower σ)
    {u : Bool} {K : ℕ} (hK : 1 ≤ K) (family : SquareRootFamily u K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G : DGraph (Fin n), Legal u G ∧
      n^2 ≤ 8*K*volume G ∧ ∀ s : ℕ, (OnDegrees u G s ∨ EdgeCircuit u G s) →
      c * (n : ℝ)^2 * (Nat.log 2 n : ℝ)^σ ≤ s := by
  obtain ⟨c,hc,h⟩ := transfer_at_scale hσ ed hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨w,hw,fit,area,lower⟩ := hn
  obtain ⟨G,hg,hd,reduce⟩ := dense_at_order family hw fit area
  refine ⟨G,hg,hd,?_⟩
  rintro s (hfull|hedge)
  · exact lower s (reduce s hfull)
  · exact lower s (reduce s hedge.matrix)

end DenseHC
