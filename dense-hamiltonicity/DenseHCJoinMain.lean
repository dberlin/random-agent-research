module

public import DenseHCJoinScale
public import DenseHCJoinBound
public import DenseHCJoinExact

@[expose] public section

namespace DenseHC.Join
open Filter

/-- The two classes of vertices have the labeled degrees of the complete
    bipartite graph, even under the maximum possible connectivity promise. -/
theorem connected_hamiltonicity {σ ε : ℝ} (positive : 0 < σ) (ed : EDLower σ)
    (pos : 0 < ε) (small : ε < 1/2) (u : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let t := threshold ε n
      (1/2 - ε) * n ≤ (t : ℝ) ∧
      ∃ G : DGraph (Fin n), Legal u G ∧ Profile t G ∧ Connected t G ∧ ¬Connected (t+1) G ∧
        ∀ s : ℕ, HardClass u t G s ∨ HardEdges u t G s →
          c * (n : ℝ)^2 * (Nat.log 2 n : ℝ)^σ ≤ s := by
  obtain ⟨D,hd,horders⟩ := orders pos small
  have hk : 1 ≤ D^2 * areaFactor := Nat.mul_pos (by positivity) areaFactor_pos
  obtain ⟨c,hc,hscale⟩ := transfer_at_scale positive ed hk
  refine ⟨c,hc,?_⟩
  filter_upwards [horders,hscale] with n hn hs
  obtain ⟨enough,h,hh,ht,total,size⟩ := hn
  obtain ⟨w,hw,fit,_,lower⟩ := hs
  have hard := hard_at_order hh ht hw (shrink hd size fit) u
  rw [total] at hard
  obtain ⟨G,legal,profile,conn,reduce⟩ := hard
  have room : threshold ε n + 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  refine ⟨enough,G,legal,profile,conn,profile.upper legal room,?_⟩
  rintro s (hfull|hpacked)
  · exact lower s (reduce s hfull)
  · exact lower s (reduce s hpacked.matrix)

end DenseHC.Join
