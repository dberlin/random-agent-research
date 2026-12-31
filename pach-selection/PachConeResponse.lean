module

public import PachConeGame
public import PachCloudTransfer
public import PachInscribed

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)

/-- Enclose all convexified color sets in one family; the supporting
inequalities extend from the points to their entire convex hulls. -/
theorem enclose_hulls (hk : 0 < k) (Y : ι → Finset (PachPoint k)) (z : PachPoint k)
    (hfull : ∀ i, (interior (convexHull ℝ (↑(Y i) : Set (PachPoint k)))).Nonempty)
    (hz : ∀ y : ι → PachPoint k, (∀ i, y i ∈ Y i) → z ∈ convexHull ℝ (Set.range y)) :
    ∃ D : ConeFamily k, ∀ i, convexHull ℝ (↑(Y i) : Set (PachPoint k)) ⊆ D.cone i := by
  obtain ⟨a,ha,hi,he⟩ := rainbow_corner_frame hk Y z hfull hz
  obtain ⟨x,hx,hcone⟩ := upper_cone_basis hk a ha hi
  refine ⟨⟨x,z,hx⟩,fun i y hy => hcone i z y ?_⟩
  intro j hj
  exact convexHull_min (t := {w | a j z ≤ a j w}) (fun w hw => he j i (Ne.symm hj) w hw)
    (convex_halfSpace_ge (a j).isLinear _) hy

/-- For every tuple of admissible laws, a single translated simplex family
captures any positive fraction strictly below the finite selection constant. -/
theorem exists_cone_response (hk : 0 < k) (C : ι → CompactColor k) {b : ℝ} (hb : 0 < b)
    (h : b < selectionConstant k) : ∃ D : ConeFamily k, b ≤ D.payoff C := by
  obtain ⟨c,hbc,hc⟩ := exists_between h
  obtain ⟨S,z,hm,hz⟩ := measure_guarantees_below hk (hb.trans hbc) hc (fun i => (C i).μ)
  have hmass (i : ι) : ENNReal.ofReal b < (C i).μ (S i) :=
    (ENNReal.ofReal_lt_ofReal_iff (hb.trans hbc)).mpr hbc |>.trans_le (hm i).2
  choose Y hY hfull hlarge using fun i => inscribed_mass (C i).μ (C i).ac (S i) (hmass i)
  obtain ⟨D,hD⟩ := enclose_hulls hk Y z hfull (fun y hy => hz y (fun i => hY i (hy i)))
  refine ⟨D,D.le_payoff C fun i => ?_⟩
  have h₁ := ENNReal.toReal_mono (measure_ne_top (C i).μ (D.cone i))
    ((hlarge i).le.trans (measure_mono (hD i)))
  rwa [ENNReal.toReal_ofReal hb.le] at h₁

theorem selectionConstant_le_response (hk : 0 < k) (C : ι → CompactColor k) :
    selectionConstant k ≤ coneResponse C := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨D,hD⟩ := exists_cone_response hk C ((coneResponse_nonneg C).trans_lt hb) hb'
  exact hb.not_ge (hD.trans (D.le_response C))

end PachSelection
