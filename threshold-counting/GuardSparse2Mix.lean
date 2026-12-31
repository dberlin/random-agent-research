module

public import GuardSparse2Bounds
public import GuardSparse2Run

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℚ} {θ : ι → ℚ} {d T : ℕ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ ν : D → Bool → ℚ} {ε ξ : ℚ}

omit [DecidableEq ι] [DecidableEq K] [DecidableEq D] in
lemma sparseMass_bound (h : Budget L E θ β τ μ ε T) (H : SparseDiff (realRows L) (realRows E) d)
    (hw : ∀ i b, scalarBits (ν i b) ≤ T) (z : Term (realRows L)) (a : PinWords H z) :
    (sparseMass H ν z a).cost ≤ T^20 ∧ Fits (sparseMass H ν z a).val (T^20) := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have hs : (univ : Finset ↥(H.pin z.1)).card ≤ T := by
    rw [card_univ]; exact (card_coe_le _).trans h.cols
  have hf (i : H.pin z.1) := Fits.ofBits (hw i (a i))
  unfold sparseMass
  exact ⟨(cprodFin_cost _ _ (c := 3*T+4) (G := T + T*T)
    (fun _ _ => by simp only [bind_cost, tick_cost, pure_cost]; have := h.cols; omega) (fun i _ => hf i)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) hs).trans (Pw.bound1 T _ h.two (by decide)),
    (cprodFin_fits _ _ (fun i _ => hf i) hs).mono (Pw.bound1 T _ h.two (by decide))⟩

lemma sparseEstimate_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (H : SparseDiff (realRows L) (realRows E) d) (hd : 2^d ≤ T) (hx : 0 < ξ)
    (hw : ∀ j b, scalarBits (ν j b) ≤ T) (bank : SparseBank θ H)
    (o : ProductPanel.Order (Sparse2Key H)) :
    let r := sparseEstimate H β τ ν (perCall_pos (realRows L) hx) bank o (PanelInput.spec L E θ β τ)
    r.cost ≤ ((height T d)^40)^65 ∧ ∀ y, Fits (r.val y) (((height T d)^40)^65) := by
  let U := (height T d)^40
  have hu0 : height T d ≤ U := Nat.le_self_pow (by decide) _
  have ht := (height_ge d h.two).trans hu0
  have hu := h.two.trans ht

  have hk := h.labels.trans ht
  let hδ := perCall_pos (realRows L) hx

  have hc (z : Term (realRows L)) a := sparseCall_bound h p hd hx hw z (bank z.1) a
  have hm z a := sparseMass_bound h H hw z a
  have wu : T^20 ≤ U := (le_height d h.two (by decide)).trans hu0
  have nu := (sparseWeightCost_poly h.two h.rows).trans ((le_height d h.two (by decide)).trans hu0)
  have read := (sparseRoster_length L).trans (h.a.trans ht)
  refine rosterEstimate_bound o (sparseMixEntry H β τ ν hδ bank (PanelInput.spec L E θ β τ)) hu (order_size h H o) hk ?_ ?_ ?_
  · intro z a
    exact makeEntry_bound hu read ((hm z a).1.trans wu)
      ((sparseWeight_cost _ _ _).trans nu) (hc z a).1
  · exact fun z a => (hm z a).2.mono wu
  · exact fun z a y => (hc z a).2 y

#print axioms sparseMass_bound
#print axioms sparseEstimate_bound
end
end ThresholdCounting.Gcost
