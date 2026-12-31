module

public import SharedLimit

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Filter Asymptotics Multi.LadderRounding Multi.TwistedLadder
open Multi.AdjacentReversal Multi.AdjacentReversal.Histogram

/-- Theorem 12, shared graph-oracle obstruction, including budgets of small
    range. The cells are common to both graph tests. Neither the adaptive
    scalar row trees nor a fixed-graph circuit are supplied separately. -/
theorem no_shared {ι : Type*} {l : Filter ι} (P : ι → Params)
    {u v p a span : ι → ℕ} {C : ℕ} {c : ℝ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (level : ∀ᶠ i in l, (P i).d < (P i).n/6)
    (linear : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b)
    (positive : ∀ᶠ i in l, 1 ≤ p i)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C*Real.logb 2 (P i).n)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (P i).n))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i)))
    (spread : (fun i => (span i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i))) :
    ∀ᶠ i in l, ∃ cell : Named (P i).n → Grid (probeExp (P i).n), ValidCells cell ∧
      ∃ G : Finset (Finset (Named (P i).n)), Rejected (P i) G ∧
      (1 ≤ u i → IsEmpty (SeparatesAt (P i) cell G (u i) (v i) (a i) (p i) (span i))) := by
  have rates := eventual_small hn (fractionConstant_pos C) hc linear positive probes gates spread
  have band := adaptive_schedule (b := fun i => (P i).b) hn (by norm_num : (0:ℝ) < 3/4)
    hc hC (by
      filter_upwards [linear] with i hi
      exact ⟨hi,(show (P i).b ≤ (P i).n by have := (P i).n_eq; omega).trans
        (Nat.le_mul_of_pos_left _ (by omega))⟩) (rates.mono fun _ h => h.1) width
  filter_upwards [hn.eventually (eventually_ge_atTop (2^480493)),level,rates,band]
    with i big d hi bounds
  have even : Even (P i).n := by
    refine ⟨2*(P i).r + 3*(P i).eta,?_⟩
    unfold Params.n; omega
  obtain ⟨cell,valid,G,no,lower⟩ := shared_obstruction (P i) even big d
  obtain ⟨pb,ht,ut,vt,bt,st,scale⟩ := bounds
  exact ⟨cell,valid,G,no,fun hu => ⟨fun circuit =>
    (not_lt_of_ge hi.2) (lower hi.1.1 pb hu ht ut vt bt st scale circuit)⟩⟩

end Multi.OracleReplay
