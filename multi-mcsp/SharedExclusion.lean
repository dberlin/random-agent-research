module

public import SharedDomain
public import SharedObstruction

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Filter Asymptotics Multi.TwistedLadder Multi.AdjacentReversal.Histogram
open Multi.AdjacentReversal (Grid ValidCells)

variable {ι : Type*} {l : Filter ι} (P : ι → Params) {u v p a span : ι → ℕ} {C : ℕ} {c : ℝ}

/-- Theorem 12 (variable budgets). This excludes reductions on all coloured
    connected cubic graphs; no fixed-instance Uses nor scalar query trees
    are among the hypotheses. -/
theorem no_reduction
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (level : ∀ᶠ i in l, (P i).d < (P i).n/6)
    (linear : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b)
    (positive : ∀ᶠ i in l, 1 ≤ p i) (arity : ∀ᶠ i in l, 1 ≤ u i)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C*Real.logb 2 (P i).n)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (P i).n))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i)))
    (spread : (fun i => (span i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i))) :
    ∀ᶠ i in l, ∃ cell : Named (P i).n → Grid (probeExp (P i).n), ValidCells cell ∧
      IsEmpty (Reduction (P i) cell (u i) (v i) (a i) (p i) (span i)) := by
  filter_upwards [arity,no_shared P hn hc hC level linear positive width probes gates spread]
    with i hu h
  obtain ⟨cell,hcell,G,no,bad⟩ := h
  refine ⟨cell,hcell,⟨fun h => ?_⟩⟩
  obtain ⟨model⟩ := h.tests no
  exact (bad hu).false model

/-- Theorem 12 (common budget). The bound is against an arbitrary budget
    common to the whole size, including budgets not computable from n. -/
theorem no_common
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (level : ∀ᶠ i in l, (P i).d < (P i).n/6)
    (linear : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b)
    (positive : ∀ᶠ i in l, 1 ≤ p i) (arity : ∀ᶠ i in l, 1 ≤ u i)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (P i).n))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i))) :
    ∀ᶠ i in l, ∃ cell : Named (P i).n → Grid (probeExp (P i).n), ValidCells cell ∧
      IsEmpty (Common (P i) cell (u i) (a i) (p i)) := by
  have both : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n ∧
      ((0:ℕ):ℝ) ≤ C*Real.logb 2 (P i).n := by
    filter_upwards [width] with i hi
    exact ⟨hi,(Nat.cast_le.mpr (Nat.zero_le _)).trans hi⟩
  have zero : (fun _ : ι => ((0:ℕ):ℝ)) =o[l]
      (fun i => priceLimit (P i).n (P i).b (p i)) := by
    simpa only [Nat.cast_zero] using (isLittleO_zero (E' := ℝ)
      (fun i => priceLimit (P i).n (P i).b (p i)) l)
  filter_upwards [no_reduction (v := fun _ => 0) (span := fun _ => 0) P hn hc hC level linear
    positive arity both probes gates zero] with i h
  obtain ⟨cell,hcell,bad⟩ := h
  exact ⟨cell,hcell,⟨fun red => bad.false red.reduction⟩⟩

end Multi.OracleReplay
