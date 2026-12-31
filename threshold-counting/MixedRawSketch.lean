module
public import MixedRawReads
public import MixedRawTransport
public import MixedSketchClock

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted ProductPanel Sketch

variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

/-- Each slice contains exactly one `mixedBatch`. Count the stored visits
    at its actual doubled input, including the two weight comparisons.
    The change of threshold in sliceInput has no effect on the mask list. -/
noncomputable def slice (j : ℕ) (u : Fin n → Bool) (l : ℕ) : Counted ℚ := do
  tick (visits (double P j u l) dOrder)
  cSlice P O q jo τ ht j u l

private def factor (X : ℕ) := (X^50)^8*X

private lemma factor_pow (X : ℕ) : factor X = X^401 := by
  calc
    _ = X^(50*8+1) := by unfold factor; rw [pow_succ X (50*8),pow_mul]
    _ = _ := congrArg (fun t : ℕ => X^t) (show 50*8+1 = 401 by decide)

private lemma slice_scale {X a b : ℕ} (big : 2 ≤ X) (fee : a ≤ (X^50)^8) (first : 0 < b) :
    a+b ≤ factor X*b := by
  have pos : 0 < X := by omega
  have large : 1 ≤ (X^50)^8 := Nat.one_le_pow _ _ (by positivity)
  have room : a+1 ≤ factor X := by
    exact (show a+1 ≤ (X^50)^8*2 by omega).trans (Nat.mul_le_mul_left _ big)
  calc
    _ ≤ (a+1)*b := by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ first) _
    _ ≤ _ := Nat.mul_le_mul_right _ room

private lemma priced (j : ℕ) (u : Fin n → Bool) (l : ℕ) (hj : j ≤ n) (hl : l ≤ 2*j) :
    Within (factor (msize P q τ)) (slice P O q jo ht j u l) (cSlice P O q jo τ ht j u l) := by
  have x := dSz_le P q ht j u l (by omega) hj
  have bound : (double P j u l).normSize q ≤ msize P q τ ^ 50 := by
    unfold MixedInput.mixedSize at x
    omega
  refine ⟨rfl,slice_scale (msize_two P q τ) (visits_le _ dOrder q bound) ?_⟩
  have step : 0 < (sliceNumbers τ j l).cost := by
    simp only [sliceNumbers,bind_cost,cmul_cost]
    exact lt_of_lt_of_le (show 0 < opCost τ τ by unfold opCost; positivity) (Nat.le_add_right _ _)
  change 0 < (doubleReads (P.normSize q) n + (sliceNumbers τ j l).cost) + _
  exact step.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

lemma charge (j : ℕ) (u : Fin n → Bool) (l : ℕ) (hj : j ≤ n) (hl : l ≤ 2*j) :
    Within (msize P q τ ^ 401) (slice P O q jo ht j u l) (cSlice P O q jo τ ht j u l) := by
  rw [← factor_pow]
  exact priced P O q jo ht j u l hj hl

noncomputable def basis := csketch (slice P O q jo ht) τ

private lemma combine {α : Type} (X e : ℕ) {a b : Counted α}
    (sim : Within (factor X) a b) (old : b.cost ≤ X^e) :
    a.cost ≤ X^(e+401) := by
  rw [Nat.add_comm,pow_add,← factor_pow]
  exact sim.2.trans (Nat.mul_le_mul_left _ old)

/-- Original mixed input, no doubled width certificates or rank advice.
    `mParity_sketch` therefore applies to this very list of query rows. -/
theorem raw_sketch (read : P.ReadBound ordUnit q R) (one : τ ≤ 1) :
    let z := basis P O q jo ht
    z.val = mSketch P O q τ ht ∧ z.cost ≤ msize P q τ ^ (mSketchExpo O d q + 401) := by
  have big := msize_two P q τ
  have pos : 0 < msize P q τ := by omega
  have sim := Within.sketch (A := factor (msize P q τ)) (Nat.succ_le_of_lt (by unfold factor; positivity))
    (priced P O q jo ht) τ
  refine ⟨sim.1.trans (cmSketch_val P O q jo τ ht),?_⟩
  exact combine (msize P q τ) (mSketchExpo O d q) sim (cmSketch_cost P O q jo read ht one)

end ThresholdCounting.Mixed.Raw
