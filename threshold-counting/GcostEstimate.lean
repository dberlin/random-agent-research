module

public import GcostVector
public import GuardSparse2SetupBound

@[expose] public section

/-! Assembly of each conditional estimate, including enumeration, denominator setup,
projection, clipping and normalization. All calls are uniform over the pinned words. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open ProjectionGuard.Sparse2
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

lemma estimate_core (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ) {ν : D → Bool → ℚ}
    (hw : ∀ j b, scalarBits (ν j b) ≤ T) (o : ProductPanel.Order (OrdinaryKeys L E)) :
    let r := cestA L E θ β τ sparse ν (perCall_pos (realRows L) hx) o (rowSupport (realRows E)) rfl (PanelInput.spec L E θ β τ)
    r.cost ≤ ((height T d)^40)^65 ∧ ∀ y, Fits (r.val y) (((height T d)^40)^65) := by
  let U := (height T d)^40
  have hu0 : height T d ≤ U := Nat.le_self_pow (by decide) _
  have ht := (height_ge d h.two).trans hu0
  have hu := h.two.trans ht

  have hk := h.labels.trans ht
  let hd := perCall_pos (realRows L) hx
  have hc z a := vec_bound h p sparse hx hw z a
  have hw' := fun (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) => wt_bound h hw z a
  have wu : T^20 ≤ U := (le_height d h.two (by decide)).trans hu0
  have nu : T^190 ≤ U := (le_height d h.two (by decide)).trans hu0
  have reads : pinReads (Fintype.card ι) (Fintype.card D) ≤ T^20 := by
    have : Fact (2 ≤ T) := ⟨h.two⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have := pw_of_le h.rows
    have := pw_of_le h.cols
    exact Pw.bound1 T _ h.two (by decide)
  let H := SparseDiff.ofRowSparse (realRows L) (realRows E) sparse
  refine rosterEstimate_bound o (ordinaryEntry L E θ β τ sparse ν hd (rowSupport (realRows E)) rfl (PanelInput.spec L E θ β τ)) hu (order_size h H o) hk ?_ ?_ ?_
  · intro z a
    exact makeEntry_bound hu (reads.trans wu) ((hw' z a).1.trans wu)
      ((neg_bound h z a).trans nu) (hc z a).1
  · exact fun z a => (hw' z a).2.mono wu
  · exact fun z a y => (hc z a).2 y

/-- Construct row supports by testing rational entries for zero. -/
def csupports (E : ι → D → ℚ) := ctotal (∅ : Finset D) fun i => do
  let nz ← ctotal false (fun j => do
    tick (opCost (E i j) 0)
    pure (decide (E i j ≠ 0)))
  tick ((Fintype.card D + 2)^2)
  pure (univ.filter fun j => nz j)

lemma csupports_val : (csupports E).val = rowSupport (realRows E) := by
  funext i
  ext j
  simp [csupports, rowSupport, realRows]

omit [DecidableEq K] in
lemma csupports_cost (h : Budget L E θ β τ μ ε T) : (csupports E).cost ≤ T^30 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  have := pw_of_le h.cols
  have := pw_of_le (le_refl T)
  refine (ctotal_cost _ _ (c := Fintype.card D * (opB T + 1) + (Fintype.card D + 2)^2) fun i => ?_).trans ?_
  · refine bind_add_le _ _ (ctotal_cost _ _ fun j => ?_) ?_
    · simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero]
      exact opCost_fits ((fits_E i j).mono h.gdata_le) Fits.zero
    · simp
  · exact Pw.bound1 T _ h.two (by decide)

/-- Materialize a pin mask by taking the union of *stored* supports. The
per-key cubic setup allowance includes the selected rows' table lookups. -/
def rowPins (L E : ι → D → ℚ) (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)
    (rows : ι → Finset D) (eq : rows = rowSupport (realRows E)) :
    SparseDiff (realRows L) (realRows E) d where
  pin I := I.val.biUnion rows
  pin_card := by subst rows; exact (SparseDiff.ofRowSparse _ _ sparse).pin_card
  sparse := by subst rows; exact (SparseDiff.ofRowSparse _ _ sparse).sparse

def setupFromRows (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ)
    (rows : ι → Finset D) (eq : rows = rowSupport (realRows E)) :
    Counted ({δ : ℚ // 0 < δ} × ProductPanel.Order (OrdinaryKeys L E) × PanelInput ι D K) :=
  let a := cprepare L E θ β τ (rowPins L E sparse rows eq) hx
  let same : rowPins L E sparse rows eq = SparseDiff.ofRowSparse (realRows L) (realRows E) sparse :=
    by subst rows; rfl
  cast (congrArg (fun H : SparseDiff (realRows L) (realRows E) d =>
    Counted ({δ : ℚ // 0 < δ} × ProductPanel.Order (Sparse2Key H) × PanelInput ι D K)) same) a

lemma setupFromRows_eq (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ)
    (rows : ι → Finset D) (eq : rows = rowSupport (realRows E)) :
    setupFromRows L E θ β τ sparse hx rows eq =
      cprepare L E θ β τ (SparseDiff.ofRowSparse (realRows L) (realRows E) sparse) hx := by
  subst rows
  rfl

abbrev runSize (T d : ℕ) := ((height T d)^40)^66

def guardedRun (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (μ : D → Bool → ℚ)
    (hx : 0 < ξ) : PrefixRun D (K → Bool) := fun s x => do
  let rows := csupports E
  tick rows.cost
  let p := setupFromRows L E θ β τ sparse hx rows.val csupports_val
  tick p.cost
  cestA L E θ β τ sparse (GuardList.fixed μ s x) p.val.1.property p.val.2.1 rows.val csupports_val p.val.2.2

lemma guardedRun_val (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ)
    (s : Finset D) (x : D → Bool) :
    (guardedRun L E θ β τ sparse μ hx s x).val = prefixLawX L E θ β τ sparse μ hx s x :=
  by
    simp only [guardedRun, bind_val, setupFromRows_eq, csupports_val, cprepare_val]
    exact cestA_val L E θ β τ sparse (GuardList.fixed μ s x)
      (perCall_pos (realRows L) hx)
      (sparseKeyOrder (SparseDiff.ofRowSparse (realRows L) (realRows E) sparse))

lemma guardedRun_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ) :
    EstimateBound (guardedRun L E θ β τ sparse μ hx) (runSize T d) := by
  let H := SparseDiff.ofRowSparse (realRows L) (realRows E) sparse
  have he (s : Finset D) (x : D → Bool) := estimate_core h p sparse hx
    (ν := GuardList.fixed μ s x) (pin_scalar h.two h.weights s (restrictBits s x)) (sparseKeyOrder H)
  have ht := pow_ge (h.two.trans (height_ge d h.two)) (show 0 < 40 by decide)
  have hh : height T d ≤ (height T d)^40 := Nat.le_self_pow (by decide) _
  constructor
  · intro s x
    simp only [guardedRun, bind_cost, tick_cost, setupFromRows_eq, csupports_val, cprepare_val]
    have hr := (csupports_cost h).trans ((le_height d h.two (by decide)).trans hh)
    refine (Nat.add_le_add hr (Nat.add_le_add ((cprepare_cost h p H hx).trans hh)
      (he s x).1)).trans ?_
    rw [← Nat.add_assoc]
    have : Fact (2 ≤ (height T d)^40) := ⟨ht⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have := pw_of_le (le_refl ((height T d)^40))
    exact Pw.bound1 _ _ ht (by decide)
  · intro s x o
    simp only [guardedRun, bind_val, setupFromRows_eq, csupports_val, cprepare_val]
    exact ((he s x).2 o).mono (Nat.pow_le_pow_right (by omega) (by decide))

end
end ThresholdCounting.Gcost
