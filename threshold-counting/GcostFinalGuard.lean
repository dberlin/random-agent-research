module

public import GcostSetup
public import GcostData

@[expose] public section

/-!
# Gluing the clocked patched answers to the clocked panel run

`GcostExecGuard.cguard` instruments `GuardPanel.run` on the substituted guard scores, with the
Boolean table of the patched second layer supplied as an instrumented oracle `cy`.
`GcostMainPatch.cpatch` is such an oracle, and its value is `Guard7.gpatchBits (Guard7.ansX ..)`,
the *perturbation-free* explicit table.  This file closes the loop: it builds the instrumented
score family directly over the explicit tables `Guard7.gtables`, so no real parameter occurs
anywhere, and it discharges every side condition of `cpatch_cost` from the input data, so the
resulting program `cguardA` takes data only.

The equality between the explicit tables and the perturbed ones is not needed here: it enters
once, in `Guard7List.gestimate_eq` / `Guard7Proj.eventually_explicit`, on the *pure* side, which
is the route `Guard7List.prefixLawX_eq` already takes.
-/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel
open ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section

variable {ι D K : Type} {d : ℕ} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K]

/-! ### Bit lengths of the explicit data -/

variable {L E : ι → D → ℚ} {θ : ι → ℚ}

omit [DecidableEq D] [Fintype D] in
theorem fits_bitQ (x : D → Bool) (j : D) : Fits (bitQ x j) 0 := by
  rw [bitQ]
  split
  · exact Fits.one
  · exact Fits.zero

/-- Binary length of an unperturbed offset. -/
def offBits (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  gdata L E θ + (gdata L E θ + 1) * Fintype.card D + 1

omit [DecidableEq D] [DecidableEq ι] in
theorem fits_offQ (x : D → Bool) (q : ι) : Fits (offQ E θ x q) (offBits L E θ) := by
  have hs : Fits (E q ⬝ᵥ bitQ x) ((gdata L E θ + 1) * Fintype.card D) := by
    refine (Fits.sum univ (fun j => E q j * bitQ x j) (n := gdata L E θ) fun j => ?_).mono ?_
    · simpa using (fits_E (E := E) (θ := θ) q j).mul (fits_bitQ x j)
    · rw [card_univ]
  exact (fits_theta (L := L) (E := E) q).sub hs

omit [DecidableEq ι] in
theorem fits_keyOff (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (p : ↥I.val) : Fits (keyOff L E θ I a p) (offBits L E θ) :=
  fits_offQ _ _

/-! ### The solver state -/

omit [DecidableEq D] [Fintype D] [Fintype ι] in
theorem indep_toList (I : IndependentSet (realRows L)) :
    LinearIndependent ℚ (fun j : ↥I.val.toList.toFinset => L j.val) := by
  have hr : LinearIndependent ℚ (fun i : I.val => L i.val) := indep_rat I.property
  rw [show I.val.toList.toFinset = I.val from Finset.toList_toFinset I.val]
  exact hr

/-- Bit length of every number stored by the clocked solver and of every offset. -/
def pbits (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  solveBits (gdata L E θ) (Fintype.card ι) (Fintype.card D) + offBits L E θ

omit [DecidableEq D] [DecidableEq ι] in
theorem gdata_le_pbits : gdata L E θ ≤ pbits L E θ := by
  unfold pbits offBits; omega

omit [DecidableEq D] [DecidableEq ι] in
theorem offBits_le_pbits : offBits L E θ ≤ pbits L E θ := by
  unfold pbits; omega

theorem fits_state (I : IndependentSet (realRows L)) (p q : ι) :
    Fits ((gsolve L I.val.toList).val.2 p q) (pbits L E θ) :=
  ((gsolve_fits (b := gdata L E θ) _ (Finset.nodup_toList _) (indep_toList I)
    (fun i k => fits_L (E := E) (θ := θ) i k)).1 p q).mono (by unfold pbits; omega)

/-! ### The charge of one clocked patched answer -/

/-- Bit bound of every operand of a clocked sign scan. -/
def pG (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  2 * pbits L E θ + (2 * pbits L E θ + 1) * Fintype.card ι
    + (2 * pbits L E θ + 1) * Fintype.card D
    + ansBits (pbits L E θ) (Fintype.card ι) (Fintype.card D)

/-- Width bound of every vector of a clocked sign scan. -/
def pW (ι D : Type) [Fintype ι] [Fintype D] : ℕ := Fintype.card ι + Fintype.card D

/-- The charge of one clocked patched answer, as a function of the data alone. -/
def pcb (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  patchCost (pbits L E θ) (pG L E θ) (pW ι D) (Fintype.card ι) (Fintype.card D)

omit [DecidableEq D] [DecidableEq ι] in
theorem one_le_pcb : 1 ≤ pcb L E θ := one_le_patchCost ..

/-- Compute the actual rational operands of the sign test, including the
selected offsets and the unselected row's constant. Recomputing the solver
per query avoids relying on any uncharged projection cache. -/
def patchCharge (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  Fintype.card ι * stepBits (gdata L E θ) (Fintype.card ι) (Fintype.card D) +
    (Fintype.card ι * (offsetB (Fintype.card ι) (Fintype.card D) (gdata L E θ) + 1) +
      (offsetB (Fintype.card ι) (Fintype.card D) (gdata L E θ) + pcb L E θ))

omit [DecidableEq D] [DecidableEq ι] in
lemma patchCharge_pos : 1 ≤ patchCharge L E θ :=
  one_le_pcb.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans
    (Nat.le_add_left _ _)))

/-- The clocked patched answer, with the solver state of the term's own row set. -/
def cpatchO (L E : ι → D → ℚ) (θ : ι → ℚ) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) (r : RowPlan E z.1.val) (x : D → Bool) (i : ι) : Counted Bool :=
  do
    let st ← gsolve L z.1.val.toList
    let offsets ← cselected L E θ z.1 a r
    let off ← coffset E θ
      (extendBits (r.masks i) (restrictBits (r.masks i) x)) i
    cpatch L z offsets st off i

theorem cpatchO_val (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (x : D → Bool) (i : ι) :
    (cpatchO L E θ z a (RowPlan.spec E z.1.val) x i).val = gpatchBits (ansX L E θ) z a x i :=
  by
    simp only [cpatchO, bind_val, cselected_val, coffset_val]
    exact cpatch_val z a x i

theorem cpatchO_cost (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (x : D → Bool) (i : ι) : (cpatchO L E θ z a (RowPlan.spec E z.1.val) x i).cost ≤ patchCharge L E θ := by
  have hr := gsolve_cost (b := gdata L E θ) (fun p q => fits_L p q) _
    (nodup_toList z.1.val) (indep_toList z.1)
  rw [length_toList] at hr
  unfold cpatchO patchCharge
  refine bind_add_le _ _ (hr.trans (Nat.mul_le_mul_right _ (card_le_univ _))) ?_
  refine bind_add_le _ _ (cselected_cost (fun p q => fits_E p q) (fun p => fits_theta p) _ _) ?_
  refine bind_add_le _ _ (coffset_cost (fun p q => fits_E p q) (fun p => fits_theta p) _ _) ?_
  rw [cselected_val, coffset_val]
  refine cpatch_cost (g := pbits L E θ) (G := pG L E θ) (W := pW ι D) z a _ x i
    (fun p q => fits_state z.1 p q) (fun p q => (fits_L p q).mono gdata_le_pbits)
    (fun y q => (fits_offQ y q).mono offBits_le_pbits) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold pG; omega
  · unfold pG; omega
  · unfold pG; omega
  · unfold pG; omega
  · unfold pW; omega
  · unfold pW; omega

/-- Outputs of the common setup. Both guards use the computed matrix and
    the two stored schedules, not a second application of `bits`. -/
structure PanelInput (ι D K : Type) where
  matrix : ι → D → ℚ
  lower : ι → ℕ
  upper : K → ℕ

def PanelInput.spec (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) :
    PanelInput ι D K := ⟨L+E, bits (L+E) θ, bits β τ⟩

/-! ### The explicit substituted scores as a `CScore` -/

variable (L E) (θ) (β : K → ι → ℚ) (τ : K → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)

/-- Substitution uses the measured scopes for all rows, including unselected rows. -/
def measuredTables (W : ι → D → ℚ) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (r : RowPlan E z.1.val) :
    ∀ k : Label z.1.val K, column D k → LocalScore (fun _ : D => Bool) (max 1 d)
  | .inl i => substitute W θ (fun j => {j}) (fun _ => by simp) id
      (fun j _ _ h => h j (mem_singleton_self j)) i.val
  | .inr l => substitute β τ r.masks (fun i => by rw [r.rows_eq]; exact (sparse i).trans (le_max_right ..))
      (gpatchBits (ansX L E θ) z a) (fun i x y h => by
        rw [r.rows_eq] at h
        have eq : restrictBits (rowSupport (realRows E) i) x = restrictBits (rowSupport (realRows E) i) y :=
          funext fun j => h j j.property
        rw [gpatchBits, gpatchBits, eq]) l

/-- **The instrumented twin of the explicit substituted guard scores.**  The Boolean table of
the patched second layer is the clocked sign scan `cpatchO`; no perturbation parameter occurs. -/
def gscoreX (W : ι → D → ℚ) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (r : RowPlan E z.1.val) :
    CScore (fun _ : D => Bool) (max 1 d) (column D (I := z.1.val) (K := K))
      (dataBits W θ β τ + 1)
      (subB (Fintype.card D + Fintype.card ι) (dataBits W θ β τ)
        (Fintype.card D + Fintype.card ι + patchCharge L E θ)) where
  score := measuredTables L E θ β τ sparse W z a r
  cscope := fun k => match k with
    | .inl _ => fun j => ⟨j.elim ∅ (fun u => {u}), matrixReads (dataBits W θ β τ) (Fintype.card D + Fintype.card ι)⟩
    | .inr _ => fun j => ⟨j.elim ∅ r.masks, matrixReads (dataBits W θ β τ) (Fintype.card D + Fintype.card ι)⟩
  scope_val := by rintro (_ | _) j <;> rfl
  scope_cost := by rintro (_ | _) j <;> exact subB_reads _ _ _
  widthPrice := dataBits W θ β τ + 1
  width_le := subB_width _ _ _
  cval := fun k => match k with
    | .inl i => csubVal W θ (panelOrder D) cidBits i.val
    | .inr l => csubVal β τ (panelOrder ι) (cpatchO L E θ z a r) l
  val_val := by
    rw [r.eq_spec]
    rintro (i | l) j x
    · exact csubVal_val W θ (panelOrder D) cidBits (fun _ _ => rfl) i.val j x
    · exact csubVal_val β τ (panelOrder ι) (cpatchO L E θ z a (RowPlan.spec E z.1.val))
        (fun x r => cpatchO_val z a x r) l j x
  val_cost := by
    rw [r.eq_spec]
    rintro (i | l) j x
    · exact csubVal_cost W θ (panelOrder D) cidBits (rows_le_data W θ β τ).1
        ((panelOrder D).length.le.trans (Nat.le_add_right _ _))
        (fun _ _ => Nat.add_le_add (Nat.le_add_right _ _) patchCharge_pos) i.val
        (dataBits_bottom W θ β τ i.val) j x
    · exact csubVal_cost β τ (panelOrder ι) (cpatchO L E θ z a (RowPlan.spec E z.1.val))
        (rows_le_data W θ β τ).2
        ((panelOrder ι).length.le.trans (Nat.le_add_left _ _))
        (fun x r => (cpatchO_cost z a x r).trans (Nat.le_add_left _ _)) l (dataBits_top W θ β τ l) j x
  val_abs := by
    rw [r.eq_spec]
    rintro (i | l) j x
    · exact (clear_abs W θ i.val j x).trans
        (scoreBound_le W θ i.val (dataBits_bottom W θ β τ i.val))
    · exact (clear_abs β τ l j (gpatchBits (ansX L E θ) z a x)).trans
        (scoreBound_le β τ l (dataBits_top W θ β τ l))

/-! ### The clocked explicit guard panel call -/

variable (μ : D → Bool → ℚ) {δ : ℚ}

/-- **The clocked twin of `GuardPanel.run` on the explicit substituted scores.** -/
def cguardA (hδ : 0 < δ) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) (r : RowPlan E z.1.val) (inputs : PanelInput ι D K) :=
  (gscoreX L E θ β τ sparse inputs.matrix z a r).cexecute μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (widths z.1.val inputs.lower inputs.upper) hδ

/-- The value of the clocked call: the word list of `GuardPanel.run` on the explicit tables,
with all the substituted answers on each of those words. -/
theorem cguardA_val (hδ : 0 < δ) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) :
    (cguardA L E θ β τ sparse μ hδ z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).val.1 =
      (run μ (panelBits (L + E) β τ θ z.1.val) hδ
        (gtables (L + E) θ β τ sparse (ansX L E θ) z a)).1 ∧
    ∀ j k, (cguardA L E θ β τ sparse μ hδ z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).val.2 j k =
      answers (scores (gtables (L + E) θ β τ sparse (ansX L E θ) z a)
        ((run μ (panelBits (L + E) β τ θ z.1.val) hδ
          (gtables (L + E) θ β τ sparse (ansX L E θ) z a)).1 j)) k := by
  have eq : (gscoreX L E θ β τ sparse (L + E) z a (RowPlan.spec E z.1.val)).score =
      gtables (L + E) θ β τ sparse (ansX L E θ) z a := by
    funext k
    cases k <;> rfl
  have h := (gscoreX L E θ β τ sparse (L + E) z a (RowPlan.spec E z.1.val)).cexecute_val μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits (L + E) β τ θ z.1.val) hδ
  rw [eq] at h
  exact h

/-- **The bit cost of the clocked explicit guard panel call.** -/
theorem cguardA_cost (hδ : 0 < δ) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val)
    {X : ℕ} (hX : execSize (L + E) θ β τ μ δ ≤ X) (hcbL : patchCharge L E θ ≤ X) :
    (cguardA L E θ β τ sparse μ hδ z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).cost ≤
      (X + ⌈1/δ⌉₊ + PanelCost.size (panelBits (L + E) β τ θ z.1.val)) ^
        (18620 * 2 ^ (max 1 d)) := by
  unfold execSize at hX
  have hdata : dataBits (L + E) θ β τ ≤ X := by omega
  have hL2 : 2 ≤ X := by omega
  have hcardD : Fintype.card D ≤ X := by omega
  have hn : Fintype.card D + Fintype.card ι ≤ X := by omega
  have heps : scalarBits δ ≤ X := by omega
  have hD1 : Fintype.card D + 1 ≤ X := by omega
  have hi1 : Fintype.card ι + 1 ≤ X := by omega
  have hiK : Fintype.card ι + Fintype.card K ≤ X := by omega
  have hmu : ∀ j v, scalarBits (μ j v) ≤ X := by
    intro j v
    have h1 : scalarBits (μ j v) ≤ ∑ v', scalarBits (μ j v') :=
      single_le_sum (f := fun v' => scalarBits (μ j v')) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have h2 : (∑ v', scalarBits (μ j v')) ≤ ∑ j', ∑ v', scalarBits (μ j' v') :=
      single_le_sum (f := fun j' => ∑ v', scalarBits (μ j' v')) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
    omega
  refine (((gscoreX L E θ β τ sparse (L + E) z a (RowPlan.spec E z.1.val)).cexecute_cost_le μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits (L + E) β τ θ z.1.val) hδ X hL2 ?_ ?_ ?_ ?_ ?_ ?_
    heps ?_ ?_ ?_)).trans (le_refl _)
  · exact hcardD
  · rw [Order.length]
    exact (card_label (K := K) z.1.val).trans hiK
  · intro _
    rw [Roster.length]
    simpa using hL2
  · exact hmu
  · intro k
    rw [Order.length]
    cases k with
    | inl i => rw [card_column_inl]; omega
    | inr l => rw [card_column_inr]; exact hi1
  · rw [Order.length]
    refine (card_sigma_column_le (D := D) (K := K) z.1.val).trans ?_
    exact (card_mul_le_data (L + E) θ β τ).trans hdata
  · refine le_trans (sum_panelBits_le (L + E) β τ z) (hdata.trans ?_)
    exact Nat.le_self_pow (by decide) X
  · have : X + 1 ≤ X^2 := by nlinarith
    omega
  · have : Fact (2 ≤ X) := ⟨hL2⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw X 1 (Fintype.card D + Fintype.card ι) 1 0 := ⟨by simpa using hn⟩
    have : Pw X 1 (dataBits (L + E) θ β τ) 1 0 := ⟨by simpa using hdata⟩
    have : Pw X 1 (patchCharge L E θ) 1 0 := ⟨by simpa using hcbL⟩
    exact Pw.bound1 X _ hL2 (by decide)

end

end ThresholdCounting.Gcost
