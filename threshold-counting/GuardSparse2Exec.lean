module

public import GcostExecGuard
public import GuardSparse2Panel

@[expose] public section

namespace ThresholdCounting.Gcost.Sparse2Exec
open Finset Counted ProductPanel ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Gcost ProjectionGuard.Sparse2
open scoped Classical
noncomputable section

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {ι D K : Type} {d : ℕ} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℝ} {θ : ι → ℚ} {e : ι → ℕ}
    (G : SparseGuard L E (realVec θ) e (fun _ => true) d)
    (W : ι → D → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)

/-- The continuation receives the actual sheet scopes. Only the certificate
identifies them with the supports defined via the projection calculation. -/
def storedTables (z : Term L) (a : G.pin z.1 → Bool) (s : ι → Finset D)
    (hs : s = G.scope z.1) :
    ∀ k : Label z.1.val K, column D k → LocalScore (fun _ : D => Bool) (max 1 d)
  | .inl i => substitute W θ (fun j => {j}) (fun _ => by simp) id
      (fun j _ _ h => h j (mem_singleton_self j)) i.val
  | .inr l => substitute β τ s (fun i => by rw [hs]; exact (G.scope_card z.1 i).trans (le_max_right ..))
      (G.patchBits z a) (fun i x y h => by
        rw [hs] at h
        have eq : restrictBits (G.scope z.1 i) x = restrictBits (G.scope z.1 i) y :=
          funext fun j => h j j.property
        simp only [SparseGuard.patchBits, eq]) l

omit [DecidableEq D] [Fintype K] [DecidableEq K] in
theorem storedTables_eq (z : Term L) (a : G.pin z.1 → Bool) (s : ι → Finset D)
    (hs : s = G.scope z.1) :
    storedTables G W β τ z a s hs = G.panelTables W β τ z a := by
  subst s
  funext k
  cases k <;> rfl

/-- **The instrumented twin of the substituted guard scores.** `cy` is the instrumented
Boolean table of the patched second layer. -/
def gscore (z : Term L) (a : G.pin z.1 → Bool)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = G.patchBits z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb)
    (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (s : ι → Finset D) (hs : s = G.scope z.1) :
    CScore (fun _ : D => Bool) (max 1 d) (column D (I := z.1.val) (K := K))
      (dataBits W θ β τ + 1) (subB n (dataBits W θ β τ) (n + cb)) where
  score := storedTables G W β τ z a s hs
  cscope := fun k => match k with
    | .inl _ => fun j => ⟨j.elim ∅ (fun u => {u}), matrixReads (dataBits W θ β τ) n⟩
    | .inr _ => fun j => ⟨j.elim ∅ s, matrixReads (dataBits W θ β τ) n⟩
  scope_val := by rintro (_ | _) j <;> rfl
  scope_cost := by rintro (_ | _) j <;> exact subB_reads _ _ _
  widthPrice := dataBits W θ β τ + 1
  width_le := subB_width _ _ _
  cval := fun k => match k with
    | .inl i => csubVal W θ (panelOrder D) cidBits i.val
    | .inr l => csubVal β τ (panelOrder ι) cy l
  val_val := by
    rw [storedTables_eq]
    rintro (i | l) j x
    · exact csubVal_val W θ (panelOrder D) cidBits (fun _ _ => rfl) i.val j x
    · exact csubVal_val β τ (panelOrder ι) cy hcy l j x
  val_cost := by
    rintro (i | l) j x
    · exact csubVal_cost W θ (panelOrder D) cidBits (rows_le_data W θ β τ).1
        ((panelOrder D).length.le.trans hD) (fun _ _ => Nat.add_le_add hD hcb) i.val
        (dataBits_bottom W θ β τ i.val) j x
    · exact csubVal_cost β τ (panelOrder ι) cy (rows_le_data W θ β τ).2
        ((panelOrder ι).length.le.trans hι) (fun x r => (hcyc x r).trans (Nat.le_add_left _ _)) l
        (dataBits_top W θ β τ l) j x
  val_abs := by
    rw [storedTables_eq]
    rintro (i | l) j x
    · exact (clear_abs W θ i.val j x).trans
        (scoreBound_le W θ i.val (dataBits_bottom W θ β τ i.val))
    · exact (clear_abs β τ l j (G.patchBits z a x)).trans
        (scoreBound_le β τ l (dataBits_top W θ β τ l))

variable (μ : D → Bool → ℚ) {δ : ℚ}

/-- **The clocked twin of `GuardPanel.run` on the substituted scores.** -/
def cguard (hδ : 0 < δ) (z : Term L) (a : G.pin z.1 → Bool)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = G.patchBits z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (s : ι → Finset D) (hs : s = G.scope z.1) (schedule : Label z.1.val K → ℕ) :=
  (gscore G W β τ z a cy hcy hcb hD hι hcyc s hs).cexecute (pinQ μ (G.pin z.1) a) (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) schedule hδ

/-- The value of the clocked call: the very word list of `GuardPanel.run`, together with the
original answers of the substituted comparisons on each of those words. -/
theorem cguard_val (hδ : 0 < δ) (z : Term L) (a : G.pin z.1 → Bool)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = G.patchBits z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (s : ι → Finset D) (hs : s = G.scope z.1) :
    (cguard G W β τ μ hδ z a cy hcy hcb hD hι hcyc s hs (panelBits W β τ θ z.1.val)).val.1 =
      (run (pinQ μ (G.pin z.1) a) (panelBits W β τ θ z.1.val) hδ (G.panelTables W β τ z a)).1 ∧
    ∀ j k, (cguard G W β τ μ hδ z a cy hcy hcb hD hι hcyc s hs (panelBits W β τ θ z.1.val)).val.2 j k =
      answers (scores (G.panelTables W β τ z a)
        ((run (pinQ μ (G.pin z.1) a) (panelBits W β τ θ z.1.val) hδ (G.panelTables W β τ z a)).1 j)) k := by
  have h := (gscore G W β τ z a cy hcy hcb hD hι hcyc s hs).cexecute_val (pinQ μ (G.pin z.1) a) (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits W β τ θ z.1.val) hδ
  simpa only [cguard, gscore, storedTables_eq, ProjectionGuard.GuardPanel.run] using h

theorem cguard_panelLaw (hδ : 0 < δ) (z : Term L) (a : G.pin z.1 → Bool)
     (cy : (D → Bool) → ι → Counted Bool)
     (hcy : ∀ x i, (cy x i).val = G.patchBits z a x i)
     {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
     (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (s : ι → Finset D) (hs : s = G.scope z.1) (v : (z.1.val → Bool) × (K → Bool)) :
    (∑ j, if decode ((cguard G W β τ μ hδ z a cy hcy hcb hD hι hcyc s hs (panelBits W β τ θ z.1.val)).val.2 j) = v then
      ((CScore.ecount (panelOrder D) (panelOrder (Label z.1.val K))
        (panelBits W β τ θ z.1.val) hδ : ℕ) : ℚ)⁻¹ else 0) =
      G.panelLaw W β τ μ hδ z a v := by
  have h := (cguard_val G W β τ μ hδ z a cy hcy hcb hD hι hcyc s hs).2
  unfold SparseGuard.panelLaw runLaw histogram
  exact Finset.sum_congr rfl fun j _ => by rw [funext (h j)]

/-- **The bit cost of the clocked guard panel call.** -/
theorem guard_execute_bit_cost (hδ : 0 < δ) (z : Term L) (a : G.pin z.1 → Bool)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = G.patchBits z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (s : ι → Finset D) (hs : s = G.scope z.1)
    {X : ℕ} (hX : execSize W θ β τ (pinQ μ (G.pin z.1) a) δ ≤ X)
    (hn : n ≤ X) (hcbL : cb ≤ X ^ 5) :
    (cguard G W β τ μ hδ z a cy hcy hcb hD hι hcyc s hs (panelBits W β τ θ z.1.val)).cost ≤
      (X + ⌈1/δ⌉₊ +
        PanelCost.size (panelBits W β τ θ z.1.val)) ^ (18620 * 2 ^ (max 1 d)) := by
  let ν := pinQ μ (G.pin z.1) a
  change execSize W θ β τ ν δ ≤ X at hX
  unfold execSize at hX
  have hdata : dataBits W θ β τ ≤ X := by omega
  have hL2 : 2 ≤ X := by omega
  have hcardD : Fintype.card D ≤ X := by omega
  have heps : scalarBits δ ≤ X := by omega
  have hD1 : Fintype.card D + 1 ≤ X := by omega
  have hi1 : Fintype.card ι + 1 ≤ X := by omega
  have hiK : Fintype.card ι + Fintype.card K ≤ X := by omega
  have hmu : ∀ j v, scalarBits (ν j v) ≤ X := by
    intro j v
    have h1 : scalarBits (ν j v) ≤ ∑ v', scalarBits (ν j v') :=
      single_le_sum (f := fun v' => scalarBits (ν j v')) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have h2 : (∑ v', scalarBits (ν j v')) ≤ ∑ j', ∑ v', scalarBits (ν j' v') :=
      single_le_sum (f := fun j' => ∑ v', scalarBits (ν j' v')) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
    exact h1.trans (h2.trans (by omega))
  refine (((gscore G W β τ z a cy hcy hcb hD hι hcyc s hs).cexecute_cost_le ν (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits W β τ θ z.1.val) hδ X hL2 ?_ ?_ ?_ ?_ ?_ ?_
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
    exact (card_mul_le_data W θ β τ).trans hdata
  · refine le_trans (sum_panelBits_le W β τ z) (hdata.trans ?_)
    exact Nat.le_self_pow (by decide) X
  · have : X + 1 ≤ X^2 := by nlinarith
    omega
  · have : Fact (2 ≤ X) := ⟨hL2⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
    have : Pw X 1 (dataBits W θ β τ) 1 0 := ⟨by simpa using hdata⟩
    have : Pw X 1 cb 5 0 := ⟨by simpa using hcbL⟩
    exact Pw.bound1 X _ hL2 (by decide)

#print axioms storedTables_eq
#print axioms cguard_val
#print axioms cguard_panelLaw
#print axioms guard_execute_bit_cost

end
end ThresholdCounting.Gcost.Sparse2Exec
