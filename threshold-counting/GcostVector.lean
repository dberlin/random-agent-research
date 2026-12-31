module

public import GcostPanel
public import GcostMix
public import GcostFinalEst

@[expose] public section

/-! The conditional calls, signs, and guard-success masses. Analysis of the
actual histogram does not divide by a guard-success probability. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

omit [DecidableEq K] in
lemma cori_bound (h : Budget L E θ β τ μ ε T) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) : (coriA L E θ z a (RowPlan.spec E z.1.val)).cost ≤ T^180 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  have := pw_of_le ((card_coe_le z.1.val).trans h.rows)
  have := pw_of_pow (solver_poly h.two h.rows h.cols h.gdata_le).1
  have := pw_of_pow (patch_poly h).2.1
  have := pw_of_pow (patch_poly h).2.2
  have hr := gsolve_cost (b := gdata L E θ) (fun i j => fits_L i j) _
    (nodup_toList z.1.val) (indep_toList z.1)
  rw [length_toList] at hr
  have ho (i : ↥z.1.val) :
      (corient L z.1 (keyOff L E θ z.1 a) (gsolve L z.1.val.toList).val i).cost ≤
        oriB (pbits L E θ) (pG L E θ) (pW ι D) (Fintype.card ι) :=
    corient_cost z.1 a _ i (fun p => (fits_keyOff z.1 a p).mono offBits_le_pbits)
      (fits_state z.1) (by unfold pG; omega) (by unfold pG; omega) (Nat.le_add_right _ _)
  have hc := cselected_cost (g := gdata L E θ) (fun i j => fits_E i j) (fun i => fits_theta i) z.1 a
  have := pw_of_le ((card_le_univ z.1.val).trans h.rows)
  unfold coriA
  refine (bind_add_le _ _ hr (bind_add_le _ _ (c2 := Fintype.card ↥z.1.val *
    (oriB (pbits L E θ) (pG L E θ) (pW ι D) (Fintype.card ι) + 1)) hc ?_)).trans ?_
  · rw [cselected_val]
    exact ctotal_cost _ _ ho
  exact Pw.bound1 T _ h.two (by decide)

omit [DecidableEq K] in
lemma neg_bound (h : Budget L E θ β τ μ ε T) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) : (cnegA L E θ z a (RowPlan.spec E z.1.val)).cost ≤ T^190 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have hs : (univ : Finset ↥z.1.val).card ≤ T := by
    rw [card_univ]; exact (card_coe_le _).trans h.rows
  have hf (i : ↥z.1.val) : Fits (if z.2 i = (coriA L E θ z a (RowPlan.spec E z.1.val)).val i then (1 : ℚ) else -1) 0 := by
    split; exact Fits.one; exact (Fits.one : Fits 1 0).neg
  let f (i : ↥z.1.val) : Counted ℚ := do
    tick (2 * Fintype.card ι + 4)
    pure (if z.2 i = (coriA L E θ z a (RowPlan.spec E z.1.val)).val i then 1 else -1)
  have hc := cprodFin_cost f univ (c := 2*T+4) (G := T)
    (fun _ _ => by simp only [f, bind_cost, tick_cost, pure_cost]; have := h.rows; omega)
    (fun i _ => hf i) (Nat.zero_le _) (by simp) hs
  have hv : Fits (cprodFin f univ).val T :=
    (cprodFin_fits f univ (fun i _ => hf i) hs).mono (by simp)
  unfold cnegA
  simp only [bind_cost]
  exact (Nat.add_le_add (cori_bound h z a) (Nat.add_le_add hc
    (ceqQ_cost hv (Fits.one.neg.mono (Nat.zero_le T))))).trans (Pw.bound1 T _ h.two (by decide))

omit [DecidableEq ι] [DecidableEq K] in
lemma wt_bound {ν : D → Bool → ℚ} (h : Budget L E θ β τ μ ε T)
    (hw : ∀ i b, scalarBits (ν i b) ≤ T) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) :
    (cwtA ν z a (RowPlan.spec E z.1.val)).cost ≤ T^20 ∧ Fits (cwtA ν z a (RowPlan.spec E z.1.val)).val (T^20) := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have hs : (univ : Finset ↥(keySupport (realRows E) z.1.val)).card ≤ T := by
    rw [card_univ]; exact (card_coe_le _).trans h.cols
  have hf (i : ↥(keySupport (realRows E) z.1.val)) := Fits.ofBits (hw i (a i))
  unfold cwtA
  exact ⟨(cprodFin_cost _ _ (c := 3*T+4) (G := T + T*T)
    (fun _ _ => by simp only [bind_cost, tick_cost, pure_cost]; have := h.cols; omega) (fun i _ => hf i)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) hs).trans (Pw.bound1 T _ h.two (by decide)),
    (cprodFin_fits _ _ (fun i _ => hf i) hs).mono (Pw.bound1 T _ h.two (by decide))⟩

lemma vec_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ) {ν : D → Bool → ℚ}
    (hw : ∀ j b, scalarBits (ν j b) ≤ T) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) :
    let r := cgvec L E θ β τ sparse ν (perCall_pos (realRows L) hx) z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)
    r.cost ≤ (height T d)^40 ∧ ∀ y, Fits (r.val y) ((height T d)^40) := by
  let U := height T d
  have ht := height_ge d h.two
  have hu := h.two.trans ht
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl U)
  have := pw_of_le (h.tests.trans ht)
  have := pw_of_le (h.rows.trans ht)
  have := pw_of_le (h.labels.trans ht)
  obtain ⟨hc, hn⟩ := panel_bounds h p sparse hx (pin_scalar h.two hw _ a) z a
  have hn' := hn.trans (Nat.lt_two_pow_self (n := U)).le
  have := pw_of_le hn
  have ho := (cori_bound h z a).trans (le_height d h.two (by decide))
  intro r
  constructor
  · unfold r cgvec
    simp only [SizedRun.readout_eq]
    refine (bind_add_le _ _ ho (bind_add_le _ _ hc (ctotal_cost _ _ fun _ =>
      cgHist_cost _ _ _ _ hn' (fun w => (cokA_cost _ _ w).le)))).trans ?_
    exact Pw.bound1 U _ hu (by decide)
  · intro y
    simp only [r, cgvec, SizedRun.readout_eq, bind_val, ctotal_val]
    exact (cgHist_fits _ _ _ _ hn').mono (Pw.bound1 U _ hu (by decide))

end
end ThresholdCounting.Gcost
