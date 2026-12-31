module

public import GuardSparse2Vector
public import GuardSparse2Poly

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
    {H : SparseDiff (realRows L) (realRows E) d}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ ν : D → Bool → ℚ} {ε ξ : ℚ}

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
lemma sparsePower (h : termsA L ≤ T) (I : IndependentSet (realRows L)) :
    2^(d*I.val.card) ≤ T^(2^d) := by
  have hi : 2 ^ I.val.card ≤ termsA L := by
    rw [termsA, term_card]
    exact single_le_sum (f := fun J : IndependentSet (realRows L) => 2 ^ J.val.card)
      (fun _ _ => Nat.zero_le _) (mem_univ I)
  rw [Nat.mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (hi.trans h) d).trans
    (Nat.pow_le_pow_right ((term_pos _).trans_le h) Nat.lt_two_pow_self.le)

private lemma sample_count_le {x n : ℕ} (d : ℕ) (ht : 2 ≤ T)
    (hx : x ≤ T^210) (hn : n ≤ 266) : x^n ≤ height T d := by
  refine (Nat.pow_le_pow_left hx n).trans ?_
  rw [← pow_mul]
  exact le_height d ht (by omega)

lemma sparsePanel_bounds (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (hd : 2^d ≤ T) (hx : 0 < ξ) (hw : ∀ j b, scalarBits (ν j b) ≤ T)
    (z : Term (realRows L)) (c : Compiled θ H z.1) (a : H.pin z.1 → Bool) (t : SheetAt z c a) :
    let hδ := perCall_pos (realRows L) hx
    (sparsePanel β τ ν hδ z c a t (PanelInput.spec L E θ β τ)).cost ≤ height T d ∧
      CScore.ecount (panelOrder D) (panelOrder (Label z.1.val K))
        (panelBits (L+E) β τ θ z.1.val) hδ ≤ height T d := by
  intro hδ
  have hs := (size_le_star (bits (L+E) θ) (bits β τ) z.1).trans h.star
  have hex := exec_poly_bound h p (pin_scalar h.two hw (H.pin z.1) a)
  have hc := sparsePatchCost_poly h.two h.rows h.cols hd
  have he : 1 ≤ T := by have := h.two; omega
  have ht : T ≤ T^40 := Nat.le_self_pow (by decide) _
  have hg := Sparse2Exec.guard_execute_bit_cost (explicitGuard θ H) (L+E) β τ ν hδ z a
    (sparsePatch z.1.val z.2 t.val) (sparsePatch_val θ z c.valid a _ t.property)
    (sparsePatch_pos _ _ d) (Nat.le_max_left (Fintype.card D) (Fintype.card ι))
    (Nat.le_max_right ..) (sparsePatch_cost z c.valid a _ t.property)
    (fun i => (t.val i).scope) (sheetScopes z c a t) hex
    ((max_le h.cols h.rows).trans ht)
    (hc.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right he (by decide)))
  have hn := guard_execute_length (θ := θ) (L+E) β τ (pinQ ν (H.pin z.1) a) hδ z
  have hb : T^40 + ⌈1 / perCall (realRows L) ξ⌉₊ +
      PanelCost.size (panelBits (L+E) β τ θ z.1.val) ≤ T^210 := by
    have : Fact (2 ≤ T) := ⟨h.two⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have := pw_of_le (le_refl T)
    have := pw_of_pow p.inv
    have := pw_of_le hs
    exact Pw.bound1 T _ h.two (by decide)
  refine ⟨hg.trans ((Nat.pow_le_pow_left hb _).trans (panel_exp h.two)), ?_⟩
  exact hn.trans (sample_count_le d h.two
    ((Nat.add_le_add (Nat.add_le_add hex le_rfl) le_rfl).trans hb) le_rfl)

lemma sparseCall_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (hd : 2^d ≤ T) (hx : 0 < ξ) (hw : ∀ j b, scalarBits (ν j b) ≤ T)
    (z : Term (realRows L)) (c : Compiled θ H z.1) (a : H.pin z.1 → Bool) :
    let r := sparseCall β τ ν (perCall_pos (realRows L) hx) z c a (PanelInput.spec L E θ β τ)
    r.cost ≤ (height T d)^40 ∧ ∀ y, Fits (r.val y) ((height T d)^40) := by
  let U := height T d
  have ht := height_ge d h.two
  have hu := h.two.trans ht
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl U)
  have := pw_of_le (h.tests.trans ht)
  have := pw_of_le (h.rows.trans ht)
  have := pw_of_le (h.cols.trans ht)
  have := pw_of_le (h.labels.trans ht)
  obtain ⟨hc, hn⟩ := sparsePanel_bounds h p hd hx hw z c a (c.fetch a).val
  have hn' := hn.trans (Nat.lt_two_pow_self (n := U)).le
  have := pw_of_le hn
  have hm := (card_le_univ (H.pin z.1)).trans (h.cols.trans ht)
  have hk : 2^(H.pin z.1).card ≤ U :=
    ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) (H.pin_card z.1)).trans
      (sparsePower h.a z.1)).trans
        ((pow_one _).ge.trans (pow_le_height d h.two (by decide : 1 ≤ 10000000)))
  have := pw_of_le hm
  have := pw_of_le hk
  intro r
  constructor
  · unfold r sparseCall sparseVector
    simp only [SizedRun.readout_eq]
    refine (bind_add_le _ _ (c.fetch_cost a) (bind_add_le _ _ (tick_cost _).le
      (bind_add_le _ _ hc (ctotal_cost _ _ fun _ =>
        cgHist_cost _ _ _ _ hn' (fun w => (cokA_cost _ _ w).le))))).trans ?_
    exact Pw.bound1 U _ hu (by decide)
  · intro y
    simp only [r, sparseCall, sparseVector, SizedRun.readout_eq, bind_val, ctotal_val]
    exact (cgHist_fits _ _ _ _ hn').mono (Pw.bound1 U _ hu (by decide))

#print axioms sparsePower
#print axioms sparsePanel_bounds
#print axioms sparseCall_bound
end
end ThresholdCounting.Gcost
