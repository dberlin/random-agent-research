module

public import GuardSparse2Keys
public import GcostExact
public import GuardSparse2Bounds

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
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ}

/-- Use the cardinality of the signed roster (not of the pinned assignments)
for precision. The generated assignment list, including its order, is returned. -/
def cprepare (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (H : SparseDiff (realRows L) (realRows E) d) (hx : 0 < ξ) :
    Counted ({δ : ℚ // 0 < δ} × ProductPanel.Order (Sparse2Key H) × PanelInput ι D K) := do
  let W ← csumRows L E
  let lower ← cwidths W θ (dataBits_bottom W θ β τ)
  let upper ← cwidths β τ (dataBits_top W θ β τ)
  let data : PanelInput ι D K := ⟨W, fun i => (lower i).2, fun j => (upper j).2⟩
  let keys := sparseKeys H
  let o : ProductPanel.Order (Sparse2Key H) := ⟨keys.val.2, sparseKeys_nodup H, sparseKeys_all H⟩
  tick keys.cost
  tick (o.items.length * (Fintype.card D + Fintype.card ι + Fintype.card (K → Bool) + 1)^3)
  let q := cdiv ξ keys.val.1
  let positive : 0 < q.val := by
    simp only [q, keys, cdiv_val, sparseKeys_count]
    exact perCall_pos (realRows L) hx
  let δ ← (⟨⟨q.val, positive⟩, q.cost⟩ : Counted {δ : ℚ // 0 < δ})
  pure (δ, o, data)

lemma cprepare_val (H : SparseDiff (realRows L) (realRows E) d) (hx : 0 < ξ) :
    (cprepare L E θ β τ H hx).val =
      (⟨perCall (realRows L) ξ, perCall_pos (realRows L) hx⟩, sparseKeyOrder H, PanelInput.spec L E θ β τ) := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl ?_)
  · simp only [cprepare, bind_val, pure_val, cdiv_val, sparseKeys_count, perCall]
  · simp only [cprepare, bind_val, pure_val, csumRows_val, cwidths_val, PanelInput.spec]

omit [DecidableEq K] in
lemma order_size (h : Budget L E θ β τ μ ε T)
    (H : SparseDiff (realRows L) (realRows E) d) (o : ProductPanel.Order (Sparse2Key H)) :
    o.items.length ≤ (height T d)^40 := by
  rw [Order.length, ← Order.length (sparseKeyOrder H)]
  change (sparseKeys H).val.2.length ≤ _
  let X := T^(2^d)
  have hx : T ≤ X := Nat.le_self_pow (by positivity) _
  have hc : Fintype.card (Term (realRows L)) ≤ X := (card_terms (L := L)).le.trans (h.a.trans hx)
  have hkeys : (sparseKeys H).val.2.length ≤ Fintype.card (Term (realRows L)) * X := by
    rw [sparseKeys_length, ← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z _ =>
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (H.pin_card z.1)).trans (sparsePower h.a z.1)
  refine (hkeys.trans (Nat.mul_le_mul_right _ hc)).trans ?_
  rw [← pow_two]
  exact (pow_le_height d h.two (by decide)).trans (Nat.le_self_pow (by decide) _)

lemma cprepare_cost (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (H : SparseDiff (realRows L) (realRows E) d) (hx0 : 0 < ξ) :
    (cprepare L E θ β τ H hx0).cost ≤ height T d := by
  let X := T^(2^d)
  have ht : T ≤ X := Nat.le_self_pow (by positivity) _
  have hx := h.two.trans ht
  have ha := (card_terms (L := L)).le.trans h.a
  have hr : 2 ^ (d * Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))) ≤ X := by
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left ((rank_le_terms _).trans ha) d).trans
      (Nat.pow_le_pow_right ((term_pos _).trans_le ha) Nat.lt_two_pow_self.le)
  have hk : (sparseKeys H).val.2.length ≤ Fintype.card (Term (realRows L)) * X := by
    rw [sparseKeys_length, ← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z _ =>
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (H.pin_card z.1)).trans (sparsePower h.a z.1)
  have : Fact (2 ≤ X) := ⟨hx⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le ht
  have := pw_of_le (le_refl X)
  have := pw_of_le (h.rows.trans ht)
  have := pw_of_le (h.cols.trans ht)
  have := pw_of_le (h.labels.trans ht)
  have := pw_of_le (h.tests.trans ht)
  have := pw_of_le (ha.trans ht)
  have := pw_of_le hr
  have := pw_of_pow (h.data.trans (Nat.pow_le_pow_left ht _))
  have hw := ctotal2_cost (0 : ℚ) (fun i j => cadd (L i j) (E i j))
    (fun i j => opCost_fits ((fits_L i j).mono h.gdata_le) ((fits_E i j).mono h.gdata_le))
  have hc := (sparseKeys_cost H).trans (Nat.add_le_add (cterms_cost h) le_rfl)
  simp only [cprepare, bind_cost, csumRows_val, tick_cost, cdiv_cost, sparseKeys_count,
    pure_cost, Nat.add_zero]
  unfold csumRows
  rw [bind_cost, tick_cost]
  refine (Nat.add_le_add (Nat.add_le_add le_rfl hw) (Nat.add_le_add (cwidths_cost _ _ _) (Nat.add_le_add
    (cwidths_cost _ _ _) (Nat.add_le_add hc (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
      (opCost_le p.fits (Fits.natLe ha))))))).trans ?_
  exact (Pw.bound1 X _ hx (k := 250) (by decide)).trans (pow_le_height d h.two (by decide))

#print axioms cprepare_val
#print axioms cprepare_cost
#print axioms order_size
end
end ThresholdCounting.Gcost
