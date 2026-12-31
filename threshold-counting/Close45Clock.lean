module

public import Close45Sketch
public import MixedSketchClock
public import Clock2Tables

@[expose] public section

/-!
# Theorem 4: the closed bit cost

The algorithm `rsketch` of `Close45Sketch.lean` is instrumented here with the clocked Theorem 1
solver `ProductPanel.ctables` of `Clock2Tables.lean`, and the whole charge is bounded by

  `(L + ⌈1/τ⌉)^(981020 · 2^(max 1 d))`,

where `L = rL` is the input length of the comparison (the `2n` coordinates, the threshold, and
for every table one cell, its scope size and the binary lengths of its entries) together with
the encoding of `τ`, as the paper's "`L` includes the encoding of `τ`".

The generic parts of the instrumented program (`Sketch.csearch`, `Sketch.cmassEst`,
`Sketch.celimFrom`) and the polynomial bookkeeping of the mixed track (`Mixed.slice_arith`,
`Mixed.size_arith`, `Mixed.sketch_arith`, `Mixed.tol_fits`, `Mixed.ceil_tol_le`,
`Mixed.floor_two_div_sq`, `Mixed.thr_bits`) are reused verbatim.
-/


namespace ThresholdCounting.Close45

open Finset ProductPanel Sketch Counted Mixed

private def tally (m : ℕ) (rows : List (Slot → Bool)) (p : (Slot → Bool) → Bool) : Counted ℕ :=
  csumN (fun a => do tick (m+32); pure (if p a then 1 else 0)) rows

private def difference {m : ℕ} (answers : Fin m → Slot → Bool) : Counted ℚ := do
  let rows := (List.finRange m).map answers
  let cp ← tally m rows plusEvent
  let cm ← tally m rows minusEvent
  let fp ← cdiv (cp : ℚ) (m : ℚ)
  let fm ← cdiv (cm : ℚ) (m : ℚ)
  let g ← cneg fm
  cadd fp g

private lemma difference_val {I : Type} {A : I → Type} {m : ℕ} (D : Fin m → Word A)
    (f : Word A → Slot → Bool) (answers : Fin m → Slot → Bool) (h : ∀ k, answers k = f (D k)) :
    (difference answers).val = eventFrequency D (plusEvent ∘ f) - eventFrequency D (minusEvent ∘ f) := by
  have freq (p : (Slot → Bool) → Bool) :
      ((tally m ((List.finRange m).map answers) p).val : ℚ) / (m : ℚ) = eventFrequency D (p ∘ f) := by
    simp only [tally,csumN_val,bind_val,pure_val,eventFrequency_card,List.map_map,sum_finRange]
    simp only [Function.comp_apply,h,← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [difference,bind_val,cdiv_val,cneg_val,cadd_val,freq,sub_eq_add_neg]

private lemma tally_cost {X m : ℕ} (hx : 2 ≤ X) (hm : m ≤ X^13300)
    (rows : List (Slot → Bool)) (hl : rows.length = m) (p : (Slot → Bool) → Bool) :
    (tally m rows p).cost ≤ X^39910 ∧ Fits ((tally m rows p).val : ℚ) (X^13300) := by
  have h := (indicator_sum_le rows p).trans (hl.le.trans hm)
  refine ⟨?_, Fits.natLe (by simp only [tally,csumN_val,bind_val,pure_val]; exact h)⟩
  have cost := csumN_cost (fun a => do tick (m+32); pure (if p a then 1 else 0)) rows
    (c:=m+32) (G:=X^13300) (fun _ _ => by simp) (h.trans Nat.lt_two_pow_self.le)
  rw [hl] at cost
  exact cost.trans (pw_mono hx (pw_mul hm (eventReads_le hx hm)) (by decide : 13300+26610 ≤ 39910))

private lemma difference_cost {X m : ℕ} (hx : 2 ≤ X) (hm : m ≤ X^13300)
    (answers : Fin m → Slot → Bool) :
    (difference answers).cost ≤ X^39910+(X^39910+(X^26608+(X^26608+(X^26610+X^26610)))) ∧
    Fits (difference answers).val (X^13303) := by
  let rows := (List.finRange m).map answers
  have hl : rows.length = m := by simp [rows]
  obtain ⟨cp,fp⟩ := tally_cost hx hm rows hl plusEvent
  obtain ⟨cm,fm⟩ := tally_cost hx hm rows hl minusEvent
  have f := Fits.natLe hm
  have widen := pw_mono hx (pw_add hx (le_refl (X^13300)) (le_refl (X^13300)))
    (by decide : max 13300 13300 + 1 ≤ 13301)
  have a := (fp.div f).mono widen
  have b := (fm.div f).mono widen
  have div := pw_mono hx (opB_le_pow hx (le_refl (X^13300))) (by decide : 2*13300+8 ≤ 26608)
  have add := pw_mono hx (opB_le_pow hx (le_refl (X^13301))) (by decide : 2*13301+8 ≤ 26610)
  simp only [difference,bind_cost,cadd_cost,cdiv_cost,cneg_cost,bind_val,cdiv_val,cneg_val,cadd_val]
  refine ⟨Nat.add_le_add cp (Nat.add_le_add cm (Nat.add_le_add ((opCost_fits fp f).trans div)
    (Nat.add_le_add ((opCost_fits fm f).trans div) (Nat.add_le_add ((opCost_fits b Fits.zero).trans add)
      ((opCost_fits a b.neg).trans add))))), (a.add b.neg).mono ?_⟩
  exact pw_mono hx (pw_add hx (pw_add hx (le_refl (X^13301)) (le_refl (X^13301)))
    (show 1 ≤ X^0 by simp)) (by decide : max (max 13301 13301 + 1) 0 + 1 ≤ 13303)

private lemma length_price {m S X a b c : ℕ} (hm : m ≤ S^a) (hs : S ≤ X^b) (h : b*a = c) :
    m ≤ X^c := hm.trans ((Nat.pow_le_pow_left hs a).trans_eq (by rw [← pow_mul,h]))

private lemma charge_read {X A m start fee : ℕ} (hx : 2 ≤ X) (ha : 1 ≤ A)
    (hs : start ≤ X^64) (hf : fee ≤ X^A) (hm : m ≤ X^13300) (answers : Fin m → Slot → Bool) :
    start + (fee + (difference answers).cost) ≤ X^(A+50000) ∧
      Fits (difference answers).val (X^13303) := by
  obtain ⟨hc,fit⟩ := difference_cost hx hm answers
  exact ⟨(Nat.add_le_add hs (Nat.add_le_add hf
    ((hc.trans (Nat.le_add_left _ (X^14801))).trans (Nat.le_add_left _ (X^26600))))).trans
    (slice_arith hx ha),fit⟩

lemma sum_map_const {α : Type} (l : List α) (k : ℕ) : (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

section Size
variable {n d : ℕ} {Jt : Type}
  (T : Jt → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) (jo : Order Jt)

/-- The literal size of the tables: one cell, the scope size and the entries of each. -/
def rA0 : ℕ := (jo.items.map fun j => 1 + ((T j).scope.card + (T j).bits)).sum

/-- The input length `L` of the comparison: the `2n` coordinates of the doubled instance, the
threshold, the tables, plus two. -/
def rL : ℕ := 2 * n + scalarBits θ + rA0 T jo + 2

/-- `L + ⌈1/τ⌉`, with the encoding of `τ` included in `L`. -/
def rsize (τ : ℚ) : ℕ := rL T θ jo + scalarBits τ + ⌈1 / τ⌉₊

lemma rsize_two (τ : ℚ) : 2 ≤ rsize T θ jo τ := by
  unfold rsize rL; omega

lemma rn_le (τ : ℚ) : n ≤ rsize T θ jo τ := by
  unfold rsize rL; omega

lemma rL_le (τ : ℚ) : rL T θ jo ≤ rsize T θ jo τ := by unfold rsize; omega

lemma dIO_length : (dIO n).items.length = 2 * n := by
  rw [(dIO n).length]
  simp [Fintype.card_sum, two_mul]

/-- The Theorem 1 input length of one call. -/
lemma rtis_le {ε : ℚ} (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n) :
    tableInputSize (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (rTab T lv u) (thresholds θ l) ε ≤ 60 * rL T θ jo + scalarBits ε := by
  have hlaw : ((dIO n).items.map fun i =>
      ((bools).items.map fun x => 1 + scalarBits (fairLaw (I := Pair n) i x)).sum).sum
      = 2 * n * 8 := by
    have hinner : ∀ i : Pair n,
        ((bools).items.map fun x => 1 + scalarBits (fairLaw (I := Pair n) i x)).sum = 8 := by
      intro i
      simp only [Roster.items, bools, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num [fairLaw, scalarBits]
    rw [List.map_congr_left fun i _ => hinner i, sum_map_const, dIO_length]
  have hcard : ∀ (g : Fin n ↪ Pair n) (t : RationalTable (fun _ : Fin n => Bool) d),
      (Mixed.relabelT g t (le_max_right 1 d)).scope.card = t.scope.card :=
    fun g t => Finset.card_map _
  have hgen : ∀ g : Fin n ↪ Pair n,
      (jo.items.map fun j =>
        1 + (((Mixed.relabelT g (T j) (le_max_right 1 d) :
            RationalTable (fun _ : Pair n => Bool) (max 1 d))).scope.card +
          (Mixed.relabelT g (T j) (le_max_right 1 d)).bits)).sum = rA0 T jo := by
    intro g
    unfold rA0
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [Mixed.relabelT_bits, hcard]
  have hleft : ∀ s : Slot, (s = .left ∨ s = .right) →
      ((dJS jo s).items.map fun j =>
        1 + ((rTab T lv u s j).scope.card + (rTab T lv u s j).bits)).sum = rA0 T jo := by
    intro s hs
    rcases hs with rfl | rfl
    · exact hgen (Mixed.emInl n)
    · exact hgen (Mixed.emMix n lv)
  have hbit : ∀ s : Slot, (s = .low ∨ s = .high) →
      ((dJS jo s).items.map fun j =>
        1 + ((rTab T lv u s j).scope.card + (rTab T lv u s j).bits)).sum ≤ 2 * n * 6 := by
    intro s hs
    have hmono : ∀ (ll : List (Pair n)) (F : Pair n → ℕ), (∀ p ∈ ll, F p ≤ 6) →
        (ll.map F).sum ≤ ll.length * 6 := by
      intro ll F h
      calc (ll.map F).sum ≤ (ll.map fun _ => 6).sum := List.sum_map_mono ll F _ h
        _ = ll.length * 6 := sum_map_const ll 6
    have hgen : ∀ on : Pair n → Bool,
        ((dIO n).items.map fun k =>
          1 + (((Mixed.unitT (le_max_left 1 d) (on k) k :
              RationalTable (fun _ : Pair n => Bool) (max 1 d))).scope.card +
            (Mixed.unitT (le_max_left 1 d) (on k) k).bits)).sum ≤ 2 * n * 6 := by
      intro on
      refine le_trans (hmono _ _ fun k _ => ?_) (by rw [dIO_length])
      have h1 : ((Mixed.unitT (le_max_left 1 d) (on k) k :
          RationalTable (fun _ : Pair n => Bool) (max 1 d))).scope.card = 1 :=
        Finset.card_singleton k
      have h2 : (Mixed.unitT (le_max_left 1 d) (on k) k :
          RationalTable (fun _ : Pair n => Bool) (max 1 d)).bits ≤ 4 :=
        Mixed.unitT_bits _ _ _
      omega
    rcases hs with rfl | rfl
    · exact hgen (onBit lv u)
    · exact hgen (onBit lv u)
  have hthr : scalarBits (thresholds θ l .low) ≤ 2 * (2 * n + 1) := by
    have h : Fits ((l : ℕ) : ℚ) l := Fits.natSelf l
    have := h.bits
    simp only [thresholds]
    omega
  have hthr' : scalarBits (thresholds θ l .high) ≤ 2 * (2 * n + 2) := by
    have h : Fits (((l + 1 : ℕ) : ℕ) : ℚ) (l + 1) := Fits.natSelf (l + 1)
    have e : (((l + 1 : ℕ) : ℕ) : ℚ) = (l : ℚ) + 1 := by push_cast; ring
    rw [e] at h
    have := h.bits
    simp only [thresholds]
    omega
  have hslot : (ordSlot.items.map fun s => 1 + scalarBits (thresholds θ l s) +
      ((dJS jo s).items.map fun j =>
        1 + ((rTab T lv u s j).scope.card + (rTab T lv u s j).bits)).sum).sum ≤
      2 * (1 + scalarBits θ + rA0 T jo) + 2 * (1 + 2 * (2 * n + 2) + 2 * n * 6) := by
    have e1 := hleft .left (Or.inl rfl)
    have e2 := hleft .right (Or.inr rfl)
    have e3 := hbit .low (Or.inl rfl)
    have e4 := hbit .high (Or.inr rfl)
    have ht : thresholds θ l .left = θ := rfl
    have ht' : thresholds θ l .right = θ := rfl
    simp only [Sketch.ordSlot, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, ht, ht']
    omega
  have hko : ordSlot.items.length = 4 := rfl
  unfold tableInputSize
  rw [hlaw, dIO_length, hko]
  unfold rL
  omega

variable [Fintype Jt]

lemma rtableBits_le (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n) :
    tableBits (rTab T lv u) (thresholds θ l) ≤ 30 * rL T θ jo := by
  have hsum : tableBits (rTab T lv u) (thresholds θ l) =
      (ordSlot.items.map (tableV (rTab T lv u) (thresholds θ l))).sum :=
    (Order.sum_eq ordSlot _).symm
  have hlbits : ∀ g : Fin n ↪ Pair n,
      (∑ j : Jt, 2 * (Mixed.relabelT g (T j) (le_max_right 1 d) :
        RationalTable (fun _ : Pair n => Bool) (max 1 d)).bits) ≤ 2 * rA0 T jo := by
    intro g
    have e : rA0 T jo = ∑ j, (1 + ((T j).scope.card + (T j).bits)) := Order.sum_eq jo _
    rw [e, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Mixed.relabelT_bits]
    omega
  have hbbits : ∀ on : Pair n → Bool,
      (∑ k : Pair n, 2 * (Mixed.unitT (le_max_left 1 d) (on k) k :
        RationalTable (fun _ : Pair n => Bool) (max 1 d)).bits) ≤ 2 * n * 8 := by
    intro on
    calc (∑ k : Pair n, 2 * (Mixed.unitT (le_max_left 1 d) (on k) k :
            RationalTable (fun _ : Pair n => Bool) (max 1 d)).bits)
        ≤ ∑ _k : Pair n, 8 := sum_le_sum fun k _ => by
          have := Mixed.unitT_bits (le_max_left 1 d) (on k) k
          omega
      _ = 2 * n * 8 := by
          rw [sum_const, card_univ, smul_eq_mul]
          congr 1
          simp [Fintype.card_sum, two_mul]
  have hthr : scalarBits (thresholds θ l .low) ≤ 2 * (2 * n + 2) := by
    have h : Fits ((l : ℕ) : ℚ) l := Fits.natSelf l
    have := h.bits
    simp only [thresholds]
    omega
  have hthr' : scalarBits (thresholds θ l .high) ≤ 2 * (2 * n + 2) := by
    have h : Fits (((l + 1 : ℕ) : ℕ) : ℚ) (l + 1) := Fits.natSelf (l + 1)
    have e : (((l + 1 : ℕ) : ℕ) : ℚ) = (l : ℚ) + 1 := by push_cast; ring
    rw [e] at h
    have := h.bits
    simp only [thresholds]
    omega
  have k1 : (∑ j, 2 * (rTab T lv u Slot.left j).bits) ≤ 2 * rA0 T jo :=
    hlbits (Mixed.emInl n)
  have k2 : (∑ j, 2 * (rTab T lv u Slot.right j).bits) ≤ 2 * rA0 T jo :=
    hlbits (Mixed.emMix n lv)
  have k3 : (∑ j, 2 * (rTab T lv u Slot.low j).bits) ≤ 2 * n * 8 :=
    hbbits (onBit lv u)
  have k4 : (∑ j, 2 * (rTab T lv u Slot.high j).bits) ≤ 2 * n * 8 :=
    hbbits (onBit lv u)
  have ht1 : scalarBits (thresholds θ l Slot.left) = scalarBits θ := rfl
  have ht2 : scalarBits (thresholds θ l Slot.right) = scalarBits θ := rfl
  rw [hsum]
  simp only [Sketch.ordSlot, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, tableV]
  unfold rL
  omega

lemma rwidth_le (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n) :
    PanelCost.size (widths (rTab T lv u) (thresholds θ l)) ≤ (300 * rL T θ jo + 2) ^ 4 := by
  have hcard : (univ : Finset Slot).card = 4 := rfl
  have h : ∀ s ∈ (univ : Finset Slot), widths (rTab T lv u) (thresholds θ l) s + 2 ≤
      300 * rL T θ jo + 2 := by
    intro s _
    have h1 := width_le_tableV (rTab T lv u) (thresholds θ l) s
    have h2 := tableV_le (rTab T lv u) (thresholds θ l) s
    have h3 := rtableBits_le T θ jo lv u l hl
    omega
  calc PanelCost.size (widths (rTab T lv u) (thresholds θ l))
      = ∏ s, (widths (rTab T lv u) (thresholds θ l) s + 2) := rfl
    _ ≤ (300 * rL T θ jo + 2) ^ (univ : Finset Slot).card := prod_le_pow_card _ _ _ h
    _ = (300 * rL T θ jo + 2) ^ 4 := by rw [hcard]

/-- The whole input charge of one call is at most the fiftieth power of `L + ⌈1/τ⌉`. -/
theorem rSz_le {τ : ℚ} (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n)
    (hlv : lv ≤ n) :
    tableInputSize (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
        (rTab T lv u) (thresholds θ l) (tol τ lv) + ⌈1 / tol τ lv⌉₊ +
      PanelCost.size (widths (rTab T lv u) (thresholds θ l)) ≤ rsize T θ jo τ ^ 50 := by
  set X := rsize T θ jo τ with hX
  have hX2 : 2 ≤ X := rsize_two T θ jo τ
  have hL0 : rL T θ jo ≤ X := rL_le T θ jo τ
  have hsτ : scalarBits τ ≤ X := by rw [hX]; unfold rsize; omega
  have hE : ⌈1 / τ⌉₊ ≤ X := by rw [hX]; unfold rsize; omega
  have hn : n ≤ X := rn_le T θ jo τ
  have h1 := rtis_le T θ jo (ε := tol τ lv) lv u l hl
  have hsb : scalarBits (tol τ lv) ≤ 2 * (2 * scalarBits τ + 16 * (2 * n + 1) + 1) :=
    (Mixed.tol_fits lv n hlv).bits
  have hceil := Mixed.ceil_tol_le hτ lv n hlv
  have hB := rwidth_le T θ jo lv u l hl
  have harith := Mixed.size_arith (X := X) (L0 := rL T θ jo) (sτ := scalarBits τ)
    (E := ⌈1 / τ⌉₊) (n := n) hX2 hL0 hsτ hE hn
  omega

end Size

/-! ### One instrumented slice -/

section Clock
variable {n d : ℕ} {Jt : Type} [Fintype Jt]
  (T : Jt → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) (jo : Order Jt)

/-- One slice, instrumented: the clocked Theorem 1 solver on the doubled instance (which
returns the list together with the four answers on each of its words), the two event counts,
and their difference. -/
def cSlice (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) : Counted ℚ :=
  withSlice hτ θ (rL T θ jo) n lv l fun _ heps a _ => do
    (ctables (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      heps (rTab T lv u) a).readout fun m R => do
      let cp ← csumN (fun a => do
          tick (m + 32)
          pure (if plusEvent a then 1 else 0))
        ((List.finRange m).map R.2)
      let cm ← csumN (fun a => do
          tick (m + 32)
          pure (if minusEvent a then 1 else 0))
        ((List.finRange m).map R.2)
      let fp ← cdiv (cp : ℚ) (m : ℚ)
      let fm ← cdiv (cm : ℚ) (m : ℚ)
      let g ← cneg fm
      cadd fp g

theorem cSlice_val (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    (cSlice T θ jo τ hτ lv u l).val =
      rsliceEst T θ jo lv u l (tol τ lv) (tol_pos hτ lv) := by
  have hans : ∀ j, (ctables (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).val.2 j =
      ranswers4 T θ lv u l ((rsolverCall T θ jo lv u l (tol τ lv) (tol_pos hτ lv)).1 j) := by
    intro j
    funext i
    rw [(ctables_val (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).2 j i]
    rfl
  simp only [cSlice, withSlice_eq, SizedRun.readout_eq, bind_val]
  exact difference_val (rsolverCall T θ jo lv u l (tol τ lv) (tol_pos hτ lv)).1
    (ranswers4 T θ lv u l) (ctables (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).val.2 hans

/-- The exponent of one clocked call. -/
abbrev rSliceExpo (d : ℕ) : ℕ := 931000 * 2 ^ (max 1 d)

theorem cSlice_cost {τ : ℚ} (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ)
    (hl : l ≤ 2 * n) (hlv : lv ≤ n) :
    (cSlice T θ jo τ hτ lv u l).cost ≤ rsize T θ jo τ ^ (rSliceExpo d + 50000) ∧
      Fits (cSlice T θ jo τ hτ lv u l).val (rsize T θ jo τ ^ 13303) := by
  set X := rsize T θ jo τ with hXdef
  have hX2 : 2 ≤ X := rsize_two T θ jo τ
  set Sz := tableInputSize (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (rTab T lv u) (thresholds θ l) (tol τ lv) + ⌈1 / tol τ lv⌉₊ +
    PanelCost.size (widths (rTab T lv u) (thresholds θ l)) with hSzdef
  have hSz : Sz ≤ X ^ 50 := rSz_le T θ jo hτ lv u l hl hlv
  -- the solver
  have c1 : (ctables (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).cost ≤ X ^ rSliceExpo d := by
    have h := (tables_bit_cost (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).2
    refine h.trans ?_
    calc Sz ^ (18620 * 2 ^ max 1 d) ≤ (X ^ 50) ^ (18620 * 2 ^ max 1 d) :=
          Nat.pow_le_pow_left hSz _
      _ = X ^ rSliceExpo d := by rw [← pow_mul]; congr 1; ring
  -- the length of the list
  have hm : (outCount (dIO n) ordSlot (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)) ≤ X ^ 13300 := by
    have h := outCount_le (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)
    exact length_price (a := 266) (b := 50) h hSz (by decide)
  have prep := Mixed.slice_setup_le hX2 (rL_le T θ jo τ)
    (rn_le T θ jo τ) hlv hl (τ := τ)
    (by rw [hXdef]; unfold rsize; omega)
  have pos : 1 ≤ rSliceExpo d := Nat.mul_pos (by decide : 0 < 931000) Nat.one_le_two_pow
  simp only [cSlice,withSlice_eq,SizedRun.readout_eq,bind_cost,bind_val]
  exact charge_read hX2 pos prep c1 hm (ctables (fairLaw (I := Pair n)) (fun _ => bools) (dIO n) ordSlot (dJS jo)
      (tol_pos hτ lv) (rTab T lv u) (thresholds θ l)).val.2

/-! ### The instrumented algorithm and the closed bound -/

/-- The exponent of the whole parity recovery. -/
abbrev rSketchExpo (d : ℕ) : ℕ := 981020 * 2 ^ (max 1 d)

/-- **The instrumented algorithm of Theorem 4.** -/
def crsketch (τ : ℚ) (hτ : 0 < τ) : Counted (List (Row n)) := csketch (cSlice T θ jo τ hτ) τ

theorem crsketch_val (τ : ℚ) (hτ : 0 < τ) :
    (crsketch T θ jo τ hτ).val = rsketch T θ jo τ hτ := by
  have e : (fun lv u => (cmassEst (cSlice T θ jo τ hτ) lv u).val) = rmassEst T θ jo τ hτ := by
    funext lv u
    rw [cmassEst, csum_val, rmassEst, ← list_sum_range]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [neg_one_pow_mul, ← cSlice_val T θ jo τ hτ lv u l]
    simp only [bind_val]
    split <;> simp
  simp only [crsketch, csketch, bind_val, searchThreshold_val, celimFrom_val, csearch_val, e]
  rfl

theorem crsketch_cost {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (crsketch T θ jo τ hτ).cost ≤ rsize T θ jo τ ^ rSketchExpo d := by
  set X := rsize T θ jo τ with hXdef
  have hX2 : 2 ≤ X := rsize_two T θ jo τ
  have hn : n ≤ X := rn_le T θ jo τ
  have hE : ⌈1 / τ⌉₊ ≤ X := by rw [hXdef]; unfold rsize; omega
  set S := X ^ (rSliceExpo d + 50000) with hSdef
  set s := X ^ 13303 with hsdef
  have hslice : ∀ lv u l, lv ≤ n → l ≤ 2 * lv →
      (cSlice T θ jo τ hτ lv u l).cost ≤ S ∧
        Fits (cSlice T θ jo τ hτ lv u l).val s := by
    intro lv u l hlv hl
    have direct := cSlice_cost T θ jo hτ lv u l (by omega) hlv
    rw [← hXdef, ← hSdef, ← hsdef] at direct
    exact direct
  have hmass : ∀ lv u, lv ≤ n →
      (cmassEst (cSlice T θ jo τ hτ) lv u).cost ≤
          sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s ∧
        Fits (cmassEst (cSlice T θ jo τ hτ) lv u).val ((s + 1) * (2 * n + 1)) := by
    intro lv u hlv
    have hlen : (List.range (2 * lv + 1)).length ≤ 2 * n + 1 := by simp; omega
    have hfit : ∀ l ∈ List.range (2 * lv + 1), Fits ((do
        let v ← cSlice T θ jo τ hτ lv u l
        if l % 2 = 0 then pure v else cneg v : Counted ℚ)).val s := by
      intro l hl
      have hl' : l ≤ 2 * lv := by simpa [Nat.lt_succ_iff] using hl
      have hf := (hslice lv u l hlv hl').2
      simp only [bind_val]
      split
      · simpa using hf
      · simpa using hf.neg
    have hcost : ∀ l ∈ List.range (2 * lv + 1), ((do
        let v ← cSlice T θ jo τ hτ lv u l
        if l % 2 = 0 then pure v else cneg v : Counted ℚ)).cost ≤
          S + (2 * (s + 1) + 3) ^ 2 := by
      intro l hl
      have hl' : l ≤ 2 * lv := by simpa [Nat.lt_succ_iff] using hl
      have hc := (hslice lv u l hlv hl').1
      have hf := (hslice lv u l hlv hl').2
      simp only [bind_cost]
      split
      · simp only [pure_cost]; omega
      · simp only [cneg_cost]
        have := opCost_zero_le hf
        omega
    exact ⟨csum_cost' _ _ hlen hcost hfit, csum_fits' _ _ hlen hfit⟩
  have e : (fun lv u => (cmassEst (cSlice T θ jo τ hτ) lv u).val) = rmassEst T θ jo τ hτ := by
    funext lv u
    rw [cmassEst, csum_val, rmassEst, ← list_sum_range]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [neg_one_pow_mul, ← cSlice_val T θ jo τ hτ lv u l]
    simp only [bind_val]
    split <;> simp
  have hRl : ∀ j, j ≤ n →
      (search (fun j u => (cmassEst (cSlice T θ jo τ hτ) j u).val) (3 * τ ^ 2 / 4) j).length ≤
        ⌊2 / τ ^ 2⌋₊ := by
    intro j hj
    rw [e]
    have h := rretained_per_level (T := T) (θ := θ) jo τ hτ hτ1 j hj
    apply Nat.le_floor
    have h2 : ((2 / τ ^ 2 : ℚ) : ℝ) = 2 / (τ : ℝ) ^ 2 := by push_cast; rfl
    rw [← h2] at h
    exact_mod_cast h
  have hsc := csearch_cost (cmassEst (cSlice T θ jo τ hτ)) (3 * τ ^ 2 / 4) hRl
    (fun j u hj => (hmass j u hj).1) (fun j u hj => (hmass j u hj).2) (Fits.of_bits _) n le_rfl
  have hLlen := hRl n le_rfl
  rw [← csearch_val] at hLlen
  have he := celimFrom_cost (csearch (cmassEst (cSlice T θ jo τ hτ)) (3 * τ ^ 2 / 4) n).val []
    ⟨by simp, by simp⟩
  have he' := he.trans (Nat.mul_le_mul_right _ hLlen)
  have htot : (crsketch T θ jo τ hτ).cost ≤
      (searchThreshold τ).cost + (n + n * (2 * n * ⌊2 / τ ^ 2⌋₊ + 1 + 2 * ⌊2 / τ ^ 2⌋₊ *
        (sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s +
          (2 * (scalarBits (3 * τ ^ 2 / 4) + 1) + 2 * ((s + 1) * (2 * n + 1) + 1) + 1) ^ 2 + 1)) +
        ⌊2 / τ ^ 2⌋₊ * ((2 * n + 1) * (n + 2))) := by
    simp only [crsketch, csketch, bind_cost, searchThreshold_val]
    exact Nat.add_le_add (le_refl _) (Nat.add_le_add hsc he')
  refine htot.trans ?_
  have hR3 : ⌊2 / τ ^ 2⌋₊ ≤ X ^ 3 := by
    have h := Mixed.floor_two_div_sq τ hτ
    have h2 : 2 * ⌈1 / τ⌉₊ ^ 2 ≤ 2 * X ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)
    have h3 : 2 * X ^ 2 ≤ X ^ 3 := by
      calc 2 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 3 := by rw [← pow_succ']
    omega
  have hsτ : scalarBits τ ≤ X := by rw [hXdef]; unfold rsize; omega
  have ht5 : scalarBits (3 * τ ^ 2 / 4) ≤ X ^ 5 := by
    have h := Mixed.thr_bits τ
    have h14 : (14 : ℕ) ≤ X ^ 4 := Mixed.const_le_pow hX2 (by norm_num)
    have h2 : 14 * X ≤ X ^ 4 * X := Nat.mul_le_mul_right _ h14
    have h3 : X ^ 4 * X = X ^ 5 := by rw [← pow_succ]
    omega
  have hE1 : 1 ≤ rSliceExpo d := by
    have h2 : 1 ≤ 2 ^ max 1 d := Nat.one_le_two_pow
    show 1 ≤ 931000 * 2 ^ max 1 d
    omega
  have harith := Mixed.sketch_arith (X := X) (E := rSliceExpo d) (S := S)
    (nn := n) (R0 := ⌊2 / τ ^ 2⌋₊) (t := scalarBits (3 * τ ^ 2 / 4))
    hX2 hE1 hn hR3 ht5 (le_of_eq hSdef) (searchThreshold_cost hX2 hsτ)
  refine harith.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) hX2) ?_)
  show 931000 * 2 ^ max 1 d + 50020 ≤ 981020 * 2 ^ max 1 d
  rw [show 981020 = 931000 + 50020 from rfl, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow) _

/-- The density is nonnegative by definition, not an extra strict-coverage assumption.
Positive tolerance rules out zero density and zero rank, hence every sum is represented. -/
theorem positive_coverage {τ : ℚ} (hτ : 0 < τ) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (h : RPromise T θ τ X Y δ r) :
    0 < δ ∧ 0 < r ∧ ∀ s, ((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).Nonempty := by
  have ht : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hdens : 0 < δ := h.density.lt_of_ne fun e => by
    have hpos := ht.trans_le h.tolerance
    rw [← e,zero_pow (by decide : 2 ≠ 0),zero_div] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hdens,h.rank_pos hτ,fun s => Finset.card_pos.mp ?_⟩
  have hp := (mul_pos hdens (by positivity : (0 : ℝ) < 2^n)).trans_le (h.representations s)
  exact_mod_cast hp

/-- **Theorem 4, closed.**  `f` is the sign of one comparison `∑ⱼ Tⱼ(x) ≥ θ` on `n` bits whose
score is a sum of explicit rational tables of scope at most `d` (the model of Theorem 1), and
`0 < τ ≤ 1` is rational.  Under the rank-and-density promise — which is *not* an input, and is
not tested — the instrumented algorithm `crsketch` returns exactly `rsketch`, a minimum
nonadaptive parity sketch of `f`: a reduced echelon list of query labels whose common kernel is
the period space of `f`, whose answers determine `f`, with the decoder pinning the nonpivot
variables to zero, and of minimum length among all parity families determining `f`.  Its charge
is at most `(L + ⌈1/τ⌉)^(981020 · 2^(max 1 d))`, where `L` is the input length of the
comparison and includes the encoding of `τ`. -/
theorem parity_sketch_bit_cost {τ : ℚ} (hτ : 0 < τ) (X Y : Finset (Fin n → Bool)) (δ : ℝ)
    (r : ℕ) (promise : RPromise T θ τ X Y δ r) :
    (Reduced (rsketch T θ jo τ hτ) ∧
      (∀ z, Ker (rsketch T θ jo τ hτ) z ↔ ∀ x, rsignOf T θ (sh x z) = rsignOf T θ x) ∧
      (∀ x y, (∀ pr ∈ rsketch T θ jo τ hτ, dotZ pr.2 x = dotZ pr.2 y) →
        rsignOf T θ x = rsignOf T θ y) ∧
      (∀ x, rsignOf T θ (place (rsketch T θ jo τ hτ) fun q => dotZ q x) = rsignOf T θ x) ∧
      (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
        (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → rsignOf T θ x = rsignOf T θ y) →
        (rsketch T θ jo τ hτ).length ≤ Fintype.card M ∧
        2 ^ (rsketch T θ jo τ hτ).length ≤
          (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
        (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
          A.mulVec (fun i => if y i then 1 else 0) → rsignOf T θ x = rsignOf T θ y) →
        (rsketch T θ jo τ hτ).length ≤ A.rank)) ∧
    (crsketch T θ jo τ hτ).val = rsketch T θ jo τ hτ ∧
    (crsketch T θ jo τ hτ).cost ≤ rsize T θ jo τ ^ (981020 * 2 ^ (max 1 d)) :=
  ⟨rparity_sketch jo τ hτ X Y δ r promise, crsketch_val T θ jo τ hτ,
    crsketch_cost T θ jo hτ (promise.tau_le_one hτ)⟩

end Clock

end ThresholdCounting.Close45
