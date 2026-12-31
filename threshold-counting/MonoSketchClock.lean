module

public import MonoSketch
public import MixedSketchClock
public import MonoClockSolve

@[expose] public section

/-!
# Theorem 4 in the succinct monomial model: the closed bit cost

`Sketch.sketch` is instrumented here with the clocked monomial solver `CFrac.ctables`, and the
whole charge is bounded by

  `(L + ⌈1/τ⌉)^(981020 · 2^(max 1 d))`,

where `L = mL` is the monomial input length of the comparison (the `2n` coordinates of the
doubled instance, the threshold, and for every monomial one cell, its exponent list and the
binary length of its coefficient) together with the encoding of `τ`.

Only the reading of the summands changes from the table model: the generic parts of the
instrumented program (`Sketch.csketch`) and the polynomial bookkeeping of the mixed track
(`Mixed.slice_arith`, `Mixed.size_arith`, `Mixed.sketch_arith`, `Mixed.tol_fits`,
`Mixed.ceil_tol_le`, `Mixed.floor_two_div_sq`, `Mixed.thr_bits`) are reused verbatim.
-/


namespace ThresholdCounting.MonoSketch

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

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
  (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-! ### Sizes -/

lemma msize_two (τ : ℚ) : 2 ≤ msize P θ τ := by unfold msize mL; omega

lemma mn_le (τ : ℚ) : n ≤ msize P θ τ := by unfold msize mL; omega

lemma mL_le (τ : ℚ) : mL P θ ≤ msize P θ τ := by unfold msize; omega

/-- The Theorem 1 input length used for one call. -/
def mLv (τ : ℚ) (j : ℕ) : ℕ := 40 * mL P θ + j + scalarBits (tol τ j)

lemma mLv_two (τ : ℚ) (j : ℕ) : 2 ≤ mLv P θ τ j := by unfold mLv mL; omega

/-- **The `CFrac` of one call.** -/
@[reducible] def mG (j : ℕ) (u : Fin n → Bool) (l : ℕ) (τ : ℚ) :
    CFrac (fun _ : Pair n => Bool) (max 1 d) (fun _ : Slot => Fin P.length ⊕ Pair n)
      (thresholds θ l) (tVtot P θ l) (monoCq (mLv P θ τ j)) :=
  tFrac c P θ hd j u l (mLv P θ τ j)
    (by unfold mLv mL; omega)
    (by have := mlen_le P; unfold mLv mL; omega)
    (fun m => by have := mlen_le P; have := mpow_le P m; unfold mLv mL; omega)
    (fun m => by have := mlen_le P; have := mco_le P m; unfold mLv mL; omega)

lemma mG_frac (j : ℕ) (u : Fin n → Bool) (l : ℕ) (τ : ℚ) :
    (mG c P θ hd j u l τ).frac = terms c P hd j u := rfl

lemma mG_widths (j : ℕ) (u : Fin n → Bool) (l : ℕ) (τ : ℚ) :
    (mG c P θ hd j u l τ).widths =
      inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) := rfl

/-- The whole input charge of one call is at most the fiftieth power of `L + ⌈1/τ⌉`. -/
theorem mSz_le {τ : ℚ} (hτ : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n)
    (hj : j ≤ n) :
    mLv P θ τ j + ⌈1 / tol τ j⌉₊ +
      PanelCost.size (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ≤
      msize P θ τ ^ 50 := by
  set X := msize P θ τ with hX
  have hX2 : 2 ≤ X := msize_two P θ τ
  have hL0 : mL P θ ≤ X := mL_le P θ τ
  have hsτ : scalarBits τ ≤ X := by rw [hX]; unfold msize; omega
  have hE : ⌈1 / τ⌉₊ ≤ X := by rw [hX]; unfold msize; omega
  have hn : n ≤ X := mn_le P θ τ
  have hsb : scalarBits (tol τ j) ≤ 2 * (2 * scalarBits τ + 16 * (2 * n + 1) + 1) :=
    (Mixed.tol_fits j n hj).bits
  have hceil := Mixed.ceil_tol_le hτ j n hj
  have hB : PanelCost.size
      (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ≤
      (300 * mL P θ + 2) ^ 4 := by
    have hcard : (univ : Finset Slot).card = 4 := rfl
    have h : ∀ s ∈ (univ : Finset Slot),
        inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) s + 2 ≤
        300 * mL P θ + 2 := by
      intro s _
      have h1 := t_width_le c P θ hd j u l s
      have h2 := tV_le P θ l s
      have h3 := tVtot_le P θ l hl
      omega
    calc PanelCost.size (inputBits (withThreshold (terms c P hd j u) (thresholds θ l)))
        = ∏ s, (inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) s + 2) := rfl
      _ ≤ (300 * mL P θ + 2) ^ (univ : Finset Slot).card := prod_le_pow_card _ _ _ h
      _ = (300 * mL P θ + 2) ^ 4 := by rw [hcard]
  have harith := Mixed.size_arith (X := X) (L0 := mL P θ) (sτ := scalarBits τ)
    (E := ⌈1 / τ⌉₊) (n := n) hX2 hL0 hsτ hE hn
  unfold mLv
  omega

/-! ### One instrumented slice -/

/-- The number of words returned by one call. -/
abbrev mOut (j : ℕ) (u : Fin n → Bool) (l : ℕ) {τ : ℚ} (hτ : 0 < τ) : ℕ :=
  (mG c P θ hd j u l τ).mcount (pairOrder n) ordSlot (tol_pos hτ j)

/-- One slice, instrumented: the clocked Theorem 1 solver on the doubled monomial instance
(which returns the list together with the four answers on each of its words), the two event
counts, and their difference. -/
def cmSlice {τ : ℚ} (hτ : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ) : Counted ℚ :=
  withSlice hτ θ (mL P θ) n j l fun _ heps a ha => do
    ((ha.symm ▸ mG c P θ hd j u l τ : CFrac (fun _ : Pair n => Bool) (max 1 d)
        (fun _ : Slot => Fin P.length ⊕ Pair n) a (tVtot P θ l) (monoCq (mLv P θ τ j))).ctables (fairLaw (I := Pair n)) (fun _ => bools)
      (pairOrder n) ordSlot (slotJ P) heps).readout fun m R => do
      let cp ← csumN (fun a => do
          tick (m + 32)
          pure (if plusEvent a then 1 else 0))
        ((List.finRange m).map R.2)
      let cm ← csumN (fun a => do
          tick (m + 32)
          pure (if minusEvent a then 1 else 0))
        ((List.finRange m).map R.2)
      let fp ← cdiv (cp : ℚ) ((m : ℕ) : ℚ)
      let fm ← cdiv (cm : ℚ) ((m : ℕ) : ℚ)
      let g ← cneg fm
      cadd fp g

theorem cmSlice_val {τ : ℚ} (hτ : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ) :
    (cmSlice c P θ hd hτ j u l).val =
      sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j) := by
  have hans : ∀ k, ((mG c P θ hd j u l τ).ctables (fairLaw (I := Pair n)) (fun _ => bools)
      (pairOrder n) ordSlot (slotJ P) (tol_pos hτ j)).val.2 k =
      answers4 c P θ hd j u l ((solverCall c P θ hd j u l (tol τ j) (tol_pos hτ j)).1 k) := by
    intro k
    funext i
    rw [((mG c P θ hd j u l τ).ctables_val (fairLaw (I := Pair n)) (fun _ => bools)
      (pairOrder n) ordSlot (slotJ P) (tol_pos hτ j)).2 k i]
    rfl
  simp only [cmSlice, withSlice_eq, SizedRun.readout_eq, bind_val]
  exact difference_val (solverCall c P θ hd j u l (tol τ j) (tol_pos hτ j)).1
    (answers4 c P θ hd j u l) ((mG c P θ hd j u l τ).ctables (fairLaw (I := Pair n)) (fun _ => bools)
      (pairOrder n) ordSlot (slotJ P) (tol_pos hτ j)).val.2 hans

/-- The exponent of one clocked call. -/
abbrev mSliceExpo (d : ℕ) : ℕ := 931000 * 2 ^ (max 1 d)

theorem cmSlice_cost {τ : ℚ} (hτ : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ)
    (hl : l ≤ 2 * n) (hj : j ≤ n) :
    (cmSlice c P θ hd hτ j u l).cost ≤ msize P θ τ ^ (mSliceExpo d + 50000) ∧
      Fits (cmSlice c P θ hd hτ j u l).val (msize P θ τ ^ 13303) := by
  set X := msize P θ τ with hXdef
  have hX2 : 2 ≤ X := msize_two P θ τ
  set Sz := mLv P θ τ j + ⌈1 / tol τ j⌉₊ +
    PanelCost.size (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) with hSzdef
  have hSz : Sz ≤ X ^ 50 := mSz_le c P θ hd hτ j u l hl hj
  have hL2 : 2 ≤ mLv P θ τ j := mLv_two P θ τ j
  have hcard : Fintype.card (Pair n) ≤ mLv P θ τ j := by
    have : Fintype.card (Pair n) = 2 * n := by simp [Fintype.card_sum, two_mul]
    unfold mLv mL; omega
  have hko : (ordSlot : Order Slot).items.length ≤ mLv P θ τ j := by
    have : (ordSlot : Order Slot).items.length = 4 := rfl
    unfold mLv mL; omega
  have hlet : ∀ _i : Pair n, (bools).items.length ≤ mLv P θ τ j := by
    intro _
    have : (bools).items.length = 2 := rfl
    unfold mLv mL; omega
  have hwt : ∀ (i : Pair n) (x : Bool), scalarBits (fairLaw (I := Pair n) i x) ≤ mLv P θ τ j := by
    intro i x
    have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by decide) 1
    have : scalarBits (fairLaw (I := Pair n) i x) = 3 := by norm_num [fairLaw, scalarBits, h2]
    unfold mLv mL; omega
  have hjs : ∀ s : Slot, (slotJ P s).items.length ≤ mLv P θ τ j := by
    intro s
    have h := slotJ_length P s
    have h2 := mlen_le P
    unfold mLv mL; omega
  have hlen : (termOrder ordSlot (slotJ P)).items.length ≤ mLv P θ τ j := by
    rw [termOrder_length]
    have h : ∀ s : Slot, (slotJ P s).items.length + 1 = P.length + 2 * n + 1 := by
      intro s; rw [slotJ_length]
    have h2 := mlen_le P
    have e : (ordSlot.items.map fun s => (slotJ P s).items.length + 1).sum =
        4 * (P.length + 2 * n + 1) := by
      simp only [Sketch.ordSlot, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, h]
      ring
    rw [e]
    unfold mLv mL; omega
  have heps : scalarBits (tol τ j) ≤ mLv P θ τ j := by unfold mLv; omega
  have hV : tVtot P θ l ≤ mLv P θ τ j ^ 2 := by
    have h := tVtot_le P θ l hl
    have h2 : mLv P θ τ j ≤ mLv P θ τ j ^ 2 := Nat.le_self_pow (by decide) _
    unfold mLv at h2 ⊢
    omega
  -- the solver
  have c1 : ((mG c P θ hd j u l τ).ctables (fairLaw (I := Pair n)) (fun _ => bools) (pairOrder n) ordSlot
      (slotJ P) (tol_pos hτ j)).cost ≤ X ^ mSliceExpo d := by
    have h := (mG c P θ hd j u l τ).cost_le (fairLaw (I := Pair n)) (fun _ => bools) (pairOrder n) ordSlot
      (slotJ P) (tol_pos hτ j) (mLv P θ τ j) hL2 hcard hko hlet hwt hjs hlen heps hV
      (t_widths_sum_le c P θ hd j u l) (monoCq_le _ hL2)
    refine h.trans ?_
    calc Sz ^ (18620 * 2 ^ max 1 d) ≤ (X ^ 50) ^ (18620 * 2 ^ max 1 d) :=
          Nat.pow_le_pow_left hSz _
      _ = X ^ mSliceExpo d := by rw [← pow_mul]; congr 1; ring
  -- the length of the list
  have hm : mOut c P θ hd j u l hτ ≤ X ^ 13300 := by
    have h := (mG c P θ hd j u l τ).mcount_le (pairOrder n) ordSlot (slotJ P)
      (tol_pos hτ j) (mLv P θ τ j) hL2 hcard hko hlen heps hV
      (t_widths_sum_le c P θ hd j u l) (monoCq_le _ hL2)
    exact length_price (a := 266) (b := 50) h hSz (by decide)
  have prep := Mixed.slice_setup_le hX2 (mL_le P θ τ)
    (mn_le P θ τ) hj hl (τ := τ)
    (by rw [hXdef]; unfold msize; omega)
  have pos : 1 ≤ mSliceExpo d := Nat.mul_pos (by decide : 0 < 931000) Nat.one_le_two_pow
  simp only [cmSlice,withSlice_eq,SizedRun.readout_eq,bind_cost,bind_val]
  exact charge_read hX2 pos prep c1 hm ((mG c P θ hd j u l τ).ctables (fairLaw (I := Pair n)) (fun _ => bools)
      (pairOrder n) ordSlot (slotJ P) (tol_pos hτ j)).val.2

/-! ### The instrumented algorithm and the closed bound -/

/-- The exponent of the whole parity recovery. -/
abbrev mSketchExpo (d : ℕ) : ℕ := 981020 * 2 ^ (max 1 d)

/-- **The clocked solver of the monomial model, as a `SliceClock`.** -/
def mClock {τ : ℚ} (hτ : 0 < τ) :
    SliceClock c P θ hd τ hτ (msize P θ τ ^ (mSliceExpo d + 50000)) (msize P θ τ ^ 13303) where
  run := cmSlice c P θ hd hτ
  val j u l := cmSlice_val c P θ hd hτ j u l
  cost j u l hj hl := (cmSlice_cost c P θ hd hτ j u l (by omega) hj).1
  fits j u l hj hl := by
    have h := (cmSlice_cost c P θ hd hτ j u l (by omega) hj).2
    rwa [cmSlice_val] at h

/-- **The instrumented algorithm of Theorem 4 in the monomial model.** -/
def cmsketch {τ : ℚ} (hτ : 0 < τ) : Counted (List (Row n)) :=
  csketch (cmSlice c P θ hd hτ) τ

theorem cmsketch_val {τ : ℚ} (hτ : 0 < τ) :
    (cmsketch c P θ hd hτ).val = sketch c P θ hd τ hτ :=
  csketch_val (mClock c P θ hd hτ)

theorem cmsketch_cost {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (cmsketch c P θ hd hτ).cost ≤ msize P θ τ ^ mSketchExpo d := by
  refine (csketch_cost (mClock c P θ hd hτ) hτ1).trans ?_
  set X := msize P θ τ with hXdef
  have hX2 : 2 ≤ X := msize_two P θ τ
  have hn : n ≤ X := mn_le P θ τ
  have hE : ⌈1 / τ⌉₊ ≤ X := by rw [hXdef]; unfold msize; omega
  set S := X ^ (mSliceExpo d + 50000) with hSdef
  have hR3 : ⌊2 / τ ^ 2⌋₊ ≤ X ^ 3 := by
    have h := Mixed.floor_two_div_sq τ hτ
    have h2 : 2 * ⌈1 / τ⌉₊ ^ 2 ≤ 2 * X ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)
    have h3 : 2 * X ^ 2 ≤ X ^ 3 := by
      calc 2 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 3 := by rw [← pow_succ']
    omega
  have hsτ : scalarBits τ ≤ X := by rw [hXdef]; unfold msize; omega
  have ht5 : scalarBits (3 * τ ^ 2 / 4) ≤ X ^ 5 := by
    have h := Mixed.thr_bits τ
    have h14 : (14 : ℕ) ≤ X ^ 4 := Mixed.const_le_pow hX2 (by norm_num)
    have h2 : 14 * X ≤ X ^ 4 * X := Nat.mul_le_mul_right _ h14
    have h3 : X ^ 4 * X = X ^ 5 := by rw [← pow_succ]
    omega
  have hE1 : 1 ≤ mSliceExpo d := by
    have h2 : 1 ≤ 2 ^ max 1 d := Nat.one_le_two_pow
    show 1 ≤ 931000 * 2 ^ max 1 d
    omega
  have harith := Mixed.sketch_arith (X := X) (E := mSliceExpo d) (S := S)
    (nn := n) (R0 := ⌊2 / τ ^ 2⌋₊) (t := scalarBits (3 * τ ^ 2 / 4))
    hX2 hE1 hn hR3 ht5 (le_of_eq hSdef) (searchThreshold_cost hX2 hsτ)
  refine harith.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) hX2) ?_)
  show 931000 * 2 ^ max 1 d + 50020 ≤ 981020 * 2 ^ max 1 d
  rw [show 981020 = 931000 + 50020 from rfl, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow) _

/-- The density is nonnegative by definition, not an extra strict-coverage assumption.
Positive tolerance rules out zero density and zero rank, hence every sum is represented. -/
theorem positive_coverage {τ : ℚ} (hτ : 0 < τ) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (h : Promise c P θ τ X Y δ r) :
    0 < δ ∧ 0 < r ∧ ∀ s, ((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).Nonempty := by
  have ht : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hdens : 0 < δ := h.density.lt_of_ne fun e => by
    have hpos := ht.trans_le h.tolerance
    rw [← e,zero_pow (by decide : 2 ≠ 0),zero_div] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hdens,h.rank_pos hτ,fun s => Finset.card_pos.mp ?_⟩
  have hp := (mul_pos hdens (by positivity : (0 : ℝ) < 2^n)).trans_le (h.representations s)
  exact_mod_cast hp

/-- **Theorem 4, closed, in the succinct monomial model.**  `f` is the sign of one comparison
`P(X) ≥ θ` on `n` bits (or signs), where `P` is an explicit list of monomials of degree at most
`d` -- the input of Theorem 1 in its succinct form -- and `0 < τ ≤ 1` is rational.  Under the
rank-and-density promise, which is *not* an input and is not tested, the instrumented algorithm
`cmsketch` returns exactly `Sketch.sketch`, a minimum nonadaptive parity sketch of `f`: a
reduced echelon list of query labels whose common kernel is the period space of `f`, whose
answers determine `f`, with the decoder pinning the nonpivot variables to zero, and of minimum
length among all parity families determining `f`.  Its charge is at most
`(L + ⌈1/τ⌉)^(981020 · 2^(max 1 d))`, where `L = mL` is the monomial input length of the
comparison and includes the encoding of `τ`. -/
theorem monomial_parity_sketch_bit_cost {τ : ℚ} (hτ : 0 < τ) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (promise : Promise c P θ τ X Y δ r) :
    (Reduced (sketch c P θ hd τ hτ) ∧
      (∀ z, Ker (sketch c P θ hd τ hτ) z ↔ ∀ x, signOf c P θ (sh x z) = signOf c P θ x) ∧
      (∀ x y, (∀ pr ∈ sketch c P θ hd τ hτ, dotZ pr.2 x = dotZ pr.2 y) →
        signOf c P θ x = signOf c P θ y) ∧
      (∀ x, signOf c P θ (place (sketch c P θ hd τ hτ) fun q => dotZ q x) = signOf c P θ x) ∧
      (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
        (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → signOf c P θ x = signOf c P θ y) →
        (sketch c P θ hd τ hτ).length ≤ Fintype.card M ∧
        2 ^ (sketch c P θ hd τ hτ).length ≤
          (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
        (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
          A.mulVec (fun i => if y i then 1 else 0) → signOf c P θ x = signOf c P θ y) →
        (sketch c P θ hd τ hτ).length ≤ A.rank)) ∧
    (cmsketch c P θ hd hτ).val = sketch c P θ hd τ hτ ∧
    (cmsketch c P θ hd hτ).cost ≤ msize P θ τ ^ (981020 * 2 ^ (max 1 d)) :=
  ⟨parity_sketch hd τ hτ X Y δ r promise, cmsketch_val c P θ hd hτ,
    cmsketch_cost c P θ hd hτ (promise.tau_le_one hτ)⟩

end ThresholdCounting.MonoSketch
