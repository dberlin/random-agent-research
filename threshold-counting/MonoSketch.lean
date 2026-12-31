module

public import MonoInput
public import SketchClock

@[expose] public section

/-!
# The summands of one Theorem 4 solver call as a `CFrac`

`Sketch.solverCall` runs `ProductPanel.solve` on the four scores of `Sketch.terms`: two
relabelled copies of the original monomial list, and the two counting comparisons built from
`bitFrac` and `zeroFrac`.  This file instruments those summands (denominator, cap, integer
numerator) and bounds all the sizes by the monomial input length `mL` of the comparison.
-/

namespace ThresholdCounting.MonoSketch
open Finset ProductPanel Sketch Counted


variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
  (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-- The coordinate order of the doubled instance. -/
abbrev pairOrder (n : ℕ) : Order (Pair n) := ordSum (ordFin n) (ordFin n)

lemma pairOrder_length : (pairOrder n).items.length = 2 * n := by
  rw [(pairOrder n).length]
  simp [Fintype.card_sum, two_mul]

/-- The summand order of one comparison. -/
abbrev slotJ (P : List (Monomial (Fin n))) : Slot → Order (Fin P.length ⊕ Pair n) :=
  fun _ => ordSum (ordFin P.length) (ordSum (ordFin n) (ordFin n))

lemma slotJ_length (s : Slot) : (slotJ P s).items.length = P.length + 2 * n := by
  rw [(slotJ P s).length]
  simp [Fintype.card_sum, two_mul]

/-! ### Instrumented reading of the summands -/

/-- Denominator of a summand. -/
def tden : ∀ (_ : Slot), (Fin P.length ⊕ Pair n) → Counted ℕ
  | .left, .inl m => ⟨(P.get m).coeff.den, P.length + scalarBits (P.get m).coeff⟩
  | .right, .inl m => ⟨(P.get m).coeff.den, P.length + scalarBits (P.get m).coeff⟩
  | .low, .inl _ => ⟨1, 1⟩
  | .high, .inl _ => ⟨1, 1⟩
  | .left, .inr _ => ⟨1, 1⟩
  | .right, .inr _ => ⟨1, 1⟩
  | .low, .inr _ => ⟨1, 1⟩
  | .high, .inr _ => ⟨1, 1⟩

/-- Numerator cap of a summand. -/
def tcap : ∀ (_ : Slot), (Fin P.length ⊕ Pair n) → Counted ℕ
  | .left, .inl m => ⟨(P.get m).coeff.num.natAbs, P.length + scalarBits (P.get m).coeff⟩
  | .right, .inl m => ⟨(P.get m).coeff.num.natAbs, P.length + scalarBits (P.get m).coeff⟩
  | .low, .inl _ => ⟨0, 1⟩
  | .high, .inl _ => ⟨0, 1⟩
  | .left, .inr _ => ⟨0, 1⟩
  | .right, .inr _ => ⟨0, 1⟩
  | .low, .inr _ => ⟨1, 1⟩
  | .high, .inr _ => ⟨1, 1⟩

/-- Fetch both monomial references, relabel the power list, and allow a
full word lookup for each reduced factor. Unary summands read both the
prefix and the paired word. -/
def tnum (j : ℕ) (u : Fin n → Bool) :
    ∀ (_ : Slot), (Fin P.length ⊕ Pair n) → (Pair n → Bool) → Counted ℤ
  | .left, .inl m, x => do
      tick (2 * P.length + 2 * (P.get m).powerSize + 2 * n * (2 * n + 2) + (P.get m).powerSize * opB (n+j))
      let r ← creduce c (pairOrder n) (relabel Sum.inl (P.get m)) x
      imulc (P.get m).coeff.num r
  | .right, .inl m, x => do
      tick (2 * P.length + 2 * (P.get m).powerSize + 2 * n * (2 * n + 2) + (P.get m).powerSize * opB (n+j))
      let r ← creduce c (pairOrder n) (relabel (mixMap j) (P.get m)) x
      imulc (P.get m).coeff.num r
  | .low, .inl _, _ => ⟨0, 1⟩
  | .high, .inl _, _ => ⟨0, 1⟩
  | .left, .inr _, _ => ⟨0, 1⟩
  | .right, .inr _, _ => ⟨0, 1⟩
  | .low, .inr k, x => ⟨if onBit j u k && x k then 1 else 0, 3*n + 4 + opB (n+j)⟩
  | .high, .inr k, x => ⟨if onBit j u k && x k then 1 else 0, 3*n + 4 + opB (n+j)⟩

lemma tden_val (j : ℕ) (u : Fin n → Bool) (s : Slot) (t : Fin P.length ⊕ Pair n) :
    (tden P s t).val = (terms c P hd j u s t).den := by
  cases s <;> cases t <;> rfl

lemma tcap_val (j : ℕ) (u : Fin n → Bool) (s : Slot) (t : Fin P.length ⊕ Pair n) :
    (tcap P s t).val = (terms c P hd j u s t).cap := by
  cases s <;> cases t <;> rfl

lemma tnum_val (j : ℕ) (u : Fin n → Bool) (s : Slot) (t : Fin P.length ⊕ Pair n)
    (x : Pair n → Bool) :
    (tnum c P j u s t x).val = (terms c P hd j u s t).num.value x := by
  cases s <;> cases t <;>
    simp only [tnum, bind_val, imulc_val, creduce_val, terms] <;> rfl

/-! ### The bit budget -/

/-- Per-summand bit cost. -/
def tcost (l : ℕ) (s : Slot) : Option (Fin P.length ⊕ Pair n) → ℕ
  | none => scalarBits (thresholds θ l s)
  | some (.inl m) => match s with
      | .left => scalarBits (P.get m).coeff
      | .right => scalarBits (P.get m).coeff
      | _ => 0
  | some (.inr _) => match s with
      | .low => 1
      | .high => 1
      | _ => 0

lemma tcost_bound (j : ℕ) (u : Fin n → Bool) (l : ℕ) (s : Slot)
    (o : Option (Fin P.length ⊕ Pair n)) :
    (withThreshold (terms c P hd j u) (thresholds θ l) s o).den *
      ((withThreshold (terms c P hd j u) (thresholds θ l) s o).cap + 1) ≤
      2 ^ tcost P θ l s o := by
  match o with
  | none => exact scalarBits_bound (thresholds θ l s)
  | some (.inl m) =>
      cases s
      · exact scalarBits_bound (P.get m).coeff
      · exact scalarBits_bound (P.get m).coeff
      · exact le_of_eq rfl
      · exact le_of_eq rfl
  | some (.inr k) =>
      cases s
      · exact le_of_eq rfl
      · exact le_of_eq rfl
      · exact le_of_eq rfl
      · exact le_of_eq rfl

/-- The bit budget of one comparison. -/
def tV (l : ℕ) (s : Slot) : ℕ := ∑ o, tcost P θ l s o

/-- The bit budget of the whole call. -/
def tVtot (l : ℕ) : ℕ := ∑ s, tV P θ l s

lemma tV_le (l : ℕ) (s : Slot) : tV P θ l s ≤ tVtot P θ l :=
  single_le_sum (f := tV P θ l) (fun _ _ => Nat.zero_le _) (mem_univ s)

lemma t_cd_le (j : ℕ) (u : Fin n → Bool) (l : ℕ) (s : Slot) :
    commonDen (withThreshold (terms c P hd j u) (thresholds θ l)) s ≤ 2 ^ tV P θ l s :=
  commonDen_bound _ s _ (tcost_bound c P θ hd j u l s)

lemma t_sb_le (j : ℕ) (u : Fin n → Bool) (l : ℕ) (s : Slot) :
    scoreBound (withThreshold (terms c P hd j u) (thresholds θ l)) s ≤ 2 ^ tV P θ l s :=
  scoreBound_bound _ s _ (tcost_bound c P θ hd j u l s)

lemma t_width_le (j : ℕ) (u : Fin n → Bool) (l : ℕ) (s : Slot) :
    inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) s ≤ tV P θ l s := by
  have h := Nat.log_mono_right (b := 2) (t_sb_le c P θ hd j u l s)
  rw [Nat.log_pow (by decide)] at h
  exact h

lemma t_widths_sum_le (j : ℕ) (u : Fin n → Bool) (l : ℕ) :
    (∑ s, inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) s) ≤ tVtot P θ l := by
  unfold tVtot
  exact sum_le_sum fun s _ => t_width_le c P θ hd j u l s

lemma t_thr_bits (l : ℕ) (s : Slot) : scalarBits (thresholds θ l s) ≤ tV P θ l s := by
  unfold tV
  exact single_le_sum (f := tcost P θ l s) (fun _ _ => Nat.zero_le _) (mem_univ none)

/-! ### The `CFrac` of one call -/

/-- Store the two reindexed supports from their actual exponent lists.
The count rows have singleton scopes even where the row value is zero. -/
def tscope (j : ℕ) : Slot → (Fin P.length ⊕ Pair n) → Counted (Finset (Pair n))
  | .left, .inl m => do
    tick (P.length + (P.get m).powerSize + (P.get m).powerSize * opB (n+j))
    scannedScope c (pairOrder n) (relabel Sum.inl (P.get m))
  | .right, .inl m => do
    tick (P.length + (P.get m).powerSize + (P.get m).powerSize * opB (n+j))
    scannedScope c (pairOrder n) (relabel (mixMap j) (P.get m))
  | .low, .inr k | .high, .inr k => ⟨{k},1⟩
  | _, _ => ⟨∅,1⟩

/-- **The summands of one Theorem 4 call as a `CFrac`.** -/
@[reducible] def tFrac (j : ℕ) (u : Fin n → Bool) (l L : ℕ)
    (hprefix : n+j ≤ L) (hn : 2 * n + P.length + 2 ≤ L)
    (hpow : ∀ m : Fin P.length, 2 * n + P.length + (P.get m).powerSize + 2 ≤ L)
    (hco : ∀ m : Fin P.length, P.length + scalarBits (P.get m).coeff ≤ L) :
    CFrac (fun _ : Pair n => Bool) (max 1 d) (fun _ : Slot => Fin P.length ⊕ Pair n)
      (thresholds θ l) (tVtot P θ l) (monoCq L) where
  frac := terms c P hd j u
  cscope := tscope c P j
  scope_val s t := by
    cases s <;> cases t <;> first | rfl | exact scannedScope_val c (pairOrder n) _
  scope_cost s t := by
    have one : 1 ≤ monoCq L := by unfold monoCq; omega
    have row (g : Fin n → Pair n) (m : Fin P.length) :
        P.length + (P.get m).powerSize + (P.get m).powerSize * opB (n+j) +
          (scannedScope c (pairOrder n) (relabel g (P.get m))).cost ≤ monoCq L := by
      have hm := hpow m
      have hprefixCost : (P.get m).powerSize * opB (n+j) ≤ (L+1)*opB L := by
        unfold opB
        gcongr; omega
      have hp : (relabel g (P.get m)).powerSize = (P.get m).powerSize := by
        simp [relabel, Monomial.powerSize, Function.comp_def]
      have := scannedScope_cost c (pairOrder n) (relabel g (P.get m)) (L := L)
        (by rw [pairOrder_length]; omega) (by omega)
      unfold monoCq
      omega
    cases s <;> cases t <;> first | exact one | exact row _ _
  cden := tden P
  ccap := tcap P
  cnum := tnum c P j u
  den_val := tden_val c P hd j u
  cap_val := tcap_val c P hd j u
  num_val := tnum_val c P hd j u
  den_cost s t := by
    have hL : L ≤ monoCq L := by unfold monoCq; nlinarith
    have h1 : 1 ≤ monoCq L := by unfold monoCq; nlinarith
    cases s <;> cases t <;> first | exact (hco _).trans hL | exact h1
  cap_cost s t := by
    have hL : L ≤ monoCq L := by unfold monoCq; nlinarith
    have h1 : 1 ≤ monoCq L := by unfold monoCq; nlinarith
    cases s <;> cases t <;> first | exact (hco _).trans hL | exact h1
  num_cost s t x := by
    have hmono : ∀ (g : Fin n → Pair n) (m : Fin P.length),
        2 * P.length + 2 * (P.get m).powerSize + 2 * n * (2 * n + 2) + (P.get m).powerSize * opB (n+j) +
        ((creduce c (pairOrder n) (relabel g (P.get m)) x).cost +
          opCost (((P.get m).coeff.num : ℤ) : ℚ)
            ((((creduce c (pairOrder n) (relabel g (P.get m)) x).val : ℤ)) : ℚ)) ≤
          monoCq L := by
      intro g m
      have h1 := creduce_cost c (pairOrder n) (relabel g (P.get m)) x
      have hpl : (relabel g (P.get m)).powerSize = (P.get m).powerSize := by
        simp [relabel, Monomial.powerSize, Function.comp_def]
      rw [hpl, pairOrder_length] at h1
      have hm := hpow m
      have hprefixCost : (P.get m).powerSize * opB (n+j) ≤ (L+1)*opB L := by
        unfold opB
        gcongr; omega
      have h2 : 2 * n * ((P.get m).powerSize + 1) + 2 * n * (2 * n + 2) ≤ L * (L + 1) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul (by omega) (by omega)
      have dig : 2 * n * (8 * ((P.get m).powerSize + 1)^2) ≤ L * (8 * (L + 1)^2) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hreads : 2 * n * (2 * n) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
      have h3 : 2 * n * 25 + 2 * P.length + 2 * (P.get m).powerSize ≤ L * 25 := by omega
      have h4 : opCost (((P.get m).coeff.num : ℤ) : ℚ)
          ((((creduce c (pairOrder n) (relabel g (P.get m)) x).val : ℤ)) : ℚ) ≤
          opB (L ^ 2) := by
        refine opCost_fits (Fits.int ?_) (Fits.int ?_)
        · have e : (relabel g (P.get m)).coeff = (P.get m).coeff := rfl
          exact (rat_num_le _).trans
            (two_pow_mono ((Nat.le_add_left _ _).trans ((hco m).trans (Nat.le_self_pow (by decide) L))))
        · exact (creduce_abs c (pairOrder n) (relabel g (P.get m)) x).trans Nat.one_le_two_pow
      unfold monoCq
      omega
    have h1 : 1 ≤ monoCq L := by unfold monoCq; nlinarith
    have unary : 3*n + 4 + opB (n+j) ≤ monoCq L := by
      have hcmp : opB (n+j) ≤ (L+1)*opB L := by
        refine (show opB (n+j) ≤ opB L by unfold opB; gcongr).trans ?_
        exact Nat.le_mul_of_pos_left _ (by omega)
      unfold monoCq
      omega
    cases s <;> cases t <;> first | exact hmono _ _ | exact h1 | exact unary
  thrBits s := (t_thr_bits P θ l s).trans (tV_le P θ l s)
  cd_le s := (t_cd_le c P θ hd j u l s).trans (two_pow_mono (tV_le P θ l s))
  sb_le s := (t_sb_le c P θ hd j u l s).trans (two_pow_mono (tV_le P θ l s))

/-! ### The monomial input length of the comparison -/

/-- The coefficient bits of the monomial list. -/
def mA1 (P : List (Monomial (Fin n))) : ℕ := ∑ m : Fin P.length, scalarBits (P.get m).coeff

/-- The literal size of the monomial list: one cell, the exponent list and the coefficient bits
of each monomial. -/
def mA0 (P : List (Monomial (Fin n))) : ℕ :=
  ∑ m : Fin P.length, (1 + (P.get m).powerSize + scalarBits (P.get m).coeff)

/-- The input length `L` of the comparison: the `2n` coordinates of the doubled instance, the
threshold, the monomial list, plus two. -/
def mL (P : List (Monomial (Fin n))) (θ : ℚ) : ℕ := 2 * n + scalarBits θ + mA0 P + 2

/-- `L + ⌈1/τ⌉`, with the encoding of `τ` included in `L`. -/
def msize (P : List (Monomial (Fin n))) (θ τ : ℚ) : ℕ := mL P θ + scalarBits τ + ⌈1 / τ⌉₊

lemma mA1_le : mA1 P ≤ mA0 P := sum_le_sum fun m _ => by omega

lemma mlen_le : P.length ≤ mA0 P := by
  unfold mA0
  calc P.length = ∑ _m : Fin P.length, 1 := by simp
    _ ≤ _ := sum_le_sum fun m _ => by omega

lemma mpow_le (m : Fin P.length) : (P.get m).powerSize ≤ mA0 P :=
  le_trans (by omega) (single_le_sum
    (f := fun m : Fin P.length => 1 + (P.get m).powerSize + scalarBits (P.get m).coeff)
    (fun _ _ => Nat.zero_le _) (mem_univ m))

lemma mco_le (m : Fin P.length) : scalarBits (P.get m).coeff ≤ mA0 P :=
  le_trans (by omega) (single_le_sum
    (f := fun m : Fin P.length => 1 + (P.get m).powerSize + scalarBits (P.get m).coeff)
    (fun _ _ => Nat.zero_le _) (mem_univ m))

lemma tV_left (l : ℕ) : tV P θ l .left = scalarBits θ + mA1 P := by
  unfold tV mA1
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp [tcost, thresholds]

lemma tV_right (l : ℕ) : tV P θ l .right = scalarBits θ + mA1 P := by
  unfold tV mA1
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp [tcost, thresholds]

lemma tV_low (l : ℕ) : tV P θ l .low = scalarBits (thresholds θ l .low) + 2 * n := by
  unfold tV
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [tcost, sum_const_zero, zero_add, sum_const, card_univ, smul_eq_mul, mul_one]
  congr 1
  simp [Fintype.card_sum, two_mul]

lemma tV_high (l : ℕ) : tV P θ l .high = scalarBits (thresholds θ l .high) + 2 * n := by
  unfold tV
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [tcost, sum_const_zero, zero_add, sum_const, card_univ, smul_eq_mul, mul_one]
  congr 1
  simp [Fintype.card_sum, two_mul]

lemma tVtot_le (l : ℕ) (hl : l ≤ 2 * n) : tVtot P θ l ≤ 18 * mL P θ := by
  have hsum : tVtot P θ l = (ordSlot.items.map (tV P θ l)).sum := (Order.sum_eq ordSlot _).symm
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
  have h1 := tV_left P θ l
  have h2 := tV_right P θ l
  have h3 := tV_low P θ l
  have h4 := tV_high P θ l
  have h5 := mA1_le P
  rw [hsum]
  simp only [Sketch.ordSlot, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, h1, h2, h3, h4]
  unfold mL
  omega

end ThresholdCounting.MonoSketch
