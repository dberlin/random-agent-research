module

public import MixedSketchMain

@[expose] public section

/-!
# Size of the doubled instance

The input of one slice is polynomial in the input of the comparison: `dNormSize_le` bounds the
normalization size of `double P lv u l` by `60 L`, where `L = P.normSize q`, and `dWidth_le`
bounds its code widths, hence its width product, by a polynomial in `L`.
-/


namespace ThresholdCounting.Mixed
open Finset ProductPanel Sketch

section Size
variable {n d : ℕ} {Jt : Type} [Fintype Jt]
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (q : ℕ)

lemma parBits_map {I I' : Type} [DecidableEq I'] (g : I ↪ I') (k : ℕ)
    (ll : List (Finset I × ℚ)) :
    MixedInput.parBits k (ll.map fun t => (t.1.map g, t.2)) =
      (ll.map fun t => k + 1 + scalarBits t.2).sum := by
  unfold MixedInput.parBits
  rw [List.map_map]
  rfl

lemma parBits_mono {I : Type} {k k' : ℕ} (h : k ≤ k') (ll : List (Finset I × ℚ)) :
    MixedInput.parBits k ll ≤ MixedInput.parBits k' ll := by
  unfold MixedInput.parBits
  refine List.sum_le_sum ?_
  intro t _
  omega

lemma parBits_two {I : Type} (k : ℕ) (ll : List (Finset I × ℚ)) :
    (ll.map fun t => 2 * k + 1 + scalarBits t.2).sum ≤ 2 * MixedInput.parBits k ll := by
  unfold MixedInput.parBits
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum ?_
  intro t _
  omega

/-- The two copies charge at most twice the original comparison. -/
lemma dCompBits_cp (c : Bool) :
    (double P lv u l).compBits (cpSlot c) ≤ 2 * P.compBits () := by
  have htab : ∑ j : dJ Jt n (cpSlot c), (1 + 2 * ((double P lv u l).tab (cpSlot c) j).bits) =
      ∑ j : Jt, (1 + 2 * (P.tab () j).bits) := by
    cases c <;> simp only [cpSlot] <;> refine sum_congr rfl fun j _ => ?_ <;>
      simp only [double_tab, dTab, relabelT_bits]
  have hpar : MixedInput.parBits (Fintype.card (Pair n)) ((double P lv u l).par (cpSlot c)) ≤
      2 * MixedInput.parBits (Fintype.card (Fin n)) (P.par ()) := by
    rw [dPar_cp, parBits_map]
    have hc : Fintype.card (Pair n) = 2 * Fintype.card (Fin n) := by
      simp [Fintype.card_sum, two_mul]
    rw [hc]
    exact parBits_two _ _
  have hthr : (double P lv u l).thr (cpSlot c) = P.thr () := dThr_cp P lv u l c
  have key : ∀ A B C : ℕ, C ≤ 2 * B →
      scalarBits (P.thr ()) + A + C ≤ 2 * (scalarBits (P.thr ()) + A + B) := by
    intros; omega
  unfold MixedInput.compBits
  rw [htab, hthr]
  exact key _ _ _ hpar

omit [Fintype Jt] in
lemma dTab_weight_bits (s : Slot) (hs : s = .low ∨ s = .high) (j : dJ Jt n s) :
    1 + 2 * ((double P lv u l).tab s j).bits ≤ 9 := by
  cases hs with
  | inl h =>
    subst h
    have h : ((double P lv u l).tab Slot.low j).bits ≤ 4 :=
      unitT_bits (I' := Pair n) (le_max_left 1 d) (onBit lv u j) j
    omega
  | inr h =>
    subst h
    have h : ((double P lv u l).tab Slot.high j).bits ≤ 4 :=
      unitT_bits (I' := Pair n) (le_max_left 1 d) (onBit lv u j) j
    omega

/-- The two weight comparisons use only unary tables. -/
lemma dCompBits_weight (s : Slot) (hs : s = .low ∨ s = .high) :
    (double P lv u l).compBits s ≤ scalarBits ((double P lv u l).thr s) + 9 * (2 * n) := by
  have htab : ∑ j : dJ Jt n s, (1 + 2 * ((double P lv u l).tab s j).bits) ≤ 9 * (2 * n) := by
    have hcard : Fintype.card (Pair n) = 2 * n := by simp [Fintype.card_sum, two_mul]
    cases hs with
    | inl h =>
      subst h
      calc ∑ j : Pair n, (1 + 2 * ((double P lv u l).tab .low j).bits)
          ≤ ∑ _j : Pair n, 9 := sum_le_sum fun j _ =>
            dTab_weight_bits P lv u l .low (Or.inl rfl) j
        _ = 9 * (2 * n) := by rw [sum_const, card_univ, hcard, smul_eq_mul]; ring
    | inr h =>
      subst h
      calc ∑ j : Pair n, (1 + 2 * ((double P lv u l).tab .high j).bits)
          ≤ ∑ _j : Pair n, 9 := sum_le_sum fun j _ =>
            dTab_weight_bits P lv u l .high (Or.inr rfl) j
        _ = 9 * (2 * n) := by rw [sum_const, card_univ, hcard, smul_eq_mul]; ring
  have hpar : MixedInput.parBits (Fintype.card (Pair n)) ((double P lv u l).par s) = 0 := by
    cases hs with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  unfold MixedInput.compBits
  rw [hpar]
  omega

lemma scalarBits_natCast (k : ℕ) : scalarBits (k : ℚ) ≤ k + 2 := by
  unfold scalarBits
  have h1 : (k : ℚ).den = 1 := by simp
  have h2 : (k : ℚ).num.natAbs = k := by simp
  rw [h1, h2]
  have := Nat.log_le_self 2 k
  simp
  omega

/-- **The doubled instance has size polynomial in the original one.** -/
theorem dNormSize_le (hl : l ≤ 2 * n) :
    (double P lv u l).normSize q ≤ 60 * P.normSize q := by
  set L := P.normSize q with hL
  have hn : n ≤ L := by
    have : Fintype.card (Fin n) = n := by simp
    have := P.nL_card_I (q := q) (L := L) le_rfl
    omega
  have hcomp : P.compBits () ≤ L := P.nL_comp (q := q) (L := L) le_rfl ()
  have hq : scalarBits (q : ℚ) ≤ L := by unfold MixedInput.normSize at hL; omega
  have hL2 : 2 ≤ L := P.nL_two (q := q) (L := L) le_rfl
  have hsum : ∑ s : Slot, (double P lv u l).compBits s =
      (double P lv u l).compBits .left + (double P lv u l).compBits .right +
        (double P lv u l).compBits .low + (double P lv u l).compBits .high := by
    rw [show (univ : Finset Slot) = {Slot.left, Slot.right, Slot.low, Slot.high} from rfl]
    simp [add_assoc]
  have h1 : (double P lv u l).compBits .left ≤ 2 * L :=
    (dCompBits_cp P lv u l false).trans (by omega)
  have h2 : (double P lv u l).compBits .right ≤ 2 * L :=
    (dCompBits_cp P lv u l true).trans (by omega)
  have hthrlow : scalarBits ((double P lv u l).thr .low) ≤ l + 2 := scalarBits_natCast l
  have hthrhigh : scalarBits ((double P lv u l).thr .high) ≤ l + 3 := by
    have e : (double P lv u l).thr .high = ((l + 1 : ℕ) : ℚ) := by
      show ((l : ℚ) + 1) = _
      push_cast
      ring
    rw [e]
    have := scalarBits_natCast (l + 1)
    omega
  have h3 := dCompBits_weight P lv u l .low (Or.inl rfl)
  have h4 := dCompBits_weight P lv u l .high (Or.inr rfl)
  have hcard : Fintype.card (Pair n) = 2 * n := by simp [Fintype.card_sum, two_mul]
  have hslot : Fintype.card Slot = 4 := rfl
  unfold MixedInput.normSize
  rw [hsum, hcard, hslot]
  omega

/-- The code widths of the doubled instance. -/
theorem dWidth_le (hl : l ≤ 2 * n) (s : Slot) :
    (double P lv u l).width dOrder s ≤ 300 * P.normSize q := by
  have h := (double P lv u l).nL_width dOrder (q := q)
    (L := 60 * P.normSize q) (dNormSize_le P lv u l q hl) s
  omega

/-- Hence the width product is polynomial in the input size. -/
theorem dSize_le (hl : l ≤ 2 * n) :
    PanelCost.size ((double P lv u l).width dOrder) ≤ (300 * P.normSize q + 2) ^ 4 := by
  unfold PanelCost.size
  calc ∏ s : Slot, ((double P lv u l).width dOrder s + 2)
      ≤ ∏ _s : Slot, (300 * P.normSize q + 2) :=
        Finset.prod_le_prod fun s _ => by
          have := dWidth_le P lv u l q hl s
          omega
    _ = (300 * P.normSize q + 2) ^ 4 := by
        rw [prod_const, card_univ, show Fintype.card Slot = 4 from rfl]

end Size
end ThresholdCounting.Mixed
