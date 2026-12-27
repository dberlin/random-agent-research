module

public import FormulaComposition.CountCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Finset Function
open scoped Classical
noncomputable section

variable {k u d L : ℕ} {R : Tables k (Bits u)} {A B C : Piece k u} {δ p q v e : ℝ}

theorem Good.missing (h : Good d L v e R) {n : ℕ} (hn : n ≤ L) (ha : Can n A)
    (hs : n * v < (k : ℝ) - e) : ∃ i, ¬Pins d R A i := by
  by_contra! hp
  exact (not_le.mpr hs) (h.full hn ha hp)

theorem Good.missingTwo (h : Good d L v e R) {n : ℕ} (hn : n ≤ L) (ha : Can n A)
    (hs : n * v < (k : ℝ) - 1 - e) : ∃ i j, i ≠ j ∧ ¬Pins d R A i ∧ ¬Pins d R A j := by
  obtain ⟨i, hi⟩ := h.missing hn ha (by linarith)
  by_contra! hp
  have hj : ExceptRows d R A {i} := fun j hj => hp i j (Ne.symm (by simpa using hj)) hi
  have hh := h.single hn ha hj
  simp at hh; linarith

/-- Two missing coordinates at the top make both children reveal a
common set of at least `k-2` rows, unless one child reveals every row. -/
theorem shared {f g : Rule} (s : Scale u d δ p q)
    (hab : Fits R δ (bind f C (bind g A B))) (hba : Fits R δ (bind f C (bind g B A)))
    (hc : ∃ i j, i ≠ j ∧ ¬Pins d R C i ∧ ¬Pins d R C j)
    (ha : ∃ i, ¬ Pins d R A i) (hb : ∃ i, ¬ Pins d R B i) :
    ∃ J : Finset (Fin k), J.card ≤ 2 ∧ ExceptRows d R A J ∧ ExceptRows d R B J ∧
      ExceptRows d R (bind g A B) ∅ := by
  obtain ⟨i, j, hij, hi, hj⟩ := hc
  obtain ⟨a, hA⟩ := ha
  obtain ⟨b, hB⟩ := hb
  have hp : ExceptRows d R (bind g A B) ∅ := by
    intro l _
    by_cases hl : l = i
    · subst l; exact hab.one s hj hij
    · exact hab.one s hi hl
  have caseA (r t : Fin k) (hrt : r ≠ t) (hr : ¬Pins d R C r) (ht : ¬Pins d R C t)
      (hra : r ≠ a) : ∃ J : Finset (Fin k), J.card ≤ 2 ∧ ExceptRows d R A J ∧
        ExceptRows d R B J ∧ ExceptRows d R (bind g A B) ∅ := by
    have hbb : ExceptRows d R B {r,a} := by
      intro l hl
      simp at hl
      exact hab.two s hr hA hra.symm hl.1 hl.2
    have bmem : b ∈ ({r,a} : Finset (Fin k)) := by by_contra h'; exact hB (hbb b h')
    refine ⟨{r,a}, by simpa using card_insert_le r {a}, ?_, hbb, hp⟩
    intro l hl
    simp at hl bmem
    rcases bmem with rfl | rfl
    · have he : a = t := by by_contra h'; exact hB (hab.two s ht hA h' hrt hra)
      subst t
      exact hba.two s ht hB hra hl.2 hl.1
    · exact hba.two s hr hB hra.symm hl.1 hl.2
  by_cases h : i = a
  · subst a; exact caseA j i hij.symm hj hi hij.symm
  · exact caseA i j hij hi hj h

private theorem Good.side (h : Good d L v e R) (s : Scale u d δ p q)
    (c : Hole k u) (g : Bool) (a b : Tree k u)
    (hf : Fits R δ (bind force (ctx c) (bind (test g) (sub a) (sub b))))
    (hc : c.leavesCtx + a.leaves + b.leaves ≤ L)
    (ht : c.leavesCtx * v + a.leaves * v + b.leaves * v < 2 * (k : ℝ) - 1 - 2 * e)
    (ha : a.leaves * v < (k : ℝ) - e) : (k : ℝ) - e ≤ c.leavesCtx * v + b.leaves * v := by
  obtain ⟨w, hw, he⟩ := child_cut c g a b
  rw [bind_gate, bind_ctx, ← he, ← bind_ctx] at hf
  have hh := h.cut s (by omega : w.leavesCtx ≤ L) (by omega : a.leaves ≤ L)
    (can_ctx w) (can_sub a) force hf (by rw [hw, Nat.cast_add]; linarith) ha
  rw [hw, Nat.cast_add, add_mul] at hh; exact hh

/-- Finite `2k-1` bound, simultaneously for all outer predicates with
complete parity triples, and for noisy parity and its complement. -/
theorem Good.structure_bound (h : Good d L v e R) (s : Scale u d δ p q)
    (hv : 0 < v) (hv' : v < (k : ℝ) - e) (t : Tree k u) (hl : t.leaves ≤ L)
    (hf : Fits R δ (sub t)) : 2 * (k : ℝ) - 1 - 2 * e ≤ t.leaves * v := by
  by_contra! ht
  have hd := h.full hl (can_sub t) (hf.pins s)
  obtain ⟨c, g, a, b, rfl, hgt, ha, hb⟩ := split_tree t _ _ hv hv' hd
  rw [Context.leaves_plug, Formula.leaves_gate, ← Nat.add_assoc] at hl ht
  push_cast at ht
  simp only [add_mul] at ht hgt
  rw [← bind_ctx, ← bind_gate] at hf
  have hswap := hf
  rw [bind_gate, gate_swap, ← bind_gate] at hswap
  have ha' := h.side s c g a b hf hl ht ha
  have hb' := h.side s c g b a hswap (by omega) (by linarith) hb
  have hc := h.missingTwo (by omega) (can_ctx c) (by linarith)
  obtain ⟨J, hJ, hA, hB, hAB⟩ := shared s hf hswap hc (h.missing (by omega) (can_sub a) ha)
    (h.missing (by omega) (can_sub b) hb)
  have hh := h _ (by omega) _ (by omega) J ∅ _ _ (some (test g)) (can_sub a) (can_sub b) hA hB hAB
  have hj : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  simp only [card_empty, Nat.cast_zero] at hh
  linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.Good.structure_bound
