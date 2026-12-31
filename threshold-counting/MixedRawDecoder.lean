module
public import MixedRawReads
public import MixedLabelRead

@[expose] public section
namespace ThresholdCounting.Mixed.Raw.Labels
open Counted MixedInput ProductPanel Sketch LabelTape

variable {n d : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (q : ℕ) (jo : Order J)

/-- A later request receives the printed tape and its parity answers, not
    the original word. Enumerate coordinates, restore pivots, and prepare
    the canonical comparison afresh, including reads of the mask bank. -/
def answer (rows : List Record) (bits : List Bool) : Counted Bool := do
  tick ((n+2)^2)
  let x ← readWord n rows bits
  let bank ← prepare P (ordFin n) ordUnit (fun _ => jo) q
  let y ← P.cansFrom ordUnit (fun _ => jo) bank x
  tick 1
  pure (y ())

theorem answer_val (rows : List (Row n)) (x : Fin n → Bool) :
    (answer P q jo (rows.map encode) (replies (rows.map encode) x)).val =
      P.answer (place rows fun v => dotZ v x) () := by
  simp only [answer,bind_val,pure_val,readWord_val,restore_replies,prepare_eq,
    cansFrom_reference,cans_val]

private lemma price {L s v t : ℕ} (big : 2 ≤ L) (hn : n ≤ L)
    (scan : s ≤ n*((n+1)*(2*n+4)+1)) (vis : v ≤ L^8) (prep : t ≤ L^256) :
    (n+2)^2 + (s + (t + v + (cansB L + 1))) ≤ L^319 := by
  have head : (n+2)^2 ≤ L^8 := by
    have : Fact (2 ≤ L) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 n 1 0 := ⟨by simpa using hn⟩
    exact Pw.bound1 L _ big (by decide)
  have walk : s ≤ L^16 := by
    have : Fact (2 ≤ L) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 n 1 0 := ⟨by simpa using hn⟩
    exact scan.trans (Pw.bound1 L _ big (by decide))
  have read := (Nat.add_le_add (cansB_le big le_rfl) (show 1 ≤ L^1 by rw [pow_one]; omega)).trans
    (pow_add_pow_le big (by decide) le_rfl)
  have load := (Nat.add_le_add prep vis).trans (pow_add_pow_le big (by decide) (by decide))
  have eval := (Nat.add_le_add load read).trans (pow_add_pow_le big (by decide) (by decide))
  have body := (Nat.add_le_add walk eval).trans (pow_add_pow_le big (by decide) (by decide))
  have total := (Nat.add_le_add head body).trans (pow_add_pow_le big (by decide) (by decide))
  rw [show 8 + (16 + ((256+8)+(30+1))) = 319 by decide] at total
  exact total

/-- This cost has no tolerance, mean-oracle, supplied multiplier or width
    parameter. Only the original input and the stored tape are needed. -/
theorem answer_cost (rows : List Record) (bits : List Bool) (h : rows.length ≤ n) :
    (answer P q jo rows bits).cost ≤ P.normSize q ^ 319 := by
  have raw := le_refl (P.normSize q)
  have big := P.nL_two raw
  have hn := P.nL_card_I raw
  rw [Fintype.card_fin] at hn
  have work := (P.cprep_cost (ordFin n) ordUnit (fun _ => jo) raw).trans
    (root_poly big ((ordFin n).unique.length_le_card.trans (P.nL_card_I raw)) le_rfl le_rfl le_rfl).1
  simp only [answer,bind_cost,tick_cost,pure_cost,prepare_eq,cansFrom_reference,Nat.add_zero]
  refine le_trans ?_ (price big hn (readWord_cost rows bits h) (visits_le P ordUnit q raw) work)
  exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
    (Nat.add_le_add (P.cans_cost ordUnit (fun _ => jo) raw _) le_rfl)))

end ThresholdCounting.Mixed.Raw.Labels
