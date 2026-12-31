module
public import MixedLabelTape

@[expose] public section
namespace ThresholdCounting.Mixed.LabelTape
open Counted Sketch ProductPanel MixedInput

variable {n : ℕ}

/-- A full pass over the printed addresses and answers per output bit.
Address and label have at most `n+1` bits each on the published tape. -/
def readWord (n : ℕ) (rows : List Record) (a : List Bool) : Counted (Fin n → Bool) :=
  Families.cfillD (fun i => do
    tick ((rows.length+1)*(2*n+4))
    pure (restore i rows a)) (fun _ => false) (ordFin n).items

theorem readWord_val (rows : List Record) (a : List Bool) :
    (readWord n rows a).val = fun i => restore i rows a := by
  rw [readWord,Families.cfillD_val _ _ (ordFin n)]
  rfl

theorem readWord_cost (rows : List Record) (a : List Bool) (h : rows.length ≤ n) :
    (readWord n rows a).cost ≤ n*((n+1)*(2*n+4)+1) := by
  unfold readWord
  refine (Families.cfillD_cost _ _ _ (c:=(n+1)*(2*n+4)) ?_).trans_eq ?_
  · intro i
    simp only [bind_cost,tick_cost,pure_cost,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)
  · rw [Order.length,Fintype.card_fin]

variable {d : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (q : ℕ) (jo : Order J)

/-- One decoding request. The input `a` consists of the measured parity
bits, not an assignment of the original variables. Prepare the supplied
comparison once on this request and actually read it on the restored word. -/
def decode (rows : List Record) (a : List Bool) : Counted Bool := do
  let x ← readWord n rows a
  let z ← P.prepareAt (ordFin n) ordUnit D U q
  let y ← P.cansFrom ordUnit (fun _ => jo) z x
  tick 1
  pure (y ())

theorem decode_val (hd : P.ClearsAt D) (rows : List (Row n)) (x : Fin n → Bool) :
    (decode P D U q jo (rows.map encode) (replies (rows.map encode) x)).val =
      P.answer (place rows fun v => dotZ v x) () := by
  simp only [decode,bind_val,pure_val,readWord_val,restore_replies,prepareAt_val,
    P.readAnswersAt ordUnit (fun _ => jo) D U hd]

abbrev readCharge (n L : ℕ) := n*((n+1)*(2*n+4)+1) + (prepB n L + (cansB L + 1))

theorem decode_cost (hu : P.RangeAt ordUnit D U) (rows : List Record) (a : List Bool)
    (h : rows.length ≤ n) :
    (decode P D U q jo rows a).cost ≤ readCharge n (P.sourceSize D U q) := by
  have paid := P.paidAt D U (q:=q) (le_refl (P.sourceSize D U q))
  have prep := paid.preparation (ordFin n) ordUnit
  rw [Order.length,Fintype.card_fin] at prep
  simp only [decode,bind_cost,prepareAt_val,tick_cost,pure_cost,Nat.add_zero]
  exact Nat.add_le_add (readWord_cost rows a h) (Nat.add_le_add prep
    (Nat.add_le_add (paid.answersCost (ordFin n) ordUnit (fun _ => jo) hu _) le_rfl))

end ThresholdCounting.Mixed.LabelTape
