module

public import Model

@[expose] public section

namespace Noise

/-- Padding, switch, hard input, enable, Walsh input and repetition coordinates. -/
abbrev Tail (q a d : ℕ) := Fin (2*q+3) ⊕ Unit ⊕ Fin q ⊕ Unit ⊕ Fin a ⊕ Fin d

def tailRow {q a d : ℕ} (z : Bits (2*q+3)) (b : Bool) (y : Bits q)
    (e : Bool) (x : Bits a) (rep : Bits d) : Cube (Tail q a d) :=
  Sum.elim z (Sum.elim (fun _ => b) (Sum.elim y (Sum.elim (fun _ => e) (Sum.elim x rep))))

end Noise
