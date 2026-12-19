module

public import Model
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace Noise

def walshBit {a : ℕ} (i x : Bits a) : Bool :=
  decide (Odd (∑ j : Fin a, if i j && x j then 1 else 0 : ℕ))

end Noise
