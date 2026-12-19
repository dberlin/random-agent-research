module
public import Mask

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

def overlap (p : Source n) (m : Mask n) (f : Bits n → Bits n) : ℝ :=
  ∑ y : Bits n, min (cell (mass p) (observe m f) y) ((2:ℝ)^m.card)⁻¹

def factor (m : Mask n) (t : Time n) : ℝ := (2:ℝ) ^ (m.filter fun i => i.val < t.val).card

def load (m : Mask n) (w : Bits n → ℝ) (x : Bits n) (t : Time n) : ℝ :=
  factor m t * cell w (stamp t) (stamp t x)

def feasible (p : Source n) (m : Mask n) (w : Bits n → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ mass p x) ∧ (∀ x t, load m w x t ≤ 1)

def energy (m : Mask n) (w : Bits n → ℝ) : ℝ := ∑ x, w x * ∑ t : Time n, load m w x t

def Transmits (f : Bits n → Bits n) : Prop := ∀ i : Fin n, ∀ x y : Bits n,
  Agrees i.castSucc x y → (f x i ^^ x i) = (f y i ^^ y i)

end
end CriticalOverlap
