module

public import ActiveMaskBounds
public import WireConsequences

@[expose] public section
namespace SelectiveLookup.Wire
open Finset
noncomputable section
universe u

/-- Uniform masks, the table and all address bits, with resource accounting
before restriction, and the empty active set contributing sign one. -/
def masked (f : ℕ) : Model where
  masked := true
  Input := ActiveMask.Input
  fin _ _ := inferInstance
  ne _ _ := inferInstance
  target := ActiveMask.target
  sign x := by
    unfold ActiveMask.target
    rw [abs_prod]
    refine prod_eq_one fun _ _ => ?_
    split
    · unfold tableSign
      split <;> norm_num
    · exact abs_one
  Family b B d := ActiveMask.Masked b B d f
  shape C := C.shape
  eval C := C.eval
  literalPins C := ∑ i ∈ range (C.shape.width 0), match C.bottom i with
    | .ordinary _ lits => lits.length
    | .table _ _ => f

theorem masked_size (f b B : ℕ) : inputBits (masked f).masked b B = 2 ^ b + B * b + B := rfl

theorem masked_card (b B : ℕ) :
    Fintype.card (ActiveMask.Input b B) = 2 ^ inputBits true b B := by
  change Fintype.card ((Fin B → Bool) × LookupInput b B) = _
  rw [Fintype.card_prod, lookup_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [inputBits, Bool.false_eq_true, ite_false, ite_true, add_zero]
  rw [Nat.mul_comm, ← pow_add]

theorem masked_depth4 (f : ℕ) : (masked f).Consequences.{u} false :=
  transfer (masked f) false (ActiveMask.depth4 f)

theorem masked_depth5 (f : ℕ) : (masked f).Consequences.{u} true :=
  transfer (masked f) true (ActiveMask.depth5 f)

end
end SelectiveLookup.Wire

#check SelectiveLookup.Wire.masked_card
#print axioms SelectiveLookup.Wire.masked_card
#print axioms SelectiveLookup.Wire.masked_size
#check SelectiveLookup.Wire.masked_depth4
#check SelectiveLookup.Wire.masked_depth5
#print axioms SelectiveLookup.Wire.masked_depth4
#print axioms SelectiveLookup.Wire.masked_depth5
