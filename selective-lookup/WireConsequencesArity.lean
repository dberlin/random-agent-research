module

public import ArityBounds
public import WireConsequences

@[expose] public section
namespace SelectiveLookup.Wire
open Finset
noncomputable section
universe u

/-- Count the bottom pins before expansion, including all truth-table arguments. -/
def arity (f : ℕ) : Model where
  masked := false
  Input := LookupInput
  fin _ _ := inferInstance
  ne _ _ := inferInstance
  target x := ∏ i, tableSign (x.1 (x.2 i))
  sign x := by
    rw [abs_prod]
    exact prod_eq_one fun _ _ => by unfold tableSign; split <;> norm_num
  Family b B d := Arity.Mixed b B d f
  shape C := C.shape
  eval C := C.eval
  literalPins C := ∑ i ∈ range (C.shape.width 0), match C.bottom i with
    | .ordinary g => g.lits.length
    | .table _ _ => f

theorem arity_depth4 (f : ℕ) : (arity f).Consequences.{u} false :=
  transfer (arity f) false (Arity.depth4 f)

theorem arity_depth5 (f : ℕ) : (arity f).Consequences.{u} true :=
  transfer (arity f) true (Arity.depth5 f)

end
end SelectiveLookup.Wire

#check SelectiveLookup.Wire.arity_depth4
#check SelectiveLookup.Wire.arity_depth5
#print axioms SelectiveLookup.Wire.arity_depth4
#print axioms SelectiveLookup.Wire.arity_depth5
