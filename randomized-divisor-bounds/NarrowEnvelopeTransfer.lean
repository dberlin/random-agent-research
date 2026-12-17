import NarrowEnvelope
import NarrowTransfer

namespace LeastPrimeBitBounds.Narrow

/-- The same class-transfer theorem suffices for all three choices of
space and deadline. FixedEnvelope includes pointwise randomized error. -/
theorem envelope_consequences (tr : ClassTransfer) :
    FixedEnvelope ∧ PowerEnvelope ∧ LinearEnvelope :=
  ⟨fixed_envelope tr, power_envelope tr, linear_envelope tr⟩

theorem narrow_envelopes : FixedEnvelope ∧ PowerEnvelope ∧ LinearEnvelope :=
  envelope_consequences class_transfer

#print axioms narrow_envelopes
end LeastPrimeBitBounds.Narrow
