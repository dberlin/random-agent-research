module
public import LinearRecover
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N : ℕ} {l : List ℕ}

theorem slot_capacity (N : ℕ) (l : List ℕ) : groups N ^ l.length ≤ weight (bits N) l := by
  cases l with
  | nil => simp [weight]
  | cons t l =>
    rw [groups, ← pow_mul, weight_dyadic, weightBits, mul_comm (bits N)]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Assign slots by occurrence, independently of all earlier choices. -/
def slotAt (N : ℕ) (l : List ℕ) (p : Place N l) : Fin (weight (bits N) l) :=
  Fin.castLE (slot_capacity N l) ((position N l).symm p)

theorem slotAt_injective (N : ℕ) (l : List ℕ) : Function.Injective (slotAt N l) := by
  intro p q h
  have val := congrArg Fin.val h
  exact (position N l).symm.injective (Fin.ext val)

def Fixed (N : ℕ) : (l : List ℕ) → Choices N l → Prop
  | [], _ => True
  | _ :: l, c => Fixed N l c.1 ∧ ∀ p, (c.2 p).1 = slotAt N l p

theorem fixed_nonempty (N : ℕ) (l : List ℕ) : ∃ c, Fixed N l c := by
  induction l with
  | nil => exact ⟨false, trivial⟩
  | cons t l ih =>
    obtain ⟨c,h⟩ := ih
    have pos : 0 < Fintype.card (Letter t) / 2 := by
      rw [Fintype.card_fin]
      exact Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)
    let d : Digit N t := (⟨0, by positivity⟩, fun _ => ⟨0,pos⟩)
    exact ⟨(c, fun p => (slotAt N l p,d)), h, fun _ => rfl⟩

#check fixed_nonempty
#print axioms fixed_nonempty
#check slot_capacity
#print axioms slot_capacity
#check slotAt_injective
#print axioms slotAt_injective
end PartialComposition.Secret.Linear
