import Mathlib
import Cylinder

/-!
# Kinds of positions of a restricted input, and masked buffers

A restricted input is described by saying, for every position, whether it is a constant, a
copy of a row bit in slot `τ`, or a buffer bit of party `l` at index `i` and place `j`.
-/

namespace DepthThree

/-- What a position of a restricted input reads. -/
inductive PKind (h k q : ℕ) : Type
  | const
  | row (τ : ℕ)
  | bit (l : Fin h) (i : Fin k) (j : Fin q)

/-- Buffers with the dead places set to zero. -/
def mask {h k q : ℕ} (alive : Fin k → Fin q → Bool) (z : Fin h → Fin k → Fin q → Bool) :
    Fin h → Fin k → Fin q → Bool :=
  fun l i j => alive i j && z l i j

/-- The label of masked buffers is the masked label. -/
theorem glabel_mask {h k q : ℕ} (hh : 1 ≤ h) (alive : Fin k → Fin q → Bool)
    (z : Fin h → Fin k → Fin q → Bool) :
    glabel (fun _ _ => true) (mask alive z) = glabel alive z := by
  funext i
  have e : ∀ j : Fin q, (∀ l, mask alive z l i j = true) ↔
      (alive i j = true ∧ ∀ l, z l i j = true) := by
    intro j
    simp only [mask, Bool.and_eq_true]
    constructor
    · intro hl
      exact ⟨(hl ⟨0, by omega⟩).1, fun l => (hl l).2⟩
    · rintro ⟨ha, hz⟩ l
      exact ⟨ha, hz l⟩
  simp only [glabel, true_and, e]

end DepthThree
