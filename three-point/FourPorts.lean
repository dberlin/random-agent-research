module
public import FourModel
public import ThreePort

@[expose] public section
namespace ThreePoint.Four
variable {I : Type}

/-- Count the primary ports (including the output) or discard one gate while keeping the output and
all available signals outside a single signed class. -/
theorem ports [Fintype I] {L : List (Gate I)} {f : Wire I} (pr : Program L) (out : Avail L f) :
    (∃ uses : I → ℕ, (∑ i, uses i) ≤ L.length + 1 ∧
      (∀ i, uses i = 0 → Avoids i L ∧ ¬ Signed f (input i)) ∧
      (∀ i, uses i = 1 → ¬ Signed f (input i) → Single L i)) ∨
    ∃ (M : List (Gate I)) (w : Wire I), Program M ∧ Avail M f ∧ M.length + 1 = L.length ∧
      ∀ g, Avail L g → ¬ Signed g w → Avail M g :=
  ports_or_drop pr out

#check ports
#print axioms ports
end ThreePoint.Four
