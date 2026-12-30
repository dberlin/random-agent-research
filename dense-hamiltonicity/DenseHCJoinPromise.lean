module

public import DenseHCJoinDegree

@[expose] public section

namespace DenseHC.Join
variable {W : Type}

/-- No proper nonempty subset of the survivors is closed under outgoing arcs.
    This is strong connectivity, including for nonsymmetric inputs. -/
def Connected (t : ℕ) (G : DGraph W) :=
  ∀ D : W → Prop, count D < t → ∀ P : W → Prop,
    (∀ i j, ¬D i → ¬D j → G i j → P i → P j) →
    ∀ i, ¬D i → P i → ∀ j, ¬D j → P j

def Profile [Fintype W] (t : ℕ) (G : DGraph W) :=
  ∃ large : W → Prop, count large = t ∧ ∃ d : W → ℕ,
    (∀ i, large i → d i = Fintype.card W - t) ∧ (∀ i, ¬large i → d i = t) ∧
    ∀ i, count (G i) = d i ∧ count (fun j => G j i) = d i

def HardClass [Fintype W] (u : Bool) (t : ℕ) (G : DGraph W) (s : ℕ) :=
  PromiseCircuit (fun x => Legal u (graphOf x) ∧ SameDegrees (graphOf x) G ∧ Connected t (graphOf x))
    (fun x => Hamiltonian (graphOf x)) s

end DenseHC.Join
