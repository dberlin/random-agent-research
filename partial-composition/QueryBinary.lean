module

public import QueryWorst
public import QueryOccurrences
public import QueryParameters
import all QueryFinite

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum
open Finset Samples Comparison
open scoped Classical
variable {N k M L a r : ℕ}

/-- A *single* binary matrix is used for all event slots of both colors.
    The choice of all targets is independent of the subsequent input. -/
structure BinaryList (N k M r : ℕ) where
  H : Fin k → Fin r → Bool
  e : Fin M → (Fin k ↪ Fin N)
  q : Bool × Fin M → Cube (Fin r)

namespace BinaryList
variable (D : BinaryList N k M r)

def clauses := (expand (syndrome D.H) D.q D.e).occurrences

def promise := result (tests D.H D.e) D.q

lemma legal (x : Cube (Fin N)) (b : Bool) : D.promise x = some b ↔ sole D.clauses x b :=
  ListWitness.positional _ (expansion (syndrome D.H) D.q D.e) x b

lemma length (dist : Distance D.H) (pos : 0 < k/4) (fit : r ≤ k) :
    D.clauses.length = 2*M*2^(k-r) := by
  rw [clauses,ListWitness.occurrences_length]
  exact expansion_size dist pos fit D.q

/-- The support family, distance, label constraints and bounds on
    the resulting promise hold simultaneously, not on separate lists. -/
theorem choose (p : Parameters N k M L a) :
    ∃ D : BinaryList N k M p.r, Distance D.H ∧ Spread (fun j => univ.map (D.e j)) L p.t ∧
      (∀ x, #{j | D.q j = tests D.H D.e x j} < p.B) ∧
      (∀ b, 1/8192 ≤ ∑ x, if D.promise x = some b then fair x else 0) ∧
      L ≤ 15*(queries D.promise+1)*2 ∧ bdeg D.promise ≤ a*k := by
  obtain ⟨H,e,q,h⟩ := witnesses p
  exact ⟨⟨H,e,q⟩,h⟩

end BinaryList
end PartialComposition.Quantum
