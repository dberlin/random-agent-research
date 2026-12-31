module

public import QueryConjunctions

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open scoped Classical
variable {I T : Type} {k : ℕ}

abbrev Clause (I : Type) (k : ℕ) := Bool × (Fin k ↪ I) × Cube (Fin k)

def matchesClause (x : Cube I) (c : Clause I k) := ∀ j, x (c.2.1 j) = c.2.2 j

/-- Defined by positions, not a set of occurring clauses. In particular,
    equal clauses in two different slots spoil uniqueness. -/
def sole (l : List (Clause I k)) (x : Cube I) (b : Bool) :=
  ∃ i : Fin l.length, matchesClause x (l.get i) ∧ (l.get i).1 = b ∧
    ∀ j, matchesClause x (l.get j) → j = i

namespace ListWitness
variable [Fintype T] (D : ListWitness I k T)

def occurrences : List (Clause I k) := List.ofFn fun j : Fin (Fintype.card T) =>
  let t := (Fintype.equivFin T).symm j
  (D.color t,D.key t,D.value t)

lemma occurrences_length : D.occurrences.length = Fintype.card T := List.length_ofFn

def position : Fin D.occurrences.length ≃ T :=
  (finCongr D.occurrences_length).trans (Fintype.equivFin T).symm

lemma at_position (i : Fin D.occurrences.length) : D.occurrences.get i =
    (D.color (D.position i),D.key (D.position i),D.value (D.position i)) := by
  rw [List.get_eq_getElem]
  unfold occurrences
  rw [List.getElem_ofFn]
  rfl

theorem positional {f : Promise (Cube I)} (h : D.describes f) (x : Cube I) (b : Bool) :
    f x = some b ↔ sole D.occurrences x b := by
  have hit (i : Fin D.occurrences.length) : matchesClause x (D.occurrences.get i) ↔
      ∀ j, x (D.key (D.position i) j) = D.value (D.position i) j := by
    rw [at_position]; rfl
  have col (i : Fin D.occurrences.length) : (D.occurrences.get i).1 = D.color (D.position i) := by
    rw [at_position]
  rw [h x b]
  constructor
  · rintro ⟨t,ht,c,one⟩
    obtain ⟨i,rfl⟩ := D.position.surjective t
    exact ⟨i,(hit i).mpr ht,(col i).trans c,fun j hj => D.position.injective (one _ ((hit j).mp hj))⟩
  · rintro ⟨i,hi,c,one⟩
    refine ⟨D.position i,(hit i).mp hi,(col i).symm.trans c,?_⟩
    intro t ht
    obtain ⟨j,rfl⟩ := D.position.surjective t
    exact congrArg D.position (one j ((hit j).mpr ht))

end ListWitness
end PartialComposition.Quantum.Samples
