module
public import LinearMaterialize
public import LinearWiring
public import LinearSlot
public import QueryBounds

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N : ℕ}

/-- The proof of the size threshold is erased. No list or auxiliary witness
    is an input to the generator. The final count excludes the seed write. -/
def emitTerm (N : ℕ) (large : 16 ≤ depth N) (i : Fin (termCount N (plan N))) :
    Bool × Vector ℕ (groups N ^ (plan N).length) × ℕ :=
  let c := unpack N (plan N) i
  (colorAt N (plan N) c, materialize (valid large) (plan N) c)

open scoped Classical
open Quantum

/-- Both numerical generators implement the same list as the degree proof.
    The circuit computes both total ORs, without testing the promise. -/
theorem explicit_linear (large : 16 ≤ depth N) :
    ∃ P : Printed N,
      P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.size ≤ 2^(80 * P.width) ∧
      P.terms.card = termCount N (plan N) ∧
      2^(31 * P.width) ≤ P.terms.card ∧ P.terms.card ≤ 2^(80 * P.width) ∧
      N < 2^68 * bdeg P.family.promise ∧
      Deg (ordinary (Fin N)).coord P.width P.signedList ∧
      (∀ x b, P.family.promise x = some b → P.signedList x = sgn b) ∧
      (∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
         (places : Fin (groups N ^ (plan N).length) ≃ P.L),
        ∀ i, (emitTerm N large i).1 = P.family.color (terms i).val ∧
          (emitTerm N large i).2.2 ≤ 2 * P.width ∧
          ∀ j : Fin (groups N ^ (plan N).length),
            (emitTerm N large i).2.1[j.val] = (P.family.key (terms i).val (places j)).val) ∧
      (numericalCircuit N).depth ≤ 3*(1+4*(depth N+1))+1 ∧
      (numericalCircuit N).width ≤ N^2054 ∧
      (numericalCircuit N).entries ≤ (3*(1+4*(depth N+1))+1) * (N^2054)^2 ∧
      (∀ x b, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      (N < 2^69 * queries P.family.promise ∧ queries P.family.promise ≤ N) ∧
      ∀ b, Monotone (P.family.colorOr b) ∧
        (let G := fun x => some ((numericalCircuit N).eval x b)
         N < 2^69 * queries G ∧ queries G ≤ N) ∧
        (∀ x s, P.family.promise x = some s → (P.family.colorOr b x ↔ s = b)) ∧
        ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p →
          (∀ x, |p x - (if P.family.colorOr b x then 1 else 0)| ≤ 1/3) →
          N < 2^68 * (3*d) := by
  obtain ⟨P,width,size,hard,deg,sign,_,_,⟨a⟩,colors⟩ := linear_degree large
  obtain ⟨count,lo,hi,writes⟩ := a.scheduled large size (valid large)
  obtain ⟨terms,places,indexed⟩ := a.indexed (valid large)
  obtain ⟨entries,eval⟩ := numerical_circuit a (valid large) large
  obtain ⟨d,w⟩ := Wiring.padded_bounds large
  obtain ⟨eqd,eqw⟩ := (Wiring.padded N (plan N)).shape_emit (Equiv.refl _)
  refine ⟨P,width,size,count,lo,hi,hard,deg,sign,⟨terms,places,?_⟩,
    eqd.le.trans d,eqw.le.trans w,entries,eval,(linear_queries hard).1,?_⟩
  · intro i
    refine ⟨(indexed i).1, writes i, fun j => ?_⟩
    exact ((materialize_spec (valid large) (plan N) (unpack N (plan N) i)).2 j).trans
      ((indexed i).2 j)
  · intro b
    refine ⟨(colors b).1, (linear_queries hard).2 b _ ?_, (colors b).2⟩
    intro x s legal
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    exact (eval x b).trans (((colors b).2.1 x s legal).trans beq_iff_eq.symm)

#check emitTerm
#print axioms emitTerm
#check explicit_linear
#print axioms explicit_linear
end PartialComposition.Secret.Linear
