module
public import QueryModel

@[expose] public section
namespace PartialComposition.Quantum
open Finset
open scoped Classical
noncomputable section

variable {I B : Type}

private theorem basis_pull (g : Basis I B → Basis I B) (hg : Function.Involutive g)
    (a j : Basis I B) : basisState a (g j) = basisState (g a) j := by
  have h : g j = a ↔ j = g a := by
    constructor
    · intro e; rw [← e, hg]
    · intro e; rw [e, hg]
  simp only [basisState, h]

/-- Exchange the idle and active addresses and swap the answer with memory cell `i`. -/
private def exchange (i : I) (a : Basis I (Cube I)) : Basis I (Cube I) :=
  (Equiv.swap none (some i) a.1, a.2.2 i, fun j => if j = i then a.2.1 else a.2.2 j)

private theorem exchange_twice (i : I) : Function.Involutive (exchange i) := by
  rintro ⟨k,b,z⟩
  simp [exchange]
  funext j
  by_cases h : j = i <;> simp [h]

variable [Fintype I]

/-- Querying the cells of `s` fills precisely these cells and resets the interface. -/
theorem read_cells (s : Finset I) : Reach I (Cube I) s.card
    (fun x => basisState (none, false, fun j => if j ∈ s then x j else false)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using Reach.start (I := I) (B := Cube I) (none, false, fun _ => false)
  | @insert i s hi ih =>
    let e : Equiv.Perm (Basis I (Cube I)) :=
      ⟨exchange i, exchange i, exchange_twice i, exchange_twice i⟩
    rw [card_insert_of_notMem hi]
    have step := ((ih.relabel e).query).relabel e
    refine Eq.mp (congrArg (Reach I (Cube I) (s.card + 1)) ?_) step
    funext x j
    change basisState (none, false, fun k => if k ∈ s then x k else false)
      (exchange i (oracle x (exchange i j))) = _
    rw [basis_pull _ (exchange_twice i), basis_pull _ (oracle_twice x),
      basis_pull _ (exchange_twice i)]
    suffices exchange i (oracle x (exchange i (none, false,
        fun k => if k ∈ s then x k else false))) =
        (none, false, fun k => if k ∈ insert i s then x k else false) by rw [this]
    simp [exchange, oracle, hi]
    funext k
    by_cases h : k = i <;> simp [h]

/-- A full input readout suffices for every promise, including on the empty cube of indices. -/
theorem query_upper (f : Promise (Cube I)) : Computes f (Fintype.card I) := by
  have readAll : Reach I (Cube I) (Fintype.card I) (fun x => basisState (none, false, x)) := by
    simpa using read_cells (univ : Finset I)
  refine ⟨Cube I, inferInstance, _, fun a => (f a.2.2).getD false, readAll, ?_⟩
  intro x b hx
  unfold probability
  rw [sum_eq_single (none, false, x)]
  · norm_num [basisState, hx]
  · intro j _ hj; simp [basisState, hj]
  · simp

#check read_cells
#print axioms read_cells
#check query_upper
#print axioms query_upper
end
end PartialComposition.Quantum
