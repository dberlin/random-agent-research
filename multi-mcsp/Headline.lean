module

public import OutputProg

@[expose] public section
namespace Multi
open Exec
open SignedRepair (Machine Word Poly)

private theorem at_budget {n : ℕ} {G : Finset (Finset (Fin n))} (hn : 2 ≤ n) (hg : Graph G)
    (k : ℕ) : (∃ C, Cover G C ∧ C.card ≤ k) ↔ realizes (columns G) (base G + k) := by
  obtain ⟨_, _, _, _, _, _, hcost⟩ := vertex_cover hn hg
  rw [hcost]
  simp only [Nat.add_le_add_iff_left]

/-- One finite deterministic program and one polynomial per source language,
    chosen before the length and the word. The tape contains the three unary
    fields followed by every bit of every column. No graph, witness or advice
    is provided to the writer. -/
def HardOnConjunctions : Prop :=
  ∀ L : SignedRepair.Language, SignedRepair.NP L →
    ∃ s a d : ℕ, ∃ M : Machine s a, ∃ writer : Writer, ∃ q, Poly q ∧ ∀ n (w : Word n),
      let v := order s a d n
      let E := graphOf M d w
      let out := columns E
      let budget := base E + (v - need d n)
      let run := writer.run (input w)
      run.1.reverse = encode (coord v) out budget ∧
      run.2 ≤ q n ∧ inputSize out budget ≤ q n ∧
      out ≠ [] ∧ out.Nodup ∧ (∀ u ∈ out, Positive u) ∧
      (L n w ↔ realizes out budget)

theorem hardOnConjunctions : HardOnConjunctions := by
  rintro L ⟨s,a,d,M,hM⟩
  obtain ⟨writer,hw⟩ := writerProg M d
  obtain ⟨q,hq,H⟩ := writer.polynomial
  refine ⟨s,a,d,M,writer,q,hq,?_⟩
  intro n w v E out budget run
  have hn := (order_bounds s a d n).1.trans (order_bounds s a d n).2
  have hg : Graph E := conflicts_graph _
  obtain ⟨ne,nd,hp,_⟩ := vertex_cover hn hg
  have printed : run.1.reverse = encode (coord v) out budget := hw n w
  obtain ⟨hs,ht⟩ := H n (input w) (input_bound w)
  refine ⟨printed,ht,?_,ne,nd,hp,(hM n w).trans ((machine_cover M d w).symm.trans
    (at_budget hn hg _))⟩
  calc
    inputSize out budget = (encode (coord v) out budget).length := (encode_length ..).symm
    _ = run.1.reverse.length := congrArg List.length printed.symm
    _ = run.1.length := List.length_reverse
    _ ≤ q n := hs

/-- Multi-output circuit minimization is NP-complete under deterministic
    polynomial-time many-one reductions, already on distinct positive
    conjunctions. Both clocks count executions of closed programs. -/
theorem multi_mcsp_np_complete : InNP ∧ HardOnConjunctions := ⟨inNP,hardOnConjunctions⟩

#print axioms vertex_cover
#print axioms transfer_gap
#print axioms multi_mcsp_np_complete

end Multi
