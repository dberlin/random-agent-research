module

public import TMResult

@[expose] public section
namespace Multi
open Exec
open SignedRepair (Machine Word Poly)

private theorem at_budget {n : ℕ} {G : Finset (Finset (Fin n))} (hn : 2 ≤ n) (hg : Graph G)
    (k : ℕ) : (∃ C, Cover G C ∧ C.card ≤ k) ↔ realizes (columns G) (base G + k) := by
  obtain ⟨_, _, _, _, _, _, hcost⟩ := vertex_cover hn hg
  rw [hcost]
  simp only [Nat.add_le_add_iff_left]

/-- One deterministic polynomial-time one-tape transducer per source language.
    Its entire output, including the unary fields and threshold, is fixed by
    the input word. The expression program also has explicit word and bit bounds. -/
def HardOnConjunctions : Prop :=
  ∀ L : SignedRepair.Language, SignedRepair.NP L →
    ∃ s a d : ℕ, ∃ M : Machine s a, ∃ writer : Writer,
      TM.Prints (TM.emitted writer) ∧ ∃ q, Poly q ∧ ∀ n (w : Word n),
      let v := order s a d n
      let E := graphOf M d w
      let out := columns E
      let budget := base E + (v - need d n)
      let run := writer.run (input w)
      run.1.reverse = encode (coord v) out budget ∧
      run.2 ≤ q n ∧ inputSize out budget ≤ q n ∧
      bitCost (writer.words (input w)) ≤ q n ∧
      (∀ k ∈ writer.words (input w), k ≤ q n) ∧
      out ≠ [] ∧ out.Nodup ∧ (∀ u ∈ out, Positive u) ∧
      (L n w ↔ realizes out budget) ∧
      TM.emitted writer (List.ofFn w) = encode (coord v) out budget ∧
      (L n w ↔ YesTape (TM.emitted writer (List.ofFn w)))

theorem hardOnConjunctions : HardOnConjunctions := by
  rintro L ⟨s,a,d,M,hM⟩
  obtain ⟨writer,hw⟩ := writerProg M d
  obtain ⟨q,hq,H⟩ := writer.polynomial
  obtain ⟨r,hr,R⟩ := writer.bit_polynomial (Poly.arg.add (.const 1))
  refine ⟨s,a,d,M,writer,TM.writer_simulation writer,_,hq.add hr,?_⟩
  intro n w v E out budget run
  have hn := (order_bounds s a d n).1.trans (order_bounds s a d n).2
  have hg : Graph E := conflicts_graph _
  obtain ⟨ne,nd,hp,_⟩ := vertex_cover hn hg
  have printed : run.1.reverse = encode (coord v) out budget := hw n w
  obtain ⟨hs,ht⟩ := H n (input w) (input_bound w)
  obtain ⟨hb,hk⟩ := R n (input w) (input_bound w)
  have emitted : TM.emitted writer (List.ofFn w) = encode (coord v) out budget := by
    rw [TM.emitted,TM.wordEnv_ofFn]; exact printed
  have iff : L n w ↔ realizes out budget :=
    (hM n w).trans ((machine_cover M d w).symm.trans (at_budget hn hg _))
  refine ⟨printed,ht.trans (Nat.le_add_right ..),?_,hb.trans (Nat.le_add_left ..),
    fun k h => (hk k h).trans (Nat.le_add_left ..),ne,nd,hp,iff,emitted,?_⟩
  · calc
    inputSize out budget = (encode (coord v) out budget).length := (encode_length ..).symm
    _ = run.1.reverse.length := congrArg List.length printed.symm
    _ = run.1.length := List.length_reverse
    _ ≤ q n := hs
    _ ≤ q n + r n := Nat.le_add_right ..
  · rw [emitted]
    exact iff.trans (yes_encode (coord v) out budget ne).symm

/-- For the converse, compose the word-level reduction and verifier. This
    does not depend on the Turing-machine membership theorem below. -/
theorem word_np_iff (L : SignedRepair.Language) : WordNP L ↔ SignedRepair.NP L := by
  refine ⟨TM.word_to_tape,fun h => ?_⟩
  obtain ⟨s,a,d,M,writer,_,_,_,hw⟩ := hardOnConjunctions L h
  apply word_of_reduction writer
  intro n w
  obtain ⟨printed,_,_,_,_,ne,_,_,ok,_⟩ := hw n w
  exact ⟨_,_,_,coord (order s a d n),_,_,ne,printed,ok⟩

/-- The full binary language is in one-tape NP. Every language in that same
    class reduces to it by a deterministic polynomial-time one-tape writer. -/
theorem multi_mcsp_np_complete : SignedRepair.NP multiMCSP ∧ HardOnConjunctions :=
  ⟨(word_np_iff multiMCSP).mp word_membership,hardOnConjunctions⟩

#print axioms vertex_cover
#print axioms transfer_gap
#print axioms Exec.encode_injective
#print axioms Exec.Expr.bit_polynomial
#print axioms Exec.Writer.bit_polynomial
#print axioms TM.expression_simulation
#print axioms TM.writer_simulation
#print axioms yes_encode
#print axioms word_np_iff
#print axioms multi_mcsp_np_complete

end Multi
