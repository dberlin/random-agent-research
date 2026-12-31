module

public import CoverLoss
public import TapeVerifier

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical Finset
attribute [local instance high] columnEq

/-- Transfer a particular accepted witness. In contrast to the decision
    equivalence, neither the list of gates nor its length may be changed. -/
lemma witness_program {n : ℕ} {E : Finset (Finset (Fin n))} {s : ℕ}
    {l : List (Bits (CodeBit n))} (accepted : verify (columns E) s l = true) :
    l.length ≤ s ∧ Program (l.map readBits) ∧
      ∀ f ∈ targets (code n) (aux n) E, Has (l.map readBits).toFinset f := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,program_iff,List.all_eq_true,
    List.any_eq_true,matches_iff] at accepted
  refine ⟨accepted.1.1,accepted.1.2,fun f hf => ?_⟩
  have mem : printBits f ∈ columns E := by
    rw [columns,emit,List.mem_append]
    rcases mem_union.mp hf with a|e
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp a
      exact .inl (List.mem_map.mpr ⟨t,(ordered_mem ..).mpr ht,rfl⟩)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp e
      exact .inr (List.mem_map.mpr ⟨t,(ordered_mem ..).mpr ht,rfl⟩)
  obtain ⟨q,hq,eq⟩ := accepted.2 _ mem
  rw [read_print] at eq
  exact (mem_sources l f).mp (eq.symm ▸ hq)

/-- Witness payload and row order of the binary verifier (guard high). -/
def witness {n : ℕ} (E : Finset (Finset (Fin n))) (s : ℕ) (l : List (Bits (CodeBit n))) : Check.Data :=
  ⟨CodeBit n,inferInstance,_,coord n,columns E,s,l⟩

lemma row_count (v : Check.Data) : rows v.D = v.height := by
  simpa [rows] using Fintype.card_congr (rowEquiv v.idx)

def verifierRows (v : Check.Data) : Equiv.Perm (Fin (rows v.D)) :=
  ((finCongr (row_count v)).trans (rowEquiv v.idx).symm).trans (Fintype.equivFin v.Row)

lemma verifier_row (v : Check.Data) (j : Fin (rows v.D)) :
    (Fintype.equivFin v.Row).symm (verifierRows v j) = v.row (finCongr (row_count v) j) := by
  exact (Fintype.equivFin v.Row).symm_apply_apply (v.row (finCongr (row_count v) j))

end Multi.CoverScan
