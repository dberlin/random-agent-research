module

public import DenseHCTriple
public import DenseHCDegrees
public import DenseHCReduction

@[expose] public section

namespace DenseHC
open Sum

variable {A I B V : Type}

theorem Uniform.triples {G : (A → Bool) → DGraph V} (hg : Uniform G) :
    Uniform (fun x => triple (G x)) := by
  constructor
  · rintro x (i|(i|i)) <;> exact id
  · rintro (i|(i|i)) (j|(j|j)) <;> first | exact hg.literal i j | exact hg.literal j i | exact local_const _
  · rintro (i|(i|i))
    · exact stable_parts (stable_const (fun _ => False))
        (stable_parts (stable_const (fun j => i = j)) (hg.col i))
    · exact stable_parts (stable_const (fun j => i = j))
        (stable_parts (stable_const (fun _ => False)) (stable_const (fun j => i = j)))
    · exact stable_parts (hg.row i)
        (stable_parts (stable_const (fun j => i = j)) (stable_const (fun _ => False)))
  · rintro (j|(j|j))
    · exact stable_parts (stable_const (fun _ => False))
        (stable_parts (stable_const (fun i => i = j)) (hg.col j))
    · exact stable_parts (stable_const (fun i => i = j))
        (stable_parts (stable_const (fun _ => False)) (stable_const (fun i => i = j)))
    · exact stable_parts (hg.row j)
        (stable_parts (stable_const (fun i => i = j)) (stable_const (fun _ => False)))

noncomputable def undirectedReduction [Fintype V] [Nonempty (I × B)]
    (G : (I × B → Bool) → DGraph V) (h : Uniform G)
    (he : ∀ x, Hamiltonian (G x) ↔ ¬Distinct x) : SignedReduction I B (Triple V) true where
  p := matrix (fun x => triple (G x))
  signed := h.triples.signed
  legal x := by
    rw [graph_matrix]
    exact ⟨h.triples.simple x, fun _ => triple_symm _⟩
  fixed x := by
    rw [graph_matrix,graph_matrix]
    exact h.triples.fixed x
  correct x := by rw [graph_matrix,triple_iff,he]

end DenseHC
