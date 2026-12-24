module

public import ProbeQuotient

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module

/-- A fixed generator, classified by the axes on which it is fixed.
The zero generator can always be stored as a full zero table. -/
inductive Slot (m n p : ℕ) (F : Type) where
  | x (v : Fin m → F)
  | y (v : Fin n → F)
  | z (v : Fin p → F)
  | xy (v : Fin m → Fin n → F)
  | xz (v : Fin m → Fin p → F)
  | yz (v : Fin n → Fin p → F)
  | full (v : Grid m n p → F)

variable {m n p t : ℕ} {F : Type} [Field F]

def Slot.terms : Slot m n p F → Set (Grid m n p → F)
  | .x v => Set.range fun u : Fin n → Fin p → F => fun i => v i.1 * u i.2.1 i.2.2
  | .y v => Set.range fun u : Fin m → Fin p → F => fun i => v i.2.1 * u i.1 i.2.2
  | .z v => Set.range fun u : Fin m → Fin n → F => fun i => v i.2.2 * u i.1 i.2.1
  | .xy v => Set.range fun u : Fin p → F => fun i => v i.1 i.2.1 * u i.2.2
  | .xz v => Set.range fun u : Fin n → F => fun i => v i.1 i.2.2 * u i.2.1
  | .yz v => Set.range fun u : Fin m → F => fun i => v i.2.1 i.2.2 * u i.1
  | .full v => Set.range fun r : F => r • v

def Slot.space (s : Slot m n p F) := Submodule.span F s.terms

def generated (s : Fin t → Slot m n p F) : Submodule F (Grid m n p → F) :=
  ⨆ i, (s i).space

theorem generated_le (s : Fin t → Slot m n p F) (W : Submodule F (Grid m n p → F)) :
    generated s ≤ W ↔ ∀ i, ∀ T ∈ (s i).terms, T ∈ W := by
  simp only [generated, iSup_le_iff, Slot.space, Submodule.span_le, Set.subset_def,
    SetLike.mem_coe]

theorem term_mem (s : Fin t → Slot m n p F) (i : Fin t) {T} (h : T ∈ (s i).terms) :
    T ∈ generated s := (generated_le s _).mp le_rfl i T h

#check generated_le
#print axioms generated_le
#check term_mem
#print axioms term_mem
end SliceCore.Block.TensorBasis
