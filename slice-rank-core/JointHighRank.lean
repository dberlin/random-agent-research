module

public import JointTail

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {T : Fin m → ℕ} {c : Fin m → Fin m}

/-- Removing the zero columns outside the high tuples preserves rank, even if none remain. -/
theorem upper_rank (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (I : Finset (Fin m)) (H : ℕ) :
    (upperMatrix idx f I H).rank = (fullCut (upperPart idx f I H) I).rank := by
  let M := cutMatrix (fun a => a ∈ I) (upperPart idx f I H)
  have high (x : Low X I) (z : Outside X I) :
      (∀ a ∉ I, H < idx a (stitch I x z a)) ↔ ∀ a : {a // a ∉ I}, H < idx a (z a) := by
    constructor
    · intro h a
      simpa [stitch, a.property] using h a a.property
    · intro h a ha
      simpa [stitch, ha] using h ⟨a, ha⟩
  have eq : upperMatrix idx f I H = M.submatrix id (Subtype.val : High idx I H → _) := by
    ext x z
    change f (stitch I x z.val) = upperPart idx f I H (stitch I x z.val)
    exact (ite_eq_left ((high x z.val).mpr z.property)).symm
  have cut := fullCut_rank (upperPart idx f I H) (fun a => a ∈ I)
  rw [show univ.filter (fun a => a ∈ I) = I by ext; simp] at cut
  rw [eq, cut]
  refine (rank_on_support M id Subtype.val ?_).symm
  intro x z hn
  refine ⟨⟨x, rfl⟩, ⟨⟨z, (high x z).mp ?_⟩, rfl⟩⟩
  by_contra h
  exact hn (show upperPart idx f I H (stitch I x z) = 0 from ite_eq_right h)

/-- A supported cell wholly above the outside threshold keeps its witness. -/
theorem upper_on_cell (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (I : Finset (Fin m)) (H : ℕ)
    (hc : c ∈ cells T idx f) (hi : ∀ a ∉ I, ∀ u ∈ band T idx a (c a), H < idx a u) :
    c ∈ cells T idx (upperPart idx f I H) := by
  obtain ⟨x, hx, hcell⟩ := mem_cells.mp hc
  refine mem_cells.mpr ⟨x, ?_, hcell⟩
  rwa [upperPart, ite_eq_left (fun a ha => hi a ha _ (hcell a))]

#check upper_rank
#print axioms upper_rank
#check upper_on_cell
#print axioms upper_on_cell
end SliceCore.Block.Joint
