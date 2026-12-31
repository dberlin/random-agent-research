module

public import DenseHCInstall
public import DenseHCTransport

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type}

noncomputable def arcCount (F : DGraph V) := size (fun e : V × V => F e.1 e.2)

variable [Fintype V] {F : DGraph V} {p : Labels V I} {f : V → V}

theorem occupied_rows (F : DGraph V) : size (fun i => ¬ EndRow F i) ≤ arcCount F := by
  let X := {i // ¬ EndRow F i}
  have ex : ∀ i : X, ∃ j, F i j := by
    intro i
    by_contra h
    exact i.2 (fun j e => h ⟨j,e⟩)
  choose g hg using ex
  let toArc : X → {e : V × V // F e.1 e.2} := fun i => ⟨(i, g i), hg i⟩
  have hi : Function.Injective toArc :=
    fun _ _ he => Subtype.ext (congrArg (fun e => e.val.1) he)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective toArc hi)

theorem occupied_cols (F : DGraph V) : size (fun j => ¬ StartCol F j) ≤ arcCount F := by
  let X := {j // ¬ StartCol F j}
  have ex : ∀ j : X, ∃ i, F i j := by
    intro j
    by_contra h
    exact j.2 (fun i e => h ⟨i,e⟩)
  choose g hg using ex
  let toArc : X → {e : V × V // F e.1 e.2} := fun j => ⟨(g j, j), hg j⟩
  have hi : Function.Injective toArc :=
    fun _ _ he => Subtype.ext (congrArg (fun e => e.val.2) he)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective toArc hi)

theorem free_rows (p : Labels V I) (F : DGraph V) (a : I) :
    size (p.X a) ≤ Nat.card (FreeR p F a) + arcCount F := by
  have h : size (p.X a) ≤ size (fun i => EndRow F i ∧ p.row i = a) +
      size (fun i => ¬ EndRow F i) := by
    apply size_union_le
    intro i hi
    exact (em (EndRow F i)).imp_left fun h => ⟨h,hi⟩
  exact h.trans (add_le_add le_rfl (occupied_rows F))

theorem free_cols (p : Labels V I) (F : DGraph V) (a : I) :
    size (p.Y a) ≤ Nat.card (FreeC p F a) + arcCount F := by
  have h : size (p.Y a) ≤ size (fun i => StartCol F i ∧ p.col i = a) +
      size (fun i => ¬ StartCol F i) := by
    apply size_union_le
    intro i hi
    exact (em (StartCol F i)).imp_left fun h => ⟨h,hi⟩
  exact h.trans (add_le_add le_rfl (occupied_cols F))

theorem segment_shores (a : I) (hb : Balanced p F) (hf : Completion p F f)
    (d : Segments f (fun i => EndRow F i ∧ p.row i = a)) :
    Shore (p.X a) (fun i : FreeR p F a => i.val) (arcCount F) ∧
    Shore (p.Y a) d.first (arcCount F) := by
  refine ⟨⟨Subtype.val_injective, fun i => i.2.2, free_rows _ _ _⟩,
    ⟨d.first_inj, ?_, ?_⟩⟩
  · intro i
    let j := d.order.symm i
    have e := (hf.2 j).resolve_left (j.2.1 _)
    exact e.2.2.symm.trans j.2.2
  · have h := free_cols p F a
    rw [← hb a] at h
    exact h

end DenseHC.Factor
