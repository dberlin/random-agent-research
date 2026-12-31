module

public import AtomSides

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Schedule Classical
variable {s : ℕ}

private lemma split_guard (b : Bit) : b = 0 ∨ b = 1 := by
  have h := b.isLt
  rcases show b.val = 0 ∨ b.val = 1 by omega with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

lemma guarded {b : Bit} {z : Bool} {X : Finset (Data s)} (hit : guardBit s b z X) :
    z = true ∨ (0 : Data s) ∈ X := hit.imp And.right And.right

private lemma side_hit {b : Bit} {z : Bool} {X : Finset (Data s)} {i : A s} {k : ℕ}
    (h : side s i b k z X) : (z = true ∨ (0 : Data s) ∈ X) ∧ ∃ j : D s, j.succ ∈ X := by
  obtain ⟨r,_,_,term⟩ := h.2
  obtain ⟨j,hj⟩ := nonempty r
  exact ⟨guarded h.1,j,term j j.isLt hj⟩

lemma served {g : Table (Data s)} (hg : g ∈ dictionary s) {z : Bool} {X : Finset (Data s)}
    (h : g z X) : (z = true ∨ (0 : Data s) ∈ X) ∧ ∃ j : D s, j.succ ∈ X := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  have active := (mem_filter.mp hu).2
  simp only [enabled] at active
  simp only [column] at h
  split at h
  · rename_i lo
    have ex : ∃ j : D s, j.val ≤ u.1.val ∧ j ∈ address s u.2.1 := by
      rcases active with ⟨_,_,e⟩|⟨e,_⟩|e
      · exact e
      · omega
      · omega
    obtain ⟨j,hj,mem⟩ := ex
    exact ⟨guarded h.1,j,h.2 j (by omega) mem⟩
  split at h
  · exact side_hit h
  · exact h.elim side_hit side_hit

lemma atom_mem (i : A s) : atom s i ∈ dictionary s := by
  let r : R s := ⟨0,(by have := count_pos s; omega)⟩
  let u : Slot s := (⟨dim s+1,by omega⟩,r,0,i)
  have e : enabled s u := Or.inr (Or.inr rfl)
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,by simp [column,u]⟩

lemma nonfree {g : Table (Data s)} (h : g ∈ dictionary s) : ¬ Free g := by
  rintro (rfl|⟨i,rfl⟩)
  · obtain ⟨j,hj⟩ := (served h (z:=true) (X:=∅) rfl).2
    exact notMem_empty _ hj
  · obtain ⟨z,j,hj⟩ := served h (z:=false) (X:={i}) subset_rfl
    have eq : (0 : Data s) = i := mem_singleton.mp (z.resolve_left Bool.false_ne_true)
    exact Fin.succ_ne_zero j ((mem_singleton.mp hj).trans eq.symm)

lemma proper {g : Table (Data s)} (h : g ∈ dictionary s) (na : ∀ i, g ≠ atom s i) :
    (∀ X, ¬g false X) ∨ ∀ z X, (0 : Data s) ∉ X → ¬g z X := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  have force (z X) (e : column s u z X) : guardBit s u.2.2.1 z X := by
    simp only [column] at e
    split at e
    · exact e.1
    · rename_i late
      split at e
      · exact e.1
      · rename_i last
        exact False.elim (na u.2.2.2 (by simp [column,late,last]))
  rcases split_guard u.2.2.1 with h|h
  · exact Or.inl fun X e => by have := force false X e; simp [guardBit,h] at this
  · exact Or.inr fun z X off e => by have := force z X e; simp [guardBit,h,off] at this

end Multi.UnorderedGap.Atoms
