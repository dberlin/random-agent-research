module

public import AtomProper

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Classical

/-- Close a set under just those two-input operations whose result is
    one of the requested dictionary columns. -/
def Closed {D : Type} (T S : Finset (Table D)) := ∀ g ∈ T, MonoStep S g → g ∈ S

lemma complete {D : Type} (T : Finset (Table D)) (nf : ∀ g ∈ T, ¬ Free g)
    (all : ∀ S, Closed T S → ∀ g ∈ T, Has S g) :
    ∃ L : List (Table D), MonoProgram L ∧ L.Nodup ∧ L.toFinset = T := by
  have build (n : ℕ) (le : n ≤ T.card) : ∃ L : List (Table D),
      MonoProgram L ∧ L.Nodup ∧ L.toFinset ⊆ T ∧ L.toFinset.card = n := by
    induction n with
    | zero => exact ⟨[],.nil,List.nodup_nil,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨L,p,nd,sub,c⟩ := ih (by omega)
      have no : ¬ Closed T L.toFinset := by
        intro h
        have eq : T ⊆ L.toFinset := fun g hg => (all _ h _ hg).resolve_left (nf _ hg)
        have := card_le_card eq
        omega
      unfold Closed at no
      push Not at no
      obtain ⟨g,hg,step,fresh⟩ := no
      refine ⟨g::L,.cons p step,List.nodup_cons.mpr ⟨fun e => fresh (List.mem_toFinset.mpr e),nd⟩,?_,?_⟩
      · rw [List.toFinset_cons]; exact insert_subset hg sub
      · rw [List.toFinset_cons,card_insert_of_notMem fresh,c]
  obtain ⟨L,p,nd,sub,c⟩ := build T.card le_rfl
  exact ⟨L,p,nd,eq_of_subset_of_card_le sub c.ge⟩

lemma guard_free (s : ℕ) (b : Bit) : Free (guardBit s b) := by
  have := b.isLt
  by_cases e : b.val = 0
  · exact Or.inl (by funext z X; simp [guardBit,e,guard])
  · have one : b.val = 1 := by omega
    exact Or.inr ⟨0,by funext z X; simp [guardBit,one,mono]⟩

end Multi.UnorderedGap.Atoms
