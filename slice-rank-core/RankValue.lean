module

public import RectBox

@[expose] public section
noncomputable section
namespace SliceCore.Rect
open Classical

variable {I F : Type} [Field F] [Fintype I] [Nonempty I] {A : I → Type} [∀ i, Fintype (A i)]

/-- Slice along one axis, indexing its indicator functions by `Fin`. -/
theorem exists_decomp (T : (∀ i, A i) → F) : ∃ l, Nonempty (Decomp T l) := by
  obtain ⟨s, _⟩ := Finset.univ_nonempty (α := I)
  let e := Fintype.equivFin (A s)
  refine ⟨Fintype.card (A s), ⟨⟨fun _ => s, fun j v => if j = e v then 1 else 0,
    fun j x => T (Function.update x s (e.symm j)), ?_, ?_⟩⟩⟩
  · intro j x y h
    apply congrArg T
    funext i
    by_cases hi : i = s
    · subst i; simp
    · simp only [Function.update_of_ne hi, h i hi]
  · intro x
    simp [ite_mul, Function.update_eq_self]

def rank (T : (∀ i, A i) → F) : ℕ := Nat.find (exists_decomp T)

theorem has_rank (T : (∀ i, A i) → F) : HasRank T (rank T) :=
  ⟨Nat.find_spec (exists_decomp T), fun _ => Nat.find_min' (exists_decomp T)⟩

theorem truncated (T : (∀ i, A i) → F) (S : ∀ i, Finset (A i)) (k : ℕ)
    (pres : ∀ (l : ℕ) (slot : Fin l → I),
      (Feasible T slot → Feasible (keep S T) slot) ∧
      (l < k → Feasible (keep S T) slot → Feasible T slot)) :
    min k (rank (keep S T)) = min k (rank T) := by
  apply le_antisymm
  · obtain ⟨D⟩ := (has_rank T).1
    obtain ⟨D', _⟩ := (pres _ D.slot).1 ⟨D, rfl⟩
    exact min_le_min_left k ((has_rank (keep S T)).2 _ ⟨D'⟩)
  · refine le_min (min_le_left _ _) ?_
    rcases lt_or_ge (rank (keep S T)) k with h | h
    · obtain ⟨D⟩ := (has_rank (keep S T)).1
      obtain ⟨D', _⟩ := (pres _ D.slot).2 h ⟨D, rfl⟩
      exact (min_le_right _ _).trans ((has_rank T).2 _ ⟨D'⟩)
    · exact (min_le_left _ _).trans h

theorem rank_map_le (T : (∀ i, A i) → F) {E : Type} [Field E] (g : F →+* E) :
    rank (fun x => g (T x)) ≤ rank T := by
  obtain ⟨D⟩ := (has_rank T).1
  refine (has_rank (fun x => g (T x))).2 _ ⟨⟨D.slot, fun j v => g (D.factor j v),
    fun j x => g (D.rest j x), fun j x y h => congrArg g (D.away j x y h), ?_⟩⟩
  intro x
  simp only [D.eq_sum x, map_sum, map_mul]

#print axioms rank
#print axioms has_rank
#print axioms truncated
#print axioms rank_map_le
end SliceCore.Rect
