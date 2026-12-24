module

public import RankValue

@[expose] public section
noncomputable section
namespace SliceCore.Rect

variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- The same coordinate sets preserve all short lists and all truncated ranks,
even for combinations whose coefficients are chosen in the extension field. -/
theorem family (T : J → (∀ i, A i) → F) (q : ℕ) :
    ∃ S : ∀ i, Finset (A i),
      (∀ i, (S i).card ≤ Fintype.card J * bound q (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E),
      let U := fun x => ∑ j, a j * g (T j x)
      (∀ l < q, ∀ slot : Fin l → I, Feasible U slot ↔ Feasible (keep S U) slot) ∧
      min q (rank (keep S U)) = min q (rank U) := by
  obtain ⟨S, size, pres⟩ := family_core T q
  refine ⟨S, size, ?_⟩
  intro E _ g a
  have h := pres E g a
  exact ⟨fun l hl slot => ⟨(h l slot).1, (h l slot).2 hl⟩, truncated _ S q h⟩

/-- Taking the threshold equal to the base rank preserves the actual rank
in every extension, not just its truncation. -/
theorem exact_extensions (T : (∀ i, A i) → F) :
    ∃ S : ∀ i, Finset (A i), (∀ i, (S i).card ≤ bound (rank T) (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E),
      let U := fun x => g (T x)
      (∀ l < rank T, ∀ slot : Fin l → I, Feasible U slot ↔ Feasible (keep S U) slot) ∧
      rank (keep S U) = rank U := by
  obtain ⟨S, size, pres⟩ := core T (rank T)
  refine ⟨S, size, ?_⟩
  intro E _ g
  have h := pres E g
  refine ⟨fun l hl slot => ⟨(h l slot).1, (h l slot).2 hl⟩, ?_⟩
  let U := fun x => g (T x)
  have cut := truncated U S (rank T) h
  obtain ⟨D⟩ := (has_rank U).1
  obtain ⟨D', _⟩ := (h _ D.slot).1 ⟨D, rfl⟩
  have le : rank (keep S U) ≤ rank U := (has_rank (keep S U)).2 _ ⟨D'⟩
  have map : rank U ≤ rank T := rank_map_le T g
  rwa [min_eq_right (le.trans map), min_eq_right map] at cut

/-- The high-rank hypothesis concerns nonzero base-field combinations only. -/
theorem high_family (T : J → (∀ i, A i) → F) (q : ℕ)
    (high : ∀ a : J → F, a ≠ 0 → q ≤ rank (fun x => ∑ j, a j * T j x)) :
    ∃ S : ∀ i, Finset (A i),
      (∀ i, (S i).card ≤ Fintype.card J * bound q (Fintype.card I - 1)) ∧
      ∀ a : J → F, a ≠ 0 → q ≤ rank (keep S (fun x => ∑ j, a j * T j x)) := by
  obtain ⟨S, size, pres⟩ := family T q
  refine ⟨S, size, fun a ha => ?_⟩
  have eq : min q (rank (keep S (fun x => ∑ j, a j * T j x))) =
      min q (rank (fun x => ∑ j, a j * T j x)) := (pres F (RingHom.id F) a).2
  rw [min_eq_left (high a ha)] at eq
  exact min_eq_left_iff.mp eq

#print axioms family
#print axioms exact_extensions
#print axioms high_family
end SliceCore.Rect
