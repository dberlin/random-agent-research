module

public import Menu

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Finset Classical

variable {r b : ℕ} {J V : Type} [Fintype J] [Fintype V]
  {M : Menu r b J V} {D : Finset (Outer r J V)}

private def group (D : Finset (Outer r J V)) (i : Fin r) :=
  D.filter (fun a => ∃ u : J ⊕ V, a = .inl (i,u))

private lemma charges (h : Paid M D) (i : Fin r) :
    Fintype.card J + b ≤ (group D i).card ∧
    ((∀ j, x i j ∈ D) → Fintype.card J + b < (group D i).card) := by
  let E := univ.filter fun v => y i v ∈ D
  have hit : M.graph.Covers E := by
    intro a ha
    obtain ⟨t, ht⟩ := h.inner i a ha
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  have count (U : Finset V) (sub : U ⊆ E) (f : J → Outer r J V)
      (inj : Function.Injective f) (hf : ∀ j, f j ∈ group D i)
      (sep : ∀ j v, v ∈ U → f j ≠ y i v) :
      Fintype.card J + U.card ≤ (group D i).card := by
    have hd : Disjoint (univ.image f) (U.image (y (J := J) i)) := by
      rw [disjoint_left]
      intro z hz hu
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      obtain ⟨v, hv, eq⟩ := mem_image.mp hu
      exact sep j v hv eq.symm
    have le : univ.image f ∪ U.image (y (J := J) i) ⊆ group D i := by
      apply union_subset
      · exact image_subset_iff.mpr fun j _ => hf j
      · apply image_subset_iff.mpr
        intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp (sub hv)).2, _, rfl⟩
    have iy : Function.Injective (y (J := J) (V := V) i) := by
      intro u v eq; simpa [y] using eq
    simpa only [card_union_of_disjoint hd, card_image_of_injective _ inj,
      card_image_of_injective _ iy, card_univ] using card_le_card le
  constructor
  · obtain ⟨U, sub, hu, free⟩ := M.base E hit
    let f (j : J) : Outer r J V := if x i j ∈ D then x i j else y i (M.mark j)
    refine (Nat.add_le_add_left hu _).trans (count U sub f ?_ ?_ ?_)
    · intro j l eq
      unfold f at eq
      split at eq <;> split at eq <;> simp [x, y, M.inj.eq_iff] at eq <;> assumption
    · intro j
      unfold f
      split
      · exact mem_filter.mpr ⟨by assumption, _, rfl⟩
      · exact mem_filter.mpr ⟨(h.link i j).resolve_left (by assumption), _, rfl⟩
    · intro j v hv
      unfold f
      split
      · simp [x, y]
      · intro eq
        have : M.mark j = v := by simpa [y] using eq
        exact free j (this.symm ▸ hv)
  · intro full
    have le := count E (Subset.refl _) (x i) (by intro j l e; simpa [x] using e)
      (fun j => mem_filter.mpr ⟨full j, _, rfl⟩) (by intros; simp [x, y])
    have := M.lower E hit
    omega

/-- The baseline excludes all new marks. At equality each group omits an
X, and the tuple of those omissions requires one additional mark. -/
theorem Paid.price (h : Paid M D) :
    r * (Fintype.card J + b) + 1 ≤ D.card ∧
    r * (Fintype.card J + b) ≤ (D.filter fun v => v ∉ Set.range w).card := by
  let U := univ.biUnion (group D)
  have su : U ⊆ D.filter fun v => v ∉ Set.range w := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨hd, u, rfl⟩ := mem_filter.mp hvi
    exact mem_filter.mpr ⟨hd, by rintro ⟨e, he⟩; cases he⟩
  have sd : U ⊆ D := su.trans (filter_subset _ _)
  have card : U.card = ∑ i, (group D i).card := by
    apply card_biUnion
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨_, u, rfl⟩ := mem_filter.mp hi
    obtain ⟨_, u', eq⟩ := mem_filter.mp hj
    exact hij (Prod.mk.inj (Sum.inl.inj eq)).1
  have const : ∑ _i : Fin r, (Fintype.card J + b) = r * (Fintype.card J + b) := by simp
  have base : r * (Fintype.card J + b) ≤ U.card := by
    rw [card, ← const]
    exact sum_le_sum fun i _ => (charges h i).1
  refine ⟨?_, base.trans (card_le_card su)⟩
  by_cases miss : ∀ i, ∃ j, x i j ∉ D
  · choose e he using miss
    have hw := (h.prim e).resolve_left (by rintro ⟨i, hi⟩; exact he i hi)
    have out : w e ∉ U := fun hv => (mem_filter.mp (su hv)).2 ⟨e, rfl⟩
    have le := card_le_card (insert_subset hw sd)
    rw [card_insert_of_notMem out] at le
    omega
  · push Not at miss
    obtain ⟨i, hi⟩ := miss
    have lt : r * (Fintype.card J + b) < U.card := by
      rw [card, ← const]
      exact sum_lt_sum (fun j _ => (charges h j).1) ⟨i, mem_univ _, (charges h i).2 hi⟩
    exact lt.trans_le (card_le_card sd)

omit [Fintype V] in
/-- One optimal inner cover per group pays for its one missing X. -/
theorem plan (M : Menu r b J V) (e : Fin r → J) :
    ∃ C : Finset (Outer r J V), Paid M C ∧ w e ∈ C ∧
      C.card ≤ r * (Fintype.card J + b) + 1 ∧ ∀ i, x i (e i) ∉ C := by
  choose B hit mark size using M.pick
  let A (i : Fin r) : Finset (Outer r J V) :=
    ((univ.erase (e i)).image (x i)) ∪ (B (e i)).image (y i)
  let C := insert (w e) (univ.biUnion A)
  have hx (i : Fin r) (j : J) : x i j ∈ C ↔ j ≠ e i := by
    simp [C, w, A, x, y, and_comm]
  have hy (i : Fin r) (v : V) (hv : v ∈ B (e i)) : y i v ∈ C :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ (mem_image_of_mem _ hv)⟩)
  have hw : w e ∈ C := mem_insert_self _ _
  refine ⟨C, ⟨?_, ?_, ?_⟩, hw, ?_, fun i hi => (hx _ _).mp hi rfl⟩
  · intro f
    by_cases eq : f = e
    · exact .inr (eq.symm ▸ hw : w f ∈ C)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
    exact .inl ⟨i, (hx _ _).mpr hi⟩
  · intro i j
    by_cases eq : j = e i
    · subst j; exact .inr (hy i _ (mark _))
    exact .inl ((hx _ _).mpr eq)
  · intro i a ha
    obtain ⟨t, ht⟩ := hit (e i) a ha
    exact ⟨t, hy i _ ht⟩
  · have bound (i : Fin r) : (A i).card ≤ Fintype.card J + b := by
      refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      have := size (e i)
      have pos := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨e i⟩)
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun i _ => bound i)

#print axioms Paid.price
#print axioms plan
end SliceCore.Menu
