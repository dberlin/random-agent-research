module

public import Menu
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Classical Finset

variable {r b : ℕ} {J V : Type}

/-- Keep any subfamily of marked positions without changing the support. -/
def select {A : Type} (M : Menu r b J V) (f : A ↪ J) : Menu r b A V where
  graph := M.graph
  ord := M.ord
  mark := M.mark ∘ f
  last j := M.last (f j)
  inj := M.inj.comp f.injective
  lower := M.lower
  base C h := by
    obtain ⟨D, sub, count, out⟩ := M.base C h
    exact ⟨D, sub, count, fun j => out (f j)⟩
  pick j := M.pick (f j)

private def extra (M : Menu r b J V) : Support (Fin (r+1)) (V ⊕ Fin (r+1)) where
  part := Sum.elim M.graph.part id
  edges := insert Sum.inr (M.graph.edges.image (fun a i => Sum.inl (a i)))
  placed := by
    intro a ha i
    rcases mem_insert.mp ha with rfl | ha
    · rfl
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    exact M.graph.placed u hu i

variable [Fintype V]

private theorem extra_order (M : Menu r b J V) (hr : 2 ≤ r) : (extra M).Ordered := by
  obtain ⟨z, hz⟩ := M.ord
  let L := ∑ v, |z v|
  have lim (v) : |z v| ≤ L := single_le_sum (f := fun v => |z v|)
    (fun _ _ => abs_nonneg _) (mem_univ v)
  let i : Fin (r+1) := ⟨0, by omega⟩
  let j := Fin.last r
  have ne : j ≠ i := by simp [i, j]; omega
  let q (v : V ⊕ Fin (r+1)) := Sum.elim z (fun t => if t = i then L+1 else -L-1) v
  refine ⟨q, ?_⟩
  intro a ha c hc hne
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
  · exact (hne rfl).elim
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    refine ⟨j, ?_⟩
    have := (abs_le.mp (lim (u j))).1
    simp only [q, Sum.elim_inr, Sum.elim_inl, ite_eq_right ne]
    omega
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    refine ⟨i, ?_⟩
    have := (abs_le.mp (lim (u i))).2
    simp only [q, Sum.elim_inr, Sum.elim_inl, ite_true]
    omega
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
    exact hz u hu v hv (by rintro rfl; exact hne rfl)

/-- A disjoint edge adds exactly one to the unmarked cost and to the optimum. -/
private def pad (M : Menu r b J V) (hr : 2 ≤ r) : Menu r (b+1) J (V ⊕ Fin (r+1)) := by
  have pull (C) (h : (extra M).Covers C) :
      ∃ i : Fin (r+1), Sum.inr i ∈ C ∧ M.graph.Covers (univ.filter fun v => Sum.inl v ∈ C) := by
    obtain ⟨i, hi⟩ := h Sum.inr (mem_insert_self _ _)
    refine ⟨i, hi, ?_⟩
    intro a ha
    obtain ⟨s, hs⟩ := h (fun t => .inl (a t)) (mem_insert_of_mem (mem_image.mpr ⟨a, ha, rfl⟩))
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  let push (i : Fin (r+1)) (D : Finset V) := insert (Sum.inr i) (D.image (Sum.inl : V → V ⊕ Fin (r+1)))
  have size (i D) : (push i D).card = D.card + 1 := by
    unfold push
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective]
  have sub (C : Finset (V ⊕ Fin (r+1))) (i) (hi : Sum.inr i ∈ C) (D : Finset V)
      (hd : D ⊆ univ.filter fun v => Sum.inl v ∈ C) : push i D ⊆ C :=
    insert_subset hi (image_subset_iff.mpr fun _ hv => (mem_filter.mp (hd hv)).2)
  refine ⟨extra M, extra_order M hr, Sum.inl ∘ M.mark, M.last,
    Sum.inl_injective.comp M.inj, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨i, hi, h⟩ := pull C hc
    obtain ⟨D, hd, le, out⟩ := M.base _ h
    refine ⟨push i D, sub C i hi D hd, by rw [size]; omega, ?_⟩
    intro j
    simp [push, out]
  · intro C hc
    obtain ⟨i, hi, h⟩ := pull C hc
    have le := card_le_card (sub C i hi _ (Subset.refl _))
    rw [size] at le
    exact (Nat.add_le_add_right (M.lower _ h) 1).trans le
  · intro j
    obtain ⟨D, hit, hm, le⟩ := M.pick j
    refine ⟨push (Fin.last r) D, ?_, mem_insert_of_mem (mem_image_of_mem _ hm), by rw [size]; omega⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨Fin.last r, mem_insert_self _ _⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨i, hi⟩ := hit u hu
    exact ⟨i, mem_insert_of_mem (mem_image_of_mem _ hi)⟩

theorem padded (M : Menu r b J V) (hr : 2 ≤ r) (p : ℕ) :
    ∃ (U : Type) (_ : Fintype U), Nonempty (Menu r (b+p) J U) := by
  induction p with
  | zero => exact ⟨V, inferInstance, ⟨M⟩⟩
  | succ p ih =>
    obtain ⟨U, inst, ⟨N⟩⟩ := ih
    exact ⟨U ⊕ Fin (r+1), inferInstance, ⟨N.pad hr⟩⟩

/-- A minimum cover is irredundant, so every paid mark is critical. -/
theorem hard (F : Type) [Field F] [Fintype J] [Nonempty J] (M : Menu r b J V) :
    Hard F r (b+1) (Fintype.card J) := by
  have crit (j) : M.graph.Critical (b+1) (M.mark j) := by
    obtain ⟨C, hc, hm, le⟩ := M.pick j
    refine ⟨C, le_antisymm le (M.lower C hc), hc, hm, ?_⟩
    by_contra! no
    have cover : M.graph.Covers (C.erase (M.mark j)) := by
      intro a ha
      obtain ⟨i, hi, ne⟩ := no a ha
      exact ⟨i, mem_erase.mpr ⟨ne, hi⟩⟩
    exact (card_erase_lt_of_mem hm).not_ge (le.trans (M.lower _ cover))
  obtain ⟨rank, dim, box⟩ := Support.sharp_of_critical F M.ord M.lower M.mark M.inj
    (Fin.last r) M.last crit
  exact ⟨V, inferInstance, M.graph, rank, dim, box⟩

#print axioms padded
#print axioms hard
end SliceCore.Menu
