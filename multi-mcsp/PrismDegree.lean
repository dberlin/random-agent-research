module

public import PrismModel

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V I : Type} {m : Marks V I} {E : Finset (Finset V)}

private theorem offPort {i : I} {k : Fin 8} (hk : k ≠ 1) (e : Finset V) :
    new i k ∉ rep m e := by
  intro h
  obtain ⟨v,_,hv⟩ := mem_image.mp h
  rcases port_cases m e v with h | ⟨j,_,_,h⟩ <;> rw [h] at hv <;>
    simp [old, new, Ne.symm hk] at hv

private theorem fixedPort {v : V} {e : Finset V}
    (h : ∀ i, m.mark i = v → m.pick i ≠ e) (hv : v ∈ e) : old v ∈ rep m e := by
  rcases port_cases m e v with hp | ⟨i,hi,he,_⟩
  · exact mem_image.mpr ⟨v,hv,hp⟩
  · exact (h i hi he).elim

variable [Fintype I]

/-- A marked vertex exchanges its chosen incidence for the link to position 0. -/
private theorem old_lower (valid : Valid m E) (v : V) :
    #{e ∈ E | v ∈ e} ≤ #{f ∈ graph m E | old v ∈ f} := by
  by_cases h : ∃ i, m.mark i = v
  · obtain ⟨i,rfl⟩ := h
    let s := E.filter (m.mark i ∈ ·)
    let link : Finset (Vertex V I) := {old (m.mark i), new i 0}
    have hp : m.pick i ∈ s := mem_filter.mpr (valid i)
    have fresh : link ∉ (s.erase (m.pick i)).image (rep m) := by
      intro hl
      obtain ⟨e,_,he⟩ := mem_image.mp hl
      apply offPort (m := m) (i := i) (k := 0) (by decide) e
      rw [he]; simp [link]
    calc
      s.card = (insert link ((s.erase (m.pick i)).image (rep m))).card := by
        rw [card_insert_of_notMem fresh, card_image_of_injective _ (rep_injective m),
          card_erase_of_mem hp, Nat.sub_add_cancel (card_pos.mpr ⟨_,hp⟩)]
      _ ≤ _ := by
        apply card_le_card
        intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact mem_filter.mpr ⟨(mem_graph m).mpr (.inr ⟨i,by simp [block, link]⟩),by simp [link]⟩
        obtain ⟨e,he,rfl⟩ := mem_image.mp hf
        obtain ⟨hne,he⟩ := mem_erase.mp he
        obtain ⟨he,hv⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨(mem_graph m).mpr (.inl ⟨e,he,rfl⟩), fixedPort ?_ hv⟩
        intro j hj
        rw [m.mark.injective hj]
        exact hne.symm
  · apply card_le_card_of_injOn (rep m) _ (rep_injective m).injOn
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_graph m).mpr (.inl ⟨e,he,rfl⟩),
      fixedPort (fun i hi => (h ⟨i,hi⟩).elim) hv⟩

omit [Fintype I] in
private theorem distinctPairs (x : Vertex V I) {a b : Vertex V I} (hne : a ≠ b) :
    ({x,a} : Finset _) ≠ {x,b} := by
  intro eq
  have ha : a ∈ ({x,b} : Finset _) := eq ▸ (by simp : a ∈ ({x,a} : Finset _))
  have hb : b ∈ ({x,a} : Finset _) := eq.symm ▸ (by simp : b ∈ ({x,b} : Finset _))
  simp only [mem_insert, mem_singleton] at ha hb
  grind

private theorem threeLinks {x : Vertex V I} (a b c : Vertex V I) (i j k : I)
    (ha : {x,a} ∈ block m i ∨ {a,x} ∈ block m i)
    (hb : {x,b} ∈ block m j ∨ {b,x} ∈ block m j)
    (hc : {x,c} ∈ block m k ∨ {c,x} ∈ block m k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ #{f ∈ graph m E | x ∈ f} := by
  have link (u : Vertex V I) (l : I) (hu : {x,u} ∈ block m l ∨ {u,x} ∈ block m l) :
      {x,u} ∈ (graph m E).filter (x ∈ ·) := by
    rw [pair_comm u x, or_self] at hu
    exact mem_filter.mpr ⟨(mem_graph m).mpr (.inr ⟨_,hu⟩), by simp⟩
  exact two_lt_card.mpr ⟨_,link a i ha,_,link b j hb,_,link c k hc,
    distinctPairs x hab, distinctPairs x hac, distinctPairs x hbc⟩

private theorem new_lower (valid : Valid m E) (i : I) (j : Fin 8) :
    3 ≤ #{f ∈ graph m E | new i j ∈ f} := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply threeLinks (old (m.mark i)) (new i 1) (new i 2) i i i <;> simp [block, new, old]
  · have hr : new i 1 ∈ rep m (m.pick i) :=
      mem_image.mpr ⟨m.mark i,(valid i).2,port_pick m i⟩
    refine two_lt_card.mpr ⟨{new i 1, new i 0}, ?_, {new i 1, new i 5}, ?_,
      rep m (m.pick i), ?_, distinctPairs _ (by simp [new]), ?_, ?_⟩
    · rw [pair_comm]
      exact mem_filter.mpr ⟨(mem_graph m).mpr (.inr ⟨i,by simp [block]⟩),by simp⟩
    · exact mem_filter.mpr ⟨(mem_graph m).mpr (.inr ⟨i,by simp [block]⟩),by simp⟩
    · exact mem_filter.mpr ⟨(mem_graph m).mpr (.inl ⟨_,(valid i).1,rfl⟩),hr⟩
    · intro h
      apply offPort (m := m) (i := i) (k := 0) (by decide) (m.pick i)
      rw [← h]; simp
    · intro h
      apply offPort (m := m) (i := i) (k := 5) (by decide) (m.pick i)
      rw [← h]; simp
  · apply threeLinks (new i 0) (new i 3) (new i 4) i i i <;> simp [block, new]
  · apply threeLinks (new i 2) (new i 4) (new (m.next.symm i) 6) i i (m.next.symm i) <;>
      simp [block, new]
  · apply threeLinks (new i 2) (new i 3) (new (m.next.symm i) 7) i i (m.next.symm i) <;>
      simp [block, new]
  · apply threeLinks (new i 1) (new i 6) (new i 7) i i i <;> simp [block, new]
  · apply threeLinks (new i 5) (new i 7) (new (m.next i) 3) i i i <;> simp [block, new]
  · apply threeLinks (new i 5) (new i 6) (new (m.next i) 4) i i i <;> simp [block, new]

private theorem incidences {W : Type} [Fintype W] [DecidableEq W] (F : Finset (Finset W)) :
    ∑ w : W, #{f ∈ F | w ∈ f} = ∑ f ∈ F, f.card := by
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter, filter_mem_eq_inter, univ_inter]

private theorem local_bound (m : Marks V I) (E : Finset (Finset V)) :
    (graph m E \ E.image (rep m)).card ≤ 12 * Fintype.card I := by
  have sub : graph m E \ E.image (rep m) ⊆ univ.biUnion (block m) := by
    intro f hf
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hf
    exact (mem_union.mp hg).resolve_left hn
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : I, 12 := by
      apply sum_le_sum
      intro i _
      unfold block
      repeat apply Nat.le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    _ = _ := by simp [Nat.mul_comm]

/-- The lower bounds use all available incidences: representatives can supply at
most the original incidences, and each extra edge supplies at most two. -/
private theorem counts (valid : Valid m E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    (∀ x, #{f ∈ graph m E | x ∈ f} = 3) ∧
    (graph m E).card = E.card + 12 * Fintype.card I := by
  let _ : Fintype V := ⟨E.biUnion id, fun v => by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < #{e ∈ E | v ∈ e} by rw [cubic]; decide)
    exact mem_biUnion.mpr ⟨e,mem_filter.mp he⟩⟩
  have low (x : Vertex V I) (_ : x ∈ univ) : 3 ≤ #{f ∈ graph m E | x ∈ f} := by
    rcases x with v | ⟨i,j⟩
    · exact (cubic v).symm.le.trans (old_lower valid v)
    · exact new_lower valid i j
  have sub : E.image (rep m) ⊆ graph m E := subset_union_left
  have orig : ∑ e ∈ E.image (rep m), e.card ≤ Fintype.card V * 3 := by
    rw [sum_image (rep_injective m).injOn]
    calc
      _ ≤ ∑ e ∈ E, e.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by rw [← incidences]; simp [cubic]
  have extra : ∑ f ∈ graph m E \ E.image (rep m), f.card ≤
      (graph m E \ E.image (rep m)).card * 2 := by
    apply sum_le_card_nsmul _ _ 2
    intro f hf
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hf
    obtain ⟨i,hi⟩ := ((mem_graph m).mp hg).resolve_left (mt mem_image.mpr hn)
    simp only [block, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact card_le_two
  have tot := sum_le_sum low
  have limit := local_bound m E
  have eq : ∑ _ : Vertex V I, 3 = Fintype.card V * 3 + Fintype.card I * 24 := by
    simp [Vertex, Fintype.card_sum, Fintype.card_prod]; omega
  rw [eq, incidences, ← sum_sdiff sub] at tot
  constructor
  · intro x
    refine ((sum_eq_sum_iff_of_le low).mp ?_ x (mem_univ x)).symm
    rw [eq, incidences, ← sum_sdiff sub]
    omega
  · have hs := card_le_card sub
    rw [card_sdiff_of_subset sub] at extra limit
    rw [card_image_of_injective _ (rep_injective m)] at hs extra limit
    omega

/-- Arbitrary choices at both ends of an edge and fixed points of `next` are allowed. -/
theorem graph_degree [dv : DecidableEq V] [di : DecidableEq I]
    (valid : Valid m E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) (x : Vertex V I) :
    #{f ∈ graph m E | x ∈ f} = 3 := by
  have ev : dv = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  have ei : di = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst dv di
  exact (counts valid cubic).1 x

theorem graph_card [dv : DecidableEq V] (valid : Valid m E)
    (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    (graph m E).card = E.card + 12 * Fintype.card I := by
  have ev : dv = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst dv
  exact (counts valid cubic).2

#check graph_degree
#check graph_card
#print axioms graph_degree
#print axioms graph_card
end Multi.Prism
