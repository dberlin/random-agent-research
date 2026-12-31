module

public import LabelMarkers

@[expose] public section
noncomputable section
namespace Multi.LabelPrice
open Finset
open scoped Classical
variable {V D : Type} {S : V → Finset D} {v : V} {p q : Table D}

private lemma conjunction (h : Shared S) (e : both p q = mono (S v)) :
    Mark S v p ∨ Mark S v q := by
  have pair (b r) : p b r ∧ q b r ↔ S v ⊆ r := iff_of_eq (congrFun (congrFun e b) r)
  have a : forces S v p := fun b r t => ((pair b r).mpr t).1
  have b : forces S v q := fun b r t => ((pair b r).mpr t).2
  by_cases bad : ∃ u, forces S u p ∧ u ≠ v
  · obtain ⟨u,hu,ne⟩ := bad
    refine .inr (.inl ⟨b,fun w hw => ?_⟩)
    exact (h.separate v u w ((pair false _).mp ⟨hu _ _ subset_union_left,
      hw _ _ subset_union_right⟩)).resolve_left ne
  · exact .inl (.inl ⟨a,fun u hu => Classical.byContradiction fun n => bad ⟨u,hu,n⟩⟩)

private lemma disjunction (h : Shared S) (e : either p q = mono (S v)) :
    Mark S v p ∨ Mark S v q := by
  have pair (r) : p false r ∨ q false r ↔ S v ⊆ r := iff_of_eq (congrFun (congrFun e false) r)
  rcases (pair _).mpr Subset.rfl with hit|hit
  · exact .inl (.inr (.inl ⟨hit,fun u t => h.identify ((pair _).mp (.inl t)),
      fun t => h.empty v ((pair _).mp (.inl t))⟩))
  · exact .inr (.inr (.inl ⟨hit,fun u t => h.identify ((pair _).mp (.inr t)),
      fun t => h.empty v ((pair _).mp (.inr t))⟩))

private lemma parent (h : Shared S) {W : Finset (Table D)} {f : Table D}
    (step : Step W f) (e : f = mono (S v)) : ∃ q ∈ W, Mark S v q := by
  have take {a} (u : Has W a) (m : Mark S v a) : ∃ q ∈ W, Mark S v q :=
    ⟨a,u.resolve_left (Mark.paid h m),m⟩
  cases step with
  | conj u t => exact (conjunction h e).elim (take u) (take t)
  | disj u t => exact (disjunction h e).elim (take u) (take t)
  | @inv a u =>
    refine take u (.inr (.inr ?_))
    rw [← e]
    funext b r
    exact propext not_not.symm

/-- Arbitrary NOT gates and unrestricted sharing are allowed. The counted
    outputs are the labels only, not the auxiliary dictionary. -/
theorem labels_alone [Fintype V] (h : Shared S) {s : ℕ}
    (fit : Fits (univ.image fun v => mono (S v)) s) : 2 * Fintype.card V ≤ s := by
  obtain ⟨l,prog,size,out⟩ := fit
  have mem (v) : mono (S v) ∈ l.toFinset :=
    (out _ (mem_image_of_mem _ (mem_univ v))).resolve_left (Mark.paid h (h.label v))
  choose p hp mark using fun v => parent h (prog.parents _ (mem v)) rfl
  let A := univ.image fun v => mono (S v)
  let B := univ.image p
  have cycle : Disjoint A B := by
    apply disjoint_left.mpr
    intro q qa qb
    obtain ⟨v,_,rfl⟩ := mem_image.mp qa
    obtain ⟨w,_,e⟩ := mem_image.mp qb
    have eq := Mark.unique h (mark w) (e.symm ▸ h.label v : Mark S v (p w))
    exact (mem_erase.mp (hp w)).1 (by rw [eq] at e ⊢; exact e)
  have ai : Function.Injective (fun v => mono (S v)) := by
    intro v w e
    change mono (S v) = mono (S w) at e
    exact Mark.unique h (h.label v) (e.symm ▸ h.label w : Mark S w (mono (S v)))
  have bi : Function.Injective p := by
    intro v w e
    exact Mark.unique h (mark v) (e.symm ▸ mark w : Mark S w (p v))
  have sub : A ∪ B ⊆ l.toFinset := union_subset (image_subset_iff.mpr fun v _ => mem v)
    (image_subset_iff.mpr fun v _ => (mem_erase.mp (hp v)).2)
  have count := card_le_card sub
  rw [card_union_of_disjoint cycle,card_image_of_injective _ ai,card_image_of_injective _ bi,
    card_univ,← two_mul] at count
  exact count.trans (l.toFinset_card_le.trans size)

end Multi.LabelPrice
