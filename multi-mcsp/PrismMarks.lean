module

public import PrismConnect

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

/-- The three incident edges require three distinct vertices besides `v`. -/
private theorem four_le_card (simple : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3)
    (v : V) (s : Finset V) (hs : ∀ w, Reach E v w → w ∈ s) : 4 ≤ s.card := by
  have sub : E.filter (v ∈ ·) ⊆ (s.erase v).image (fun w => ({v,w} : Finset V)) := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (simple e he)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hs y (reach_of_eq_or_edge (.inr he))⟩, rfl⟩
    · rw [pair_comm] at he ⊢
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy, hs x (reach_of_eq_or_edge (.inr he))⟩, rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [cubic, card_erase_of_mem (hs v .refl)] at h
  omega

/-- Take one representative per component, then pad to exactly `⌈|V| / 4⌉` marks. -/
theorem exists_marks [Fintype V] (simple : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    ∃ mark : Fin ((Fintype.card V + 3) / 4) ↪ V, ∀ v, ∃ i, Reach E v (mark i) := by
  let r : Setoid V := ⟨Reach E, ⟨fun _ => .refl, fun h => reach_symm h, fun h k => h.trans k⟩⟩
  let f (v : V) := (Quotient.mk r v).out
  let reps := univ.image f
  have bound : reps.card * 4 ≤ Fintype.card V := by
    calc
      _ = ∑ _ ∈ reps, 4 := by simp
      _ ≤ ∑ b ∈ reps, #{w : V | f w = b} := by
        apply sum_le_sum
        intro b hb
        obtain ⟨v,_,rfl⟩ := mem_image.mp hb
        apply four_le_card simple cubic v
        intro w hw
        exact mem_filter.mpr ⟨mem_univ _, congrArg Quotient.out (Quotient.sound (s := r) (reach_symm hw))⟩
      _ = _ := (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := reps)
        (fun _ hv => mem_image_of_mem f hv)).symm
  obtain ⟨s,hsub,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ reps)
    (n := (Fintype.card V + 3) / 4) (by omega) (by rw [card_univ]; omega)
  let e := equivFinOfCardEq hcard
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _), fun v => ?_⟩
  let b : s := ⟨f v, hsub (mem_image_of_mem f (mem_univ v))⟩
  refine ⟨e b, ?_⟩
  change Reach E v (e.symm (e b)).val
  rw [e.symm_apply_apply]
  exact reach_symm (Quotient.mk_out (s := r) v)

#check exists_marks
#print axioms exists_marks
end Multi.Prism
