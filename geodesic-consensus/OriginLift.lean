module

public import OriginFamily

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

private def lift (f : Finset I → Bool) (X : Finset I) : Finset (Option I) :=
  if f X then insert none (X.image some) else Xᶜ.image some

private lemma mark (f : Finset I → Bool) (X : Finset I) : none ∈ lift f X ↔ f X = true := by
  unfold lift; split <;> simp_all

private lemma lift_inj (f : Finset I → Bool) : Function.Injective (lift f) := by
  intro X Y eq
  have e : f X = f Y := by
    have bit : f X = true ↔ f Y = true := by rw [← mark,← mark,eq]
    exact Bool.eq_iff_iff.mpr bit
  ext i
  have same : some i ∈ lift f X ↔ some i ∈ lift f Y := by rw [eq]
  cases a : f Y
  · apply not_iff_not.mp; simpa [lift,e,a] using same
  · simpa [lift,e,a] using same

private lemma four (seven : Fintype.card I = 7) (f : Finset I → Bool) {X : Finset I}
    (hx : X.card = 3) : (lift f X).card = 4 := by
  have inj : Function.Injective (@some I) := fun _ _ e => Option.some.inj e
  unfold lift
  split
  · rw [card_insert_of_notMem (by simp),card_image_of_injective _ inj,hx]
  · rw [card_image_of_injective _ inj,card_compl,seven,hx]

private lemma common (seven : Fintype.card I = 7) {X Y : Finset I} (x : X.card = 3) (y : Y.card = 3)
    (same : (X ∩ Y).Nonempty) : (Xᶜ ∩ Yᶜ).card ≥ 2 := by
  have u := card_union_add_card_inter X Y
  have t := card_pos.mpr same
  rw [← compl_union,card_compl,seven]; omega

private lemma clean (f : Finset I → Bool) {X Y : Finset I}
    (hx : ∀ Z : Finset I, Z.card = 3 → Disjoint X Z → f X ≠ f Z)
    (hy : ∀ Z : Finset I, Z.card = 3 → Disjoint Y Z → f Y ≠ f Z)
    (seven : Fintype.card I = 7) (x : X.card = 3) (y : Y.card = 3) (d : f X ≠ f Y) :
    (X ∩ Y).card ≤ 1 := by
  by_contra! many
  have u := card_union_add_card_inter X Y
  have a : 3 ≤ (X ∪ Y)ᶜ.card := by rw [card_compl,seven]; omega
  have witness : ∃ Z ⊆ (X ∪ Y)ᶜ, Z.card = 3 := by
    have le : (X ∪ Y)ᶜ.card ≤ 4 := by
      have e := card_le_card (show X ⊆ X ∪ Y from subset_union_left)
      rw [card_compl,seven]; omega
    by_cases eq : (X ∪ Y)ᶜ.card = 3
    · exact ⟨_,Subset.refl _,eq⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (X ∪ Y)ᶜ.card by omega)
    exact ⟨_,erase_subset i _,by rw [card_erase_of_mem hi]; omega⟩
  obtain ⟨Z,sub,sz⟩ := witness
  have h (W : Finset I) (hw : W ⊆ X ∪ Y) : Disjoint W Z := by
    apply disjoint_left.mpr; intro i hi hz; exact (mem_compl.mp (sub hz)) (hw hi)
  have dx := hx Z sz (h X subset_union_left)
  have dy := hy Z sz (h Y subset_union_right)
  cases a : f X <;> cases b : f Y <;> cases c : f Z <;> simp_all

private lemma overlap {X Y : Finset I} (x : X.card = 3) (y : Y.card = 3)
    (n : (X ∩ Y).card ≤ 1) : 2 ≤ (X ∩ Yᶜ).card ∧ 2 ≤ (Xᶜ ∩ Y).card := by
  have a := card_inter_add_card_sdiff X Y
  have b := card_inter_add_card_sdiff Y X
  rw [inter_comm] at b
  rw [inter_comm Xᶜ,← sdiff_eq_inter_compl,← sdiff_eq_inter_compl]; omega

private lemma separation (seven : Fintype.card I = 7) (f : Finset I → Bool) {X Y : Finset I}
    (x : X.card = 3) (y : Y.card = 3)
    (hx : ∀ Z : Finset I, Z.card = 3 → Disjoint X Z → f X ≠ f Z)
    (hy : ∀ Z : Finset I, Z.card = 3 → Disjoint Y Z → f Y ≠ f Z) :
    (lift f X \ lift f Y).card ≤ 2 := by
  have inc (U V : Finset I) : (U ∩ V).card = ((U.image some) ∩ (V.image some)).card := by
    have e : (U.image some) ∩ (V.image some) = (U ∩ V).image some := by
      ext z; cases z <;> simp
    rw [e,card_image_of_injective _ (show Function.Injective (@some I) from fun _ _ h => Option.some.inj h)]
  have inter : 2 ≤ (lift f X ∩ lift f Y).card := by
    by_cases eq : f X = f Y
    · have meet : (X ∩ Y).Nonempty := by
        by_contra e
        exact hx Y y (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp e)) eq
      cases c : f Y
      · simpa [lift,eq,c] using (common seven x y meet).trans_eq (inc Xᶜ Yᶜ)
      · have e : lift f X ∩ lift f Y = insert none ((X.image some) ∩ (Y.image some)) := by
          ext t; cases t <;> simp [lift,eq,c]
        rw [e,card_insert_of_notMem (by simp),← inc]
        have := card_pos.mpr meet; omega
    · obtain ⟨a,b⟩ := overlap x y (clean f hx hy seven x y eq)
      cases cx : f X <;> cases cy : f Y
      · exact (eq (cx.trans cy.symm)).elim
      · exact (b.trans_eq (inc Xᶜ Y)).trans (card_le_card (by simp [lift,cx,cy]))
      · exact (a.trans_eq (inc X Yᶜ)).trans (card_le_card (by simp [lift,cx,cy]))
      · exact (eq (cx.trans cy.symm)).elim
  have d := card_inter_add_card_sdiff (lift f X) (lift f Y)
  rw [four seven f x] at d; omega

/-- For an isolated failed start, every disjoint endpoint has the other colour.
Count all such starts, not just a prescribed colour class. -/
theorem isolated_triples (seven : Fintype.card I = 7) (f : Finset I → Bool) (F : Finset (Finset I))
    (triples : ∀ X ∈ F, X.card = 3)
    (isolated : ∀ X ∈ F, ∀ Y : Finset I, Y.card = 3 → Disjoint X Y → f X ≠ f Y) : F.card ≤ 17 := by
  rw [← card_image_of_injective F (lift_inj f)]
  apply OriginBoard.four_sets (by simp [seven])
  · intro U hu; obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    exact four seven f (triples X hx)
  · intro U hu V hv; obtain ⟨X,hx,rfl⟩ := mem_image.mp hu; obtain ⟨Y,hy,rfl⟩ := mem_image.mp hv
    exact separation seven f (triples X hx) (triples Y hy) (isolated X hx) (isolated Y hy)

end
end GeodesicConsensus.Origins
