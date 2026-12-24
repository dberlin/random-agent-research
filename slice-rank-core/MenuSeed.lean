module

public import Menu

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Finset Classical

lemma w_injective {r : ℕ} {J V : Type} :
    Function.Injective (w (r := r) (J := J) (V := V)) := by
  intro e f h
  have hrow : row (V := V) e = row f := (Prod.mk.inj (Sum.inr.inj h)).1
  funext i
  simpa [row, i.isLt] using congrFun hrow i.castSucc

open Guard in
/-- The unpadded guarded family, with the primary last vertices marked. -/
def seed (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    Menu s (s * (2*t-1)) (Guard.Tuple s t) (Guard.V s t 0) where
  graph := Guard.graph hs
  ord := ordered_frame _ _ _
  mark := Guard.W
  last := fun _ => rfl
  inj := W_injective
  base := by
    intro C hc
    let B := block (C.image (charge eligible))
    -- Count the original vertices charged to blocks, not their possibly merged images.
    let D := C.filter (fun v => owner (charge eligible v) ≠ none)
    refine ⟨D, filter_subset _ _, ?_, ?_⟩
    · have hsub : univ.biUnion B ⊆ D.image (charge eligible) := by
        intro v hv
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
        obtain ⟨hm, ho⟩ := mem_block.mp hi
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, by simp [ho]⟩)
      refine le_trans ?_ ((card_le_card hsub).trans card_image_le)
      rw [card_biUnion]
      · simpa [B] using sum_le_sum (s := univ) (fun i _ => (costs_of_cover hc).baseline i)
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro v hi hj
        exact hij (Option.some.inj ((mem_block.mp hi).2.symm.trans (mem_block.mp hj).2))
    · intro e he
      have h := (mem_filter.mp he).2
      rw [charge_W] at h
      exact h rfl
  lower := fun _ hc => Guard.lower ht hc
  pick := fun e => ⟨plan e, (plan_costs e).covers hs, plan_w e, plan_bound e ht⟩

#print axioms w_injective
#print axioms seed
end SliceCore.Menu
