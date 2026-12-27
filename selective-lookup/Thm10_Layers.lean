module

public import Thm10_Greedy

/-! Each patch consists of a fixed set together with all `k`-subsets of a
disjoint `d`-set. Permutations move this patch transitively over a layer. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem move {x y : Finset ι} (h : x.card = y.card) :
    ∃ e : Equiv.Perm ι, x.map e.toEmbedding = y := by
  let e : ↥x ≃ ↥y := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  change e.extendSubtype j ∈ y
  rw [Equiv.extendSubtype_apply_of_mem e j hj]
  exact (e ⟨j,hj⟩).property

private def orbit (P : Finset (Finset ι)) (σ : Equiv.Perm ι) :=
  P.image fun t => t.map σ.toEmbedding

private theorem move_orbit (P : Finset (Finset ι)) (x y : Finset ι) (h : x.card = y.card) :
    ∃ e : Equiv.Perm (Equiv.Perm ι), ∀ σ, x ∈ orbit P σ ↔ y ∈ orbit P (e σ) := by
  obtain ⟨τ,rfl⟩ := move h
  refine ⟨Equiv.mulLeft τ, fun σ => ?_⟩
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨t,ht,(map_map σ.toEmbedding τ.toEmbedding t).symm⟩
  · intro hy
    obtain ⟨t,ht,he⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨t, ht, map_injective τ.toEmbedding
      ((map_map σ.toEmbedding τ.toEmbedding t).trans he)⟩

def patchSize (d j : ℕ) := d.choose (min j (d / 2))

def layerBudget (m d j : ℕ) := budget (m.choose j) (patchSize d j)

/-- A layer is covered by patterns outside `d` free coordinates. -/
theorem cover_layer (ι : Type) [Fintype ι] [DecidableEq ι] {j d : ℕ}
    (hd : d ≤ Fintype.card ι) (hj : 2 * j ≤ Fintype.card ι) :
    ∃ F : Fin (layerBudget (Fintype.card ι) d j) → Finset ι × Finset ι,
      (∀ i, (F i).1.card = d) ∧ ∀ x : Finset ι, x.card = j →
        ∃ i, ∀ a ∉ (F i).1, a ∈ x ↔ a ∈ (F i).2 := by
  let k := min j (d / 2)
  have hkd : k ≤ d := by unfold k; omega
  have hkj : k ≤ j := min_le_left _ _
  obtain ⟨D,_,hD⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := d) (by simpa using hd)
  obtain ⟨H,hH,hc⟩ := exists_subset_card_eq (s := Dᶜ) (n := j - k)
    (by rw [card_compl, hD]; unfold k; omega)
  let P := (powersetCard k D).image fun a => H ∪ a
  have disj (a) (ha : a ∈ powersetCard k D) : Disjoint H a := by
    exact disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hH hx)) ((mem_powersetCard.mp ha).1 hy)
  have hP : P.card = patchSize d j := by
    unfold P
    rw [card_image_of_injOn, card_powersetCard, hD]
    · rfl
    intro a ha b hb he
    have he' : H ∪ a = H ∪ b := he
    ext i
    by_cases hi : i ∈ H
    · simp [disjoint_left.mp (disj a ha) hi, disjoint_left.mp (disj b hb) hi]
    · simpa [hi] using (show i ∈ H ∪ a ↔ i ∈ H ∪ b by rw [he'])
  let S := powersetCard j (univ : Finset ι)
  have hsub (σ : Equiv.Perm ι) : orbit P σ ⊆ S := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_map, card_union_of_disjoint (disj a ha), hc, (mem_powersetCard.mp ha).2]
    omega
  have hk (σ : Equiv.Perm ι) : (orbit P σ).card = patchSize d j := by
    rw [orbit, card_image_of_injective _ (map_injective _), hP]
  have he : budget S.card (patchSize d j) = layerBudget (Fintype.card ι) d j := by
    rw [layerBudget, show S.card = _ from card_powersetCard j _, card_univ]
  obtain ⟨g,hg⟩ := greedy_cover S (orbit P) (Nat.choose_pos hkd) hsub hk
    (fun x hx y hy => move_orbit P x y ((mem_powersetCard.mp hx).2.trans (mem_powersetCard.mp hy).2.symm))
  rw [← he]
  refine ⟨fun i => (D.map (g i).toEmbedding, H.map (g i).toEmbedding),
    fun i => (card_map _).trans hD, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hg x (mem_powersetCard.mpr ⟨subset_univ _,hx⟩)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  refine ⟨i, fun b hb => ?_⟩
  simp only [mem_map_equiv, mem_union] at hb ⊢
  exact or_iff_left (fun h => hb ((mem_powersetCard.mp ha).1 h))

end
end SelectiveLookup.Feedback
