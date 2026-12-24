import Shatter

namespace DepthThree

open Finset

/-- Pin every coordinate outside `S` before shattering inside `S`. -/
theorem exists_shattered_pinned {K : ℕ} (Λ : Finset (Fin K → Bool)) (S : Finset (Fin K))
    (s : ℕ) (hΛ : 2 ^ (K - S.card) * smallSets S.card s < Λ.card) :
    ∃ J ⊆ S, J.card = s + 1 ∧ ∃ Γ ⊆ Λ, ShattersB Γ J ∧
      ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
  classical
  let out : (Fin K → Bool) → (↥(Sᶜ) → Bool) := fun v i => v i
  have hsize : (univ : Finset (↥(Sᶜ) → Bool)).card * smallSets S.card s < Λ.card := by
    simpa [Fintype.card_fun, card_compl] using hΛ
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := out) (fun _ _ => mem_univ _) hsize
  let Γ := Λ.filter (fun v => out v = b)
  have pinned : ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
    intro v hv w hw i hi
    have he : out v = out w := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    exact congrFun he ⟨i, mem_compl.mpr hi⟩
  let e := S.equivFin.symm
  let idx : Fin S.card → Fin K := fun j => e j
  let proj : (Fin K → Bool) → (Fin S.card → Bool) := fun v j => v (idx j)
  have hinj : Set.InjOn proj ↑Γ := by
    intro v hv w hw he
    funext i
    by_cases hi : i ∈ S
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      have hij : idx j = i := congrArg Subtype.val hj
      rw [← hij]
      exact congrFun he j
    · exact pinned v hv w hw i hi
  have hproj : smallSets S.card s < (Γ.image proj).card := by
    rw [card_image_iff.mpr hinj]
    exact hb
  obtain ⟨T, hT, hsh⟩ := exists_shattered _ s hproj
  refine ⟨T.image idx, ?_, ?_, Γ, filter_subset _ _, ?_, pinned⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact (e j).property
  · exact (card_image_of_injective T (fun _ _ h => e.injective (Subtype.ext h))).trans hT
  · intro pat
    obtain ⟨u, hu, huT⟩ := hsh (proj pat)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    refine ⟨v, hv, ?_⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact huT j hj

end DepthThree

#print axioms DepthThree.exists_shattered_pinned
