module

public import SeedLift
public import IteratedTerms

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J : Type} {w : ℕ}

/-- An empty selected conjunction would give the same color on every
    legal input. This excludes it before adding any padding occurrences. -/
lemma kept_nonempty [Fintype I] [Fintype J] {F : J → Finset (I × Bool)} {s σ : Cube J}
    (hard : 0 < bdeg (colored (live F) s σ)) (i : Kept s) : (F i.val).Nonempty := by
  by_contra h
  have empty := not_nonempty_iff_eq_empty.mp h
  apply hard.not_ge
  refine minimum (p:=fun _ => sgn (σ i.val)) ⟨Deg.const _,fun _ => (abs_sgn _).le,?_⟩
  intro x b hx
  obtain ⟨j,_,c,only⟩ := unique F s σ x b hx
  have eq : i = j := only i (by simp [empty])
  rw [eq,c,← pow_two,sgn_sq]
  norm_num

private lemma pad {T : Finset (I × Bool)} (small : T.card ≤ w) (ne : T.Nonempty) :
    ∃ a : Fin w → I × Bool, ∀ x : Cube I,
      (∀ j, x (a j).1 = (a j).2) ↔ ∀ t ∈ T, x t.1 = t.2 := by
  obtain ⟨t,ht⟩ := ne
  let _ : Nonempty T := ⟨⟨t,ht⟩⟩
  obtain ⟨e⟩ : Nonempty (↥T ↪ Fin w) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact small)
  refine ⟨fun j => (Function.invFun e j).val,fun x => ⟨?_,?_⟩⟩
  · intro h u hu
    have g := h (e ⟨u,hu⟩)
    dsimp only at g
    rw [Function.leftInverse_invFun e.injective ⟨u,hu⟩] at g
    exact g
  exact fun h j => h _ (Function.invFun e j).property

/-- This is the original sublist on its original promise. Equal terms
    at different indices remain distinct and no coordinate is added. -/
theorem listed [Fintype I] [Fintype J] {F : J → Finset (I × Bool)} {s σ : Cube J}
    (hard : 0 < bdeg (colored (live F) s σ)) (width : ∀ j, (F j).card ≤ w) :
    Iterated.Listed (colored (live F) s σ) (Fintype.card J) w := by
  choose a hit using fun i : Kept s => pad (width i.val) (kept_nonempty hard i)
  refine ⟨Kept s,Fin w,inferInstance,inferInstance,fun i j => (a i j).1,
    fun i j => (a i j).2,fun i => σ i.val,Fintype.card_subtype_le _,Fintype.card_fin _,?_⟩
  intro x b h
  obtain ⟨i,fires,c,only⟩ := unique F s σ x b h
  exact ⟨i,(hit i x).mpr fires,c,fun j g => only j ((hit j x).mp g)⟩

end PartialComposition.Isolation.Seed
