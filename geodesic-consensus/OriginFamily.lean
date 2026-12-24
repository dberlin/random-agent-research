module

public import OriginChart

@[expose] public section

namespace GeodesicConsensus.OriginBoard
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

/-- Use a separate four-coordinate numbering on each side of a centre. -/
private def encode (A : Finset I) (n : A.card = 4) (X : Finset I) : Finset (Fin 4) :=
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥A = 4 by simpa using n)
  univ.filter fun j => (e.symm j).val ∈ X

private lemma size {A X : Finset I} (n : A.card = 4) (sub : X ⊆ A) :
    (encode A n X).card = X.card := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥A = 4 by simpa using n)
  refine card_bij (fun j _ => (e.symm j).val) ?_ ?_ ?_
  · intro j hj; exact (mem_filter.mp hj).2
  · intro i _ j _ eq; exact e.symm.injective (Subtype.ext eq)
  · intro x hx
    refine ⟨e ⟨x,sub hx⟩,?_,?_⟩
    · change e ⟨x,sub hx⟩ ∈ univ.filter fun j => (e.symm j).val ∈ X
      simp [hx]
    · simp

private lemma diff (A X Y : Finset I) (n : A.card = 4) :
    encode A n X \ encode A n Y = encode A n (X \ Y) := by
  ext; simp [encode]

variable [Fintype I]

private def coords (A : Finset I) (n : A.card = 4) (m : Aᶜ.card = 4) (X : Finset I) : Point :=
  (encode A n (A \ X),encode Aᶜ m (X \ A))

private lemma outside (X A : Finset I) : X \ A ⊆ Aᶜ := by
  intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2

private lemma distance (X Y A : Finset I) (n : A.card = 4) (m : Aᶜ.card = 4) :
    ((coords A n m Y).1 \ (coords A n m X).1).card +
    ((coords A n m X).2 \ (coords A n m Y).2).card = (X \ Y).card := by
  change (encode A n (A \ Y) \ encode A n (A \ X)).card +
    (encode Aᶜ m (X \ A) \ encode Aᶜ m (Y \ A)).card = _
  rw [diff,diff,size n (sdiff_subset.trans sdiff_subset),size m (sdiff_subset.trans (outside X A))]
  have left : (A \ Y) \ (A \ X) = (X \ Y) ∩ A := by ext; simp; tauto
  have right : (X \ A) \ (Y \ A) = (X \ Y) \ A := by ext; simp; tauto
  rw [left,right,card_inter_add_card_sdiff]

/-- Elementary 2-intersection bound; the hypothesis uses the number of sites
in the first set and not the second, i.e. the Johnson distance. -/
theorem four_sets (eight : Fintype.card I = 8) (F : Finset (Finset I))
    (weight : ∀ X ∈ F, X.card = 4) (close : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ 2) :
    F.card ≤ 17 := by
  rcases F.eq_empty_or_nonempty with empty|⟨A,ha⟩
  · simp [empty]
  have n := weight A ha
  have m : Aᶜ.card = 4 := by rw [card_compl,eight,n]
  let c := coords A n m
  have inj : Function.Injective c := by
    intro X Y eq
    have f (U V) (e : c U = c V) : U ⊆ V := by
      have d := distance U V A n m
      change ((c V).1 \ (c U).1).card + ((c U).2 \ (c V).2).card = _ at d
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      simpa [e] using d.symm
    exact Subset.antisymm (f X Y eq) (f Y X eq.symm)
  have chart : Chart (F.image c) := by
    constructor
    · intro p hp
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hp
      change (encode A n (A \ X)).card = (encode Aᶜ m (X \ A)).card
      rw [size n sdiff_subset,size m (outside X A)]
      have x := card_inter_add_card_sdiff X A
      have a := card_inter_add_card_sdiff A X
      rw [inter_comm] at x
      have := weight X hx; omega
    · intro p hp
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hp
      change (encode A n (A \ X)).card ≤ 2
      rw [size n sdiff_subset]; exact close A ha X hx
    · intro p hp q hq
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hq
      exact (distance X Y A n m).le.trans (close X hx Y hy)
  rw [← card_image_of_injective F inj]
  exact chart.bound

end
end GeodesicConsensus.OriginBoard
