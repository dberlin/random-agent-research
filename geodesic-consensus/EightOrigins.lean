module

public import Junctions
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace GeodesicConsensus.Origins.Eight
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The four unit exchanges end at the complement. This forces their
supports to be disjoint, including the last exchange. -/
def Arm (X Y Z W : Finset I) : Prop :=
  Y.card = 4 ∧ Z.card = 4 ∧ W.card = 4 ∧ (X \ Y).card = 1 ∧
  (Y \ Z).card = 1 ∧ (Z \ W).card = 1 ∧ (W \ Xᶜ).card = 1

def mono (f : Finset I → Bool) := (slice I 4).filter fun X =>
  ∃ Y Z W, Arm X Y Z W ∧ f X = f Y ∧ f X = f Z ∧ f X = f W

def cost (a b : Bool) : ℕ := if a = b then 0 else 1

def good (f : Finset I → Bool) := (slice I 4).filter fun X =>
  ∃ Y Z W, Arm X Y Z W ∧
    cost (f X) (f Y) + cost (f Y) (f Z) + cost (f Z) (f W) + cost (f W) (f Xᶜ) ≤ 1

lemma extends_mono (f : Finset I → Bool) : mono f ⊆ good f := by
  intro X h
  obtain ⟨mem,Y,Z,W,arm,a,b,c⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem,Y,Z,W,arm,?_⟩
  simp only [← a,← b,← c,cost,↓reduceIte,zero_add]
  split <;> decide

private def face (e : Fin 7 ⊕ Fin 1 ≃ I) (S : Finset (Fin 1)) (X : Finset (Fin 7)) :=
  (X.disjSum S).image e

omit [Fintype I] in
private lemma weight (e : Fin 7 ⊕ Fin 1 ≃ I) (S : Finset (Fin 1)) (X : Finset (Fin 7)) :
    (face e S X).card = X.card + S.card := by
  rw [face,card_image_of_injective _ e.injective,card_disjSum]

omit [Fintype I] in
private lemma dist (e : Fin 7 ⊕ Fin 1 ≃ I) (S : Finset (Fin 1)) (X Y : Finset (Fin 7)) :
    (face e S X \ face e S Y).card = (X \ Y).card := by
  have diff : X.disjSum S \ Y.disjSum S = (X \ Y).disjSum (∅ : Finset (Fin 1)) := by
    ext i; cases i <;> simp
  unfold face
  rw [← image_sdiff _ _ e.injective,card_image_of_injective _ e.injective,diff,card_disjSum]
  simp

omit [Fintype I] in
private lemma inj (e : Fin 7 ⊕ Fin 1 ≃ I) (S : Finset (Fin 1)) : Function.Injective (face e S) := by
  intro X Y eq
  exact (disjSum_inj.mp (image_injective e.injective eq)).1

private lemma finish {X W : Finset I} (hw : W.card = 4) (far : (W \ X).card = 3) :
    (W \ Xᶜ).card = 1 := by
  have eq : W \ Xᶜ = W ∩ X := by ext; simp
  rw [eq]; have := card_inter_add_card_sdiff W X; omega

/-- Pin one site first present and then absent. Each of the two disjoint
faces gives at least eighteen distinct starts, counted before extension. -/
theorem lower (eight : Fintype.card I = 8) (f : Finset I → Bool) : 36 ≤ (mono f).card := by
  let e : Fin 7 ⊕ Fin 1 ≃ I := Fintype.equivOfCardEq (by simp [eight])
  let L := starts (fun X => f (face e univ X))
  let R := fourStarts (fun X => f (face e ∅ X))
  have left : L.image (face e univ) ⊆ mono f := by
    intro T ht
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
    obtain ⟨mem,Y,Z,W,hy,hz,hw,xy,yz,zw,d,a,b,c⟩ := mem_filter.mp hX
    have hx := (mem_powersetCard.mp mem).2
    have far : (face e univ W \ face e univ X).card = 3 := by
      rw [dist,sdiff_eq_self_of_disjoint d.symm,hw]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [weight,hx]⟩,
      face e univ Y,face e univ Z,face e univ W,?_,a,b,c⟩
    exact ⟨by simp [weight,hy],by simp [weight,hz],by simp [weight,hw],by rw [dist,xy],
      by rw [dist,yz],by rw [dist,zw],finish (by simp [weight,hw]) far⟩
  have right : R.image (face e ∅) ⊆ mono f := by
    intro T ht
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
    obtain ⟨mem,Y,Z,W,hy,hz,hw,xy,yz,zw,cov,a,b,c⟩ := mem_filter.mp hX
    have hx := (mem_powersetCard.mp mem).2
    have far : (face e ∅ W \ face e ∅ X).card = 3 := by
      rw [dist]; have u := card_sdiff_add_card W X
      rw [union_comm,cov,card_univ,Fintype.card_fin,hx] at u
      omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [weight,hx]⟩,
      face e ∅ Y,face e ∅ Z,face e ∅ W,?_,a,b,c⟩
    exact ⟨by simp [weight,hy],by simp [weight,hz],by simp [weight,hw],by rw [dist,xy],
      by rw [dist,yz],by rw [dist,zw],finish (by simp [weight,hw]) far⟩
  have sep : Disjoint (L.image (face e univ)) (R.image (face e ∅)) := by
    apply disjoint_left.mpr; intro T hl hr
    obtain ⟨X,_,rfl⟩ := mem_image.mp hl
    obtain ⟨Y,_,eq⟩ := mem_image.mp hr
    have h : (∅ : Finset (Fin 1)) = univ := (disjSum_inj.mp (image_injective e.injective eq)).2
    simpa using congrArg card h
  have both := card_le_card (union_subset left right)
  rw [card_union_of_disjoint sep,card_image_of_injective _ (inj _ _),
    card_image_of_injective _ (inj _ _)] at both
  have l : 18 ≤ L.card := seven_origins (by simp) _
  have r : 18 ≤ R.card := four_origins (by simp) _
  omega

omit [Fintype I] in
private lemma charge (A : Finset I) {X Y : Finset I} (s : X.card = Y.card)
    (step : (X \ Y).card = 1) :
    (X ∩ A).card ≤ (Y ∩ A).card + cost (parity A X) (parity A Y) ∧
    (Y ∩ A).card ≤ (X ∩ A).card + cost (parity A X) (parity A Y) := by
  have a := count_change X Y A
  have b := count_change Y X A
  have t := reverse_step s step
  unfold cost; split
  next eq =>
      have iff : (X ∩ A).card % 2 = 1 ↔ (Y ∩ A).card % 2 = 1 := by simpa [parity] using eq
      omega
  next => omega

theorem counts (eight : Fintype.card I = 8) (f : Finset I → Bool) :
    36 ≤ (mono f).card ∧ (mono f).card ≤ (good f).card ∧ 72 ≤ (mono f).card + (good f).card := by
  have h := lower eight f
  have s := card_le_card (extends_mono f)
  exact ⟨h,s,by omega⟩

/-- Equality in the two counts for the same colouring. A four-swap
history with at most one switch must start with exactly two marked sites. -/
theorem sharp (eight : Fintype.card I = 8) {A : Finset I} (four : A.card = 4) :
    (mono (parity A)).card = 36 ∧ (good (parity A)).card = 36 := by
  let P := powersetCard 2 A ×ˢ powersetCard 2 Aᶜ
  have sub : good (parity A) ⊆ P.image (fun p => p.1 ∪ p.2) := by
    intro X h
    obtain ⟨mem,Y,Z,W,⟨hy,hz,hw,a,b,c,d⟩,bill⟩ := mem_filter.mp h
    have hx := (mem_powersetCard.mp mem).2
    have hc : Xᶜ.card = 4 := by rw [card_compl,eight,hx]
    have ab := charge A (hx.trans hy.symm) a
    have bc := charge A (hy.trans hz.symm) b
    have cd := charge A (hz.trans hw.symm) c
    have de := charge A (hw.trans hc.symm) d
    have m : (X ∩ A).card + (Xᶜ ∩ A).card = A.card := by
      rw [inter_comm X,inter_comm Xᶜ,show A ∩ Xᶜ = A \ X by ext; simp,card_inter_add_card_sdiff]
    have t : (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
      rw [show X ∩ Aᶜ = X \ A by ext; simp,card_inter_add_card_sdiff]
    refine mem_image.mpr ⟨(X ∩ A,X ∩ Aᶜ),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,by change (X ∩ A).card = 2; omega⟩,
       mem_powersetCard.mpr ⟨inter_subset_right,by change (X ∩ Aᶜ).card = 2; omega⟩⟩,?_⟩
    change X ∩ A ∪ X ∩ Aᶜ = X
    ext; simp
  have u : (good (parity A)).card ≤ 36 := by
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    unfold P
    rw [card_product,card_powersetCard,card_powersetCard,card_compl,eight,four]; decide
  obtain ⟨l,r,_⟩ := counts eight (parity A)
  omega

variable {J : Type} [Fintype J] [DecidableEq J]

def joins (f : Finset I → Finset J → Bool) :=
  junctions (slice I 4) (slice J 4) (fun y => mono (fun x => f x y)) (fun x => mono (f x))

theorem both (hi : Fintype.card I = 8) (hj : Fintype.card J = 8)
    (f : Finset I → Finset J → Bool) : 140 ≤ (joins f).card := by
  have h := simultaneous (slice I 4) (slice J 4) (fun y => mono (fun x => f x y))
    (fun x => mono (f x)) (fun y _ => ⟨filter_subset ..,lower hi _⟩)
    (fun x _ => ⟨filter_subset ..,lower hj _⟩)
  have a : (slice I 4).card = 70 := by unfold slice; rw [card_powersetCard,card_univ,hi]; decide
  have b : (slice J 4).card = 70 := by unfold slice; rw [card_powersetCard,card_univ,hj]; decide
  rw [a,b] at h
  unfold joins; omega

end
end GeodesicConsensus.Origins.Eight
