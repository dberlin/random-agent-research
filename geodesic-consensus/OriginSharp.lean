module

public import SevenOrigins

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

/-- A change in intersection size is at most the number of departing sites. -/
lemma count_change (X Y A : Finset I) : (X ∩ A).card ≤ (Y ∩ A).card + (X \ Y).card := by
  have sub : X ∩ A ⊆ (Y ∩ A) ∪ (X \ Y) := by intro i; simp; tauto
  exact (card_le_card sub).trans (card_union_le ..)

lemma reverse_step {X Y : Finset I} (size : X.card = Y.card) (step : (X \ Y).card = 1) :
    (Y \ X).card = 1 := by
  rw [card_sdiff,size,inter_comm] at step
  rwa [card_sdiff]

def parity (A X : Finset I) := decide ((X ∩ A).card % 2 = 1)

private lemma same_count {X Y A : Finset I} (size : X.card = Y.card) (step : (X \ Y).card = 1)
    (same : parity A X = parity A Y) : (X ∩ A).card = (Y ∩ A).card := by
  have lo := count_change X Y A
  have hi := count_change Y X A
  have back := reverse_step size step
  have iff : (X ∩ A).card % 2 = 1 ↔ (Y ∩ A).card % 2 = 1 := by simpa [parity] using same
  omega

private lemma load {X W A : Finset I} (d : Disjoint X W) :
    (X ∩ A).card + (W ∩ A).card ≤ A.card := by
  have dis : Disjoint (X ∩ A) (W ∩ A) := d.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

variable [Fintype I]

private lemma split_count (X A : Finset I) : (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
  have e : X ∩ Aᶜ = X \ A := by ext; simp
  rw [e,card_inter_add_card_sdiff]

private lemma forced (seven : Fintype.card I = 7) {A X : Finset I} (three : A.card = 3)
    (start : X ∈ starts (parity A)) : (X ∩ A).card = 1 ∧ (X ∩ Aᶜ).card = 2 := by
  obtain ⟨mem,Y,Z,W,hy,hz,hw,xy,yz,zw,d,a,b,c⟩ := mem_filter.mp start
  have hx := (mem_powersetCard.mp mem).2
  have s := same_count (hx.trans hy.symm) xy a
  have t := same_count (hy.trans hz.symm) yz (a.symm.trans b)
  have u := same_count (hz.trans hw.symm) zw (b.symm.trans c)
  have l := load (A := A) d
  have r := load (A := Aᶜ) d
  rw [card_compl,seven,three] at r
  have := split_count X A
  have other := split_count W A
  omega

/-- Equality for every choice of three marked sites, with no labelling fixed. -/
theorem parity_exact (seven : Fintype.card I = 7) {A : Finset I} (three : A.card = 3) :
    (starts (parity A)).card = 18 := by
  refine le_antisymm ?_ (seven_origins seven _)
  let P := (powersetCard 1 A) ×ˢ (powersetCard 2 Aᶜ)
  have sub : starts (parity A) ⊆ P.image (fun p => p.1 ∪ p.2) := by
    intro X h
    obtain ⟨l,r⟩ := forced seven three h
    refine mem_image.mpr ⟨(X ∩ A,X ∩ Aᶜ),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,l⟩,mem_powersetCard.mpr ⟨inter_subset_right,r⟩⟩,?_⟩
    change X ∩ A ∪ X ∩ Aᶜ = X
    ext; simp
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold P
  rw [card_product,card_powersetCard,card_powersetCard,card_compl,seven,three]
  decide

/-- A four-set and the last four-set cover all seven sites, so their distance
is three. The three unit exchanges have pairwise disjoint supports. -/
def GoodFour (f : Finset I → Bool) (X : Finset I) : Prop :=
  ∃ Y Z W : Finset I, Y.card = 4 ∧ Z.card = 4 ∧ W.card = 4 ∧
    (X \ Y).card = 1 ∧ (Y \ Z).card = 1 ∧ (Z \ W).card = 1 ∧ X ∪ W = univ ∧
    f X = f Y ∧ f X = f Z ∧ f X = f W

def fourStarts (f : Finset I → Bool) := (powersetCard 4 univ).filter (GoodFour f)

private lemma dual_step {X Y : Finset I} (size : X.card = Y.card) (s : (X \ Y).card = 1) :
    (Xᶜ \ Yᶜ).card = 1 := by
  have e : Xᶜ \ Yᶜ = Y \ X := by ext; simp [and_comm]
  rw [e]; exact reverse_step size s

/-- Complementation preserves the exact count, not just a lower bound. -/
theorem four_count (seven : Fintype.card I = 7) (f : Finset I → Bool) :
    (fourStarts f).card = (starts (fun X => f Xᶜ)).card := by
  apply card_bij (fun X _ => Xᶜ)
  · intro X h
    obtain ⟨mem,Y,Z,W,hy,hz,hw,xy,yz,zw,cover,a,b,c⟩ := mem_filter.mp h
    have hx := (mem_powersetCard.mp mem).2
    have weight {T : Finset I} (e : T.card = 4) : Tᶜ.card = 3 := by rw [card_compl,seven,e]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,weight hx⟩,
      Yᶜ,Zᶜ,Wᶜ,weight hy,weight hz,weight hw,dual_step (hx.trans hy.symm) xy,
      dual_step (hy.trans hz.symm) yz,dual_step (hz.trans hw.symm) zw,?_,
      by simpa using a,by simpa using b,by simpa using c⟩
    apply disjoint_left.mpr
    intro i hi hj
    have u : i ∈ X ∪ W := cover.symm ▸ mem_univ i
    exact (mem_union.mp u).elim (mem_compl.mp hi) (mem_compl.mp hj)
  · intro X _ Y _ e
    simpa using congrArg (fun T : Finset I => Tᶜ) e
  · intro X h
    obtain ⟨mem,Y,Z,W,hy,hz,hw,xy,yz,zw,d,a,b,c⟩ := mem_filter.mp h
    have hx := (mem_powersetCard.mp mem).2
    have weight {T : Finset I} (e : T.card = 3) : Tᶜ.card = 4 := by rw [card_compl,seven,e]
    refine ⟨Xᶜ,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,weight hx⟩,
      Yᶜ,Zᶜ,Wᶜ,weight hy,weight hz,weight hw,dual_step (hx.trans hy.symm) xy,
      dual_step (hy.trans hz.symm) yz,dual_step (hz.trans hw.symm) zw,?_,a,b,c⟩,compl_compl _⟩
    ext i
    have bad : i ∈ X → i ∉ W := fun hi => disjoint_left.mp d hi
    simp; tauto

theorem four_origins (seven : Fintype.card I = 7) (f : Finset I → Bool) :
    18 ≤ (fourStarts f).card := by rw [four_count seven]; exact seven_origins seven _

theorem four_exact (seven : Fintype.card I = 7) {A : Finset I} (three : A.card = 3) :
    (fourStarts (fun X => parity A Xᶜ)).card = 18 := by
  rw [four_count seven]; simp only [compl_compl]; exact parity_exact seven three

end
end GeodesicConsensus.Origins
