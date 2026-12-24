module

public import OriginHistory

@[expose] public section

namespace GeodesicConsensus.Origins.Erasure
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K] {H : Finset (Finset K)}

private lemma member {I : Type} [Fintype I] {k : ℕ} {X : Finset I} (h : X.card = k) :
    X ∈ slice I k := mem_powersetCard.mpr ⟨subset_univ _,h⟩

private lemma volume_slice {I : Type} [Fintype I] (k : ℕ) :
    (slice I k).card = (Fintype.card I).choose k := by rw [slice,card_powersetCard,card_univ]

private lemma locate {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D]
    (H : Finset (Finset K)) (S : Finset (Finset D)) (k r b : ℕ)
    (dim : Fintype.card ((I ⊕ J) ⊕ D) = Fintype.card K)
    (wt : ∀ s ∈ S, k + 4 + s.card = r)
    (cost : S.card * ((slice I k).card * (slice J 4).card) * H.card < (slice K r).card * b) :
    ∃ e : ((I ⊕ J) ⊕ D) ≃ K,
      ((S ×ˢ (slice I k ×ˢ slice J 4)).filter fun p => cell e p.1 p.2.1 p.2.2 ∈ H).card < b := by
  let e := Fintype.equivOfCardEq dim
  let T := S ×ˢ (slice I k ×ˢ slice J 4)
  let v := fun p : Finset D × Finset I × Finset J => cell e p.1 p.2.1 p.2.2
  have weight : ∀ p ∈ T, (v p).card = r := by
    rintro ⟨s,X,Y⟩ h
    obtain ⟨hs,hxy⟩ := mem_product.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change (cell e s X Y).card = r
    rw [size_cell,(mem_powersetCard.mp hx).2,(mem_powersetCard.mp hy).2,wt s hs]
  obtain ⟨σ,ok⟩ := place H T v (b := b) weight (by simpa only [T,card_product] using cost)
  refine ⟨e.trans σ,?_⟩
  simp only [v,cell,image_image] at ok
  exact ok

private lemma pinpoint {α : Type} {A : Finset α} {p : α → Prop} [DecidablePred p]
    (nonempty : A.Nonempty) (small : (A.filter p).card < 2) :
    ∃ x ∈ A, ∀ y ∈ A, p y → y = x := by
  rcases (A.filter p).eq_empty_or_nonempty with empty|⟨x,hx⟩
  · obtain ⟨x,hx⟩ := nonempty
    refine ⟨x,hx,fun y hy hp => ?_⟩
    have h : y ∈ A.filter p := mem_filter.mpr ⟨hy,hp⟩
    simp [empty] at h
  · exact ⟨x,(mem_filter.mp hx).1,fun y hy hp =>
      card_le_one_iff.mp (by omega : (A.filter p).card ≤ 1) (mem_filter.mpr ⟨hy,hp⟩) hx⟩

private lemma trimmed {α : Type} [DecidableEq α] {A B : Finset α} (x : α) {k : ℕ}
    (sub : A ⊆ B) (many : k+1 ≤ A.card) : A.erase x ⊆ B.erase x ∧ k ≤ (A.erase x).card := by
  refine ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,sub (mem_erase.mp hy).2⟩,?_⟩
  rw [card_erase_eq_ite]; split <;> omega

/-- Remove a row and a column from the search for a junction, not from
its arms. The chosen arms can use their entire intact lines. -/
theorem twelve (size : Fintype.card K = 12) (holes : H.card ≤ 5) (f : Finset K → Bool) :
    Strip H f 6 5 := by
  let A := slice (Fin 5) 2
  let B := slice (Fin 7) 4
  have na : A.card = 10 := by unfold A; rw [volume_slice,Fintype.card_fin]; decide
  have nb : B.card = 35 := by unfold B; rw [volume_slice,Fintype.card_fin]; decide
  have cap : (slice K 6).card = 924 := by rw [volume_slice,size]; decide
  obtain ⟨e,ok⟩ := locate (I := Fin 5) (J := Fin 7) H ({∅} : Finset (Finset (Fin 0))) 2 6 2
    (by simp [size]) (by simp) (by rw [card_singleton,na,nb,cap]; omega)
  have ne : (({∅} : Finset (Finset (Fin 0))) ×ˢ (A ×ˢ B)).Nonempty := by
    rw [← card_pos,card_product,card_product,card_singleton,na,nb]; decide
  obtain ⟨⟨s,x,y⟩,mem,only⟩ := pinpoint ne ok
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp mem).2
  let g := fun X Y => f (cell e ∅ X Y)
  let L := fun Y => (pairStarts (fun X => g X Y)).erase x
  let R := fun X => (fourStarts (g X)).erase y
  have marks := simultaneous (A.erase x) (B.erase y) L R (l := 5) (r := 17)
    (fun Y _ => trimmed x (filter_subset ..) (Five.pair_origins (by simp) (fun X => g X Y)))
    (fun X _ => trimmed y (filter_subset ..) (four_origins (by simp) (g X)))
  have ca : (A.erase x).card = 9 := by rw [card_erase_of_mem hx,na]
  have cb : (B.erase y).card = 34 := by rw [card_erase_of_mem hy,nb]
  rw [ca,cb] at marks
  obtain ⟨⟨X,Y⟩,hit⟩ := card_pos.mp (show 0 < (junctions (A.erase x) (B.erase y) L R).card by omega)
  simp only [junctions,mem_filter] at hit
  obtain ⟨l,r⟩ := hit.2
  obtain ⟨nx,left⟩ := mem_erase.mp l
  obtain ⟨ny,right⟩ := mem_erase.mp r
  refine five (e := e) (s := ∅) (X := X) (Y := Y) (by simp) (by simp) ?_ ?_ left right
  · intro U hu bad
    have eq := only (∅,U,Y) (mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨member hu,(mem_filter.mp right).1⟩⟩) bad
    exact ny (congrArg (fun p => p.2.2) eq)
  · intro V hv bad
    have eq := only (∅,X,V) (mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨(mem_filter.mp left).1,member hv⟩⟩) bad
    exact nx (congrArg (fun p => p.2.1) eq)

omit [Fintype K] in
private lemma intact {D : Type} [DecidableEq D] {e : ((Fin 7 ⊕ Fin 7) ⊕ D) ≃ K}
    {s : Finset D} {r : ℕ} (size : 3+4+s.card = r) (f : Finset K → Bool)
    (live : ∀ X Y : Finset (Fin 7), X.card = 3 → Y.card = 4 → cell e s X Y ∉ H) :
    ∃ U X Y V : Finset (Fin 7), U.card = 3 ∧ X.card = 3 ∧ Y.card = 4 ∧ V.card = 4 ∧
      (U \ X).card = 3 ∧ (Y \ V).card = 3 ∧ Path H f r (cell e s U Y) (cell e s X V) 6 := by
  let g := fun X Y => f (cell e s X Y)
  obtain ⟨⟨X,Y⟩,mem⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 35)
    (triple_junctions (by simp) (by simp) g))
  simp only [tripleJoins,junctions,mem_filter] at mem
  obtain ⟨l,h⟩ := mem.2
  have hx := (mem_powersetCard.mp (mem_filter.mp l).1).2
  have hy := (mem_powersetCard.mp (mem_filter.mp h).1).2
  obtain ⟨U,V,hu,hv,_,_,a,b,p⟩ := six (e := e) (f := f) (X := X) (Y := Y) (by simp) size
    (fun T ht => live T Y ht hy) (fun T ht => live X T hx ht) l h
  exact ⟨U,X,Y,V,hu,hx,hy,hv,a,b,p⟩

theorem fourteen (size : Fintype.card K = 14) (holes : H.card ≤ 2) (f : Finset K → Bool) :
    Strip H f 7 6 := by
  have price : (slice (Fin 7) 3).card * (slice (Fin 7) 4).card = 1225 := by
    rw [volume_slice,volume_slice,Fintype.card_fin]; decide
  have cap : (slice K 7).card = 3432 := by rw [volume_slice,size]; decide
  obtain ⟨e,ok⟩ := locate (I := Fin 7) (J := Fin 7) H ({∅} : Finset (Finset (Fin 0))) 3 7 1
    (by simp [size]) (by simp) (by rw [price,cap,card_singleton]; omega)
  have live (X Y : Finset (Fin 7)) (hx : X.card = 3) (hy : Y.card = 4) : cell e ∅ X Y ∉ H := by
    intro bad
    apply (Nat.not_lt_of_ge (Nat.succ_le_of_lt (card_pos.mpr ?_))) ok
    exact ⟨(∅,X,Y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨member hx,member hy⟩⟩,bad⟩⟩
  obtain ⟨U,X,Y,V,_,_,_,_,a,b,p⟩ := intact (r := 7) (by simp) f live
  exact ⟨_,_,by rw [distance,a,b],p⟩

/-- Across both exterior choices together there is at most one hole.
The images of the two ends differ, so at least one can be extended. -/
theorem sixteen (size : Fintype.card K = 16) (holes : H.card ≤ 10) (f : Finset K → Bool) :
    Seven H f := by
  let S := ({ {0}, {1} } : Finset (Finset (Fin 2)))
  let A := slice (Fin 7) 3
  let B := slice (Fin 7) 4
  have price : (S ×ˢ (A ×ˢ B)).card = 2450 := by
    unfold A B; rw [card_product,card_product,volume_slice,volume_slice,Fintype.card_fin]
    rw [show S.card = 2 by decide]; decide
  have cap : (slice K 8).card = 12870 := by rw [volume_slice,size]; decide
  obtain ⟨e,ok⟩ := locate (I := Fin 7) (J := Fin 7) H S 3 8 2 (by simp [size])
    (by simp [S]) (by rw [← card_product,← card_product,price,cap]; omega)
  obtain ⟨⟨t,x,y⟩,mem,only⟩ := pinpoint (card_pos.mp (by omega : 0 < (S ×ˢ (A ×ˢ B)).card)) ok
  have ht := (mem_product.mp mem).1
  have other : ∃ s ∈ S, s ≠ t ∧ s.card = 1 ∧ t.card = 1 ∧ (s \ t).card = 1 := by
    simp only [S,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨{1},by decide⟩
    · exact ⟨{0},by decide⟩
  obtain ⟨s,ms,ne,hs,wt,step⟩ := other
  have live (X Y : Finset (Fin 7)) (hx : X.card = 3) (hy : Y.card = 4) : cell e s X Y ∉ H := by
    intro bad
    have eq := only (s,X,Y) (mem_product.mpr ⟨ms,mem_product.mpr ⟨member hx,member hy⟩⟩) bad
    exact ne (congrArg Prod.fst eq)
  obtain ⟨U,X,Y,V,hu,hx,hy,hv,a,b,p⟩ := intact (r := 8) (by omega) f live
  by_cases bad : cell e t X V ∈ H
  · have safe : cell e t U Y ∉ H := by
      intro hit
      have u := only (t,U,Y) (mem_product.mpr ⟨ht,mem_product.mpr ⟨member hu,member hy⟩⟩) hit
      have v := only (t,X,V) (mem_product.mpr ⟨ht,mem_product.mpr ⟨member hx,member hv⟩⟩) bad
      have eq : U = X := congrArg (fun z => z.2.1) (u.trans v.symm)
      simp [eq] at a
    refine ⟨_,_,cell e t U Y,p.reverse,by rw [size_cell,hu,hy,wt],safe,by simp [across,step],?_⟩
    have aa := card_sdiff_add_card_inter X U
    have ab := card_sdiff_add_card_inter U X
    have ba := card_sdiff_add_card_inter V Y
    have bb := card_sdiff_add_card_inter Y V
    rw [inter_comm X] at aa
    rw [inter_comm V] at ba
    rw [across,step]; omega
  · exact ⟨_,_,cell e t X V,p,by rw [size_cell,hx,hv,wt],bad,by simp [across,step],by rw [across,a,b,step]⟩

end
end GeodesicConsensus.Origins.Erasure
