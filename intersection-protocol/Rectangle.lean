import Tree
import Promise

/-! Counting disjoint pairs across *all* branches of a promise tree, including
inputs on which no answer is required. -/
namespace IntersectionProtocol
namespace Rectangle
open Finset
variable {ι : Type*} [DecidableEq ι]

def pairs (A B : Finset (Finset ι)) := (A ×ˢ B).filter (fun p => Disjoint p.1 p.2)

theorem pairs_card (G : Finset ι) : (pairs G.powerset G.powerset).card = 3^G.card := by
  let f := fun p : Finset ι × Finset ι => p.1 ∪ p.2
  have toG : Set.MapsTo f (pairs G.powerset G.powerset) G.powerset := by
    intro p hp
    obtain ⟨h, _⟩ := mem_filter.mp hp
    exact mem_powerset.mpr (union_subset (mem_powerset.mp (mem_product.mp h).1)
      (mem_powerset.mp (mem_product.mp h).2))
  rw [card_eq_sum_card_fiberwise toG]
  calc _ = ∑ U ∈ G.powerset, ∏ _i ∈ U, (2 : ℕ) := by
          apply sum_congr rfl
          intro U hu
          rw [prod_const, ← card_powerset]
          symm
          apply card_bij (fun V _ => (V, U \ V))
          · intro V hv
            have sub := mem_powerset.mp hv
            have ug := mem_powerset.mp hu
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (sub.trans ug),
              mem_powerset.mpr (sdiff_subset.trans ug)⟩, disjoint_sdiff_self_right⟩,
              (union_comm V _).trans (sdiff_union_of_subset sub)⟩
          · intro V _ W _ e
            exact congrArg Prod.fst e
          · rintro ⟨v, w⟩ h
            obtain ⟨hp, eq⟩ := mem_filter.mp h
            have hd := (mem_filter.mp hp).2
            change v ∪ w = U at eq
            subst U
            refine ⟨v, mem_powerset.mpr subset_union_left, Prod.ext rfl ?_⟩
            change (v ∪ w) \ v = w
            ext i
            simp only [mem_sdiff, mem_union]
            exact ⟨fun h => h.1.resolve_left h.2, fun hi => ⟨.inr hi, fun hv => disjoint_left.mp hd hv hi⟩⟩
    _ = 3^G.card := by rw [← prod_one_add]; simp

/-- Fixing both projections onto `I` leaves a rectangle on `J`. Its disjoint
pairs inject into the rectangle bounded in Lemma 12. -/
theorem leaf (I J : Finset ι) (dis : Disjoint I J) (A B : Finset (Finset ι))
    (ha : ∀ u ∈ A, u ⊆ I ∪ J) (hb : ∀ v ∈ B, v ⊆ I ∪ J)
    (avoid : ∀ u ∈ A, ∀ v ∈ B, ∀ i ∈ J, u ∩ v ≠ {i}) :
    (pairs A B).card ≤ 3^I.card * 2^J.card := by
  let proj := fun p : Finset ι × Finset ι => (p.1 ∩ I, p.2 ∩ I)
  have hproj : Set.MapsTo proj (pairs A B) (pairs I.powerset I.powerset) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩, Disjoint.mono inter_subset_left inter_subset_left
        (mem_filter.mp hp).2⟩
  have combine (u : Finset ι) (hu : u ⊆ I ∪ J) : u ∩ J ∪ u ∩ I = u := by
    rw [union_comm, ← inter_union_distrib_left, inter_eq_left.mpr hu]
  rw [card_eq_sum_card_fiberwise hproj, ← pairs_card I, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨u, v⟩ h
  obtain ⟨hp, huv⟩ := mem_filter.mp h
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  have ui : u ⊆ I := mem_powerset.mp hu
  have vi : v ⊆ I := mem_powerset.mp hv
  let C := J.powerset.filter (fun a => a ∪ u ∈ A)
  let D := J.powerset.filter (fun b => b ∪ v ∈ B)
  have bound : (pairs C D).card ≤ 2^J.card := by
    refine rect_disjoint_le J C D (fun _ h => mem_powerset.mp (mem_filter.mp h).1)
      (fun _ h => mem_powerset.mp (mem_filter.mp h).1) ?_
    intro a hac b hbd heq
    have aj : a ⊆ J := mem_powerset.mp (mem_filter.mp hac).1
    have bj : b ⊆ J := mem_powerset.mp (mem_filter.mp hbd).1
    obtain ⟨i, hi⟩ := card_eq_one.mp heq
    have ij : i ∈ J := aj (mem_inter.mp (show i ∈ a ∩ b by rw [hi]; simp)).1
    apply avoid _ (mem_filter.mp hac).2 _ (mem_filter.mp hbd).2 i ij
    rw [← hi]
    ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨ha | hu, hb | hv⟩
      · exact ⟨ha, hb⟩
      · exact absurd (aj ha) (disjoint_left.mp dis (vi hv))
      · exact absurd (bj hb) (disjoint_left.mp dis (ui hu))
      · exact absurd hv (disjoint_left.mp huv hu)
    · exact fun h => ⟨.inl h.1, .inl h.2⟩
  refine le_trans ?_ bound
  have recover (p : Finset ι × Finset ι) (hp : p ∈ pairs A B) (he : proj p = (u,v)) :
      p.1 ∩ J ∪ u = p.1 ∧ p.2 ∩ J ∪ v = p.2 := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h3, h4⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [← h1, ← h2]
    exact ⟨combine _ (ha _ h3), combine _ (hb _ h4)⟩
  apply card_le_card_of_injOn (fun p => (p.1 ∩ J, p.2 ∩ J))
  · intro p hp
    obtain ⟨hh, he⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := recover p hh he
    obtain ⟨hm, hd⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩⟩,
      Disjoint.mono inter_subset_left inter_subset_left hd⟩
    · exact h1.symm ▸ (mem_product.mp hm).1
    · exact h2.symm ▸ (mem_product.mp hm).2
  · intro p hp q hq he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨p1, p2⟩ := recover p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    obtain ⟨q1, q2⟩ := recover q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    rw [e1, q1] at p1
    rw [e2, q2] at p2
    exact Prod.ext p1.symm p2.symm

end Rectangle
end IntersectionProtocol
