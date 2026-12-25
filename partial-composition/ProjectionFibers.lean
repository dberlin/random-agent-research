module
public import LinearIndex

@[expose] public section
namespace PartialComposition.Secret.Linear

theorem match_fibers {X Y Z : Type} [Finite X] [Finite Y] (f : X → Z) (g : Y → Z)
    (h : ∀ z, Nat.card {x // f x = z} = Nat.card {y // g y = z}) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  classical
  let e := fun z => Classical.choice (Finite.card_eq.mp (h z))
  refine ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv g), fun x => ?_⟩
  exact (e (f x) ⟨x, rfl⟩).property

theorem heavy_parents {X Y : Type} (S : Finset (X × Y)) {a b : ℕ} (small : S.card < a*b) :
    ∃ H : Finset X, H.card < a ∧ ∀ x, x ∉ H →
      ∃ T : Finset Y, T.card < b ∧ ∀ y, (x,y) ∈ S → y ∈ T := by
  classical
  let P := S.image Prod.fst
  let F := fun x => S.filter fun p => p.1 = x
  let H := P.filter fun x => b ≤ (F x).card
  refine ⟨H, ?_, ?_⟩
  · suffices H.card * b < a * b from Nat.lt_of_mul_lt_mul_right this
    calc
      H.card * b = ∑ _x ∈ H, b := by simp
      _ ≤ ∑ x ∈ H, (F x).card := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ P, (F x).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = S.card := by
        symm
        apply Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        intro p hp
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      _ < a * b := small
  · intro x hx
    refine ⟨(F x).image Prod.snd, lt_of_le_of_lt Finset.card_image_le ?_, ?_⟩
    · by_contra! h
      have hb : 0 < b := Nat.pos_of_ne_zero fun he => by simp [he] at small
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (hb.trans_le h)
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hs, he⟩, h⟩)
    · exact fun y hy => Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

#check match_fibers
#print axioms match_fibers
#check heavy_parents
#print axioms heavy_parents
end PartialComposition.Secret.Linear
