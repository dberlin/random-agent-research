module

public import SpliceModel
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {X V : Type}

/-- A position covered by a mask has a unique donor; uncovered bits may be false. -/
theorem exists_mask_completion (mask : V → Finset X) (donor : V → X → Bool)
    (hd : Pairwise fun i j => Disjoint (mask i) (mask j)) :
    ∃ f : X → Bool, ∀ i, ∀ x ∈ mask i, f x = donor i x := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ mask i then donor h.choose x else false, ?_⟩
  intro i x hx
  have h : ∃ j, x ∈ mask j := ⟨i, hx⟩
  have he : h.choose = i := by
    by_contra hn
    exact disjoint_left.mp (hd hn) h.choose_spec hx
  simp only [dite_eq_left h, he]

variable [Fintype X] {allowed : Finset (X → Bool)} {mask : Finset X} {f : X → Bool}

/-- Encode each subset of the omitted positions by the bits set there. -/
theorem cylinder_card_le
    (h : ∀ g : X → Bool, (∀ x ∈ mask, g x = f x) → g ∈ allowed) :
    2 ^ (Fintype.card X - mask.card) ≤ allowed.card := by
  classical
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ mask), ← card_powerset]
  refine card_le_card_of_injOn (fun s x => if x ∈ mask then f x else decide (x ∈ s)) ?_ ?_
  · exact fun s _ => h _ (fun x hx => ite_eq_left hx)
  intro s hs t ht he
  ext x
  by_cases hx : x ∈ mask
  · have hn : ∀ u ∈ (univ \ mask).powerset, x ∉ u := fun u hu hxu =>
      (mem_sdiff.mp (mem_powerset.mp hu hxu)).2 hx
    simp [hn s hs, hn t ht]
  · simpa [hx] using congrFun he x

/-- A small allowed set bounds the number of untested positions, even for Q = 0. -/
theorem cylinder_omitted_le [DecidableEq X] {Q : ℕ}
    (hcard : allowed.card < 2 ^ (Fintype.card X / Q + 1))
    (h : ∀ g : X → Bool, (∀ x ∈ mask, g x = f x) → g ∈ allowed) :
    Q * (univ \ mask).card ≤ Fintype.card X := by
  rw [card_sdiff_of_subset (subset_univ mask), card_univ]
  apply le_trans _ (Nat.mul_div_le (Fintype.card X) Q)
  apply Nat.mul_le_mul_left
  by_contra! hlt
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hlt))
    ((cylinder_card_le h).trans_lt hcard)

#check exists_mask_completion
#check cylinder_card_le
#check cylinder_omitted_le
#print axioms exists_mask_completion
#print axioms cylinder_card_le
#print axioms cylinder_omitted_le

end AdaptiveMCSP
