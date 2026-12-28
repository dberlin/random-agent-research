module

public import MaryGraph

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {n k l : ℕ} {X B : Type} (e : Fin k × Fin l ↪ Fin n) (a : X) (b₀ b₁ : B)

/-- The embedding gives disjoint blocks and leaves the remaining coordinates free. -/
def wins (x : Fin n → X) (j : Fin k) : Prop := ∀ r : Fin l, x (e (j, r)) = a

def tribes (x : Fin n → X) : B := if ∃ j, wins e a x j then b₁ else b₀

lemma tribes_range (x : Fin n → X) : tribes e a b₀ b₁ x = b₀ ∨ tribes e a b₀ b₁ x = b₁ := by
  unfold tribes
  split <;> simp

variable [Fintype X]

/-- On a losing input choose one defect per block. Any sensitive neighbor must
repair one of these chosen defects and cannot change any other letter. -/
lemma losing_bound (x : Fin n → X) (h : ¬∃ j, wins e a x j) :
    (neighbors (A := fun _ => X) (tribes e a b₀ b₁) x).card ≤ k := by
  have hd (j : Fin k) : ∃ r : Fin l, x (e (j, r)) ≠ a :=
    not_forall.mp fun hw => h ⟨j, hw⟩
  choose r hr using hd
  let repair (j : Fin k) := Function.update x (e (j, r j)) a
  have hs : neighbors (A := fun _ => X) (tribes e a b₀ b₁) x ⊆ univ.image repair := by
    intro y hy
    obtain ⟨i, hi⟩ := (mem_neighbors _).mp hy
    have hw : ∃ j, wins e a y j := by
      by_contra hn
      exact hi.1 (by simp [tribes, hn, h])
    obtain ⟨j, hj⟩ := hw
    have he : e (j, r j) = i := by
      by_contra hne
      exact hr j ((hi.2 _ hne).symm.trans (hj _))
    refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
    exact Function.update_eq_iff.mpr ⟨(hj _).symm, fun s hs =>
      (hi.2 s (fun hsi => hs (hsi.trans he.symm))).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

/-- On a winning input any sensitive neighbor must spoil the same fixed winning
block. There are exactly `m - 1` candidate replacements at each position. -/
lemma winning_bound (x : Fin n → X) (h : ∃ j, wins e a x j) :
    (neighbors (A := fun _ => X) (tribes e a b₀ b₁) x).card ≤ l * (Fintype.card X - 1) := by
  obtain ⟨j, hj⟩ := h
  let spoil (p : Fin l × X) := Function.update x (e (j, p.1)) p.2
  let choices := (univ : Finset (Fin l)) ×ˢ (univ.erase a)
  have hs : neighbors (A := fun _ => X) (tribes e a b₀ b₁) x ⊆ choices.image spoil := by
    intro y hy
    obtain ⟨i, hi⟩ := (mem_neighbors _).mp hy
    have hn : ¬wins e a y j := by
      intro hw
      have hx : ∃ z, wins e a x z := ⟨j, hj⟩
      have hy' : ∃ z, wins e a y z := ⟨j, hw⟩
      exact hi.1 (by simp [tribes, hy', hx])
    obtain ⟨r, hr⟩ := not_forall.mp hn
    have he : e (j, r) = i := by
      by_contra hne
      exact hr ((hi.2 _ hne).trans (hj r))
    refine mem_image.mpr ⟨(r, y (e (j, r))), mem_product.mpr
      ⟨mem_univ _, mem_erase.mpr ⟨hr, mem_univ _⟩⟩, ?_⟩
    exact Function.update_eq_iff.mpr ⟨rfl, fun s hs =>
      (hi.2 s (fun hsi => hs (hsi.trans he.symm))).symm⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simp [choices, card_erase_of_mem]

lemma tribes_upper : sensitivity (A := fun _ => X) (tribes e a b₀ b₁) ≤
    max k (l * (Fintype.card X - 1)) := by
  apply Finset.sup_le
  intro x _
  by_cases hx : ∃ j, wins e a x j
  · exact (winning_bound e a b₀ b₁ x hx).trans (le_max_right _ _)
  · exact (losing_bound e a b₀ b₁ x hx).trans (le_max_left _ _)

end MarySensitivity
