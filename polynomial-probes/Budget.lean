module

public import Model
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X : Type}

/-- All possible next gates, with the constant false as a stop choice. -/
private def choices (a : Finset (Table X)) : Finset (Table X) :=
  insert (fun _ => false) (((a ×ˢ a).image (fun p x => p.1 x && p.2 x) ∪
    (a ×ˢ a).image (fun p x => p.1 x || p.2 x)) ∪ a.image (fun f x => !(f x)))

private theorem Gate.mem_choices {A : Set (Table X)} {a : Finset (Table X)} {g : Table X}
    (h : Gate A g) (ha : ∀ f ∈ A, f ∈ a) : g ∈ choices a := by
  apply mem_insert_of_mem
  cases h with
  | @and f g hf hg =>
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(f, g), mem_product.mpr ⟨ha f hf, ha g hg⟩, rfl⟩))
  | @or f g hf hg =>
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(f, g), mem_product.mpr ⟨ha f hf, ha g hg⟩, rfl⟩))
  | @not f hf => exact mem_union_right _ (mem_image.mpr ⟨f, ha f hf, rfl⟩)

private theorem card_choices (a : Finset (Table X)) {N : ℕ} (ha : a.card ≤ N) :
    (choices a).card ≤ 2*N^2 + N + 1 := by
  have hp : (a ×ˢ a).card ≤ N^2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul ha ha
  unfold choices
  rw [two_mul]
  refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (Nat.le_refl 1))
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hp) (card_image_le.trans hp)))
    (card_image_le.trans ha))

/-- The extra choice in the exponent is for the final output wire. -/
private theorem cover (s N : ℕ) (A : Set (Table X)) (a : Finset (Table X))
    (ha : ∀ f ∈ A, f ∈ a) (hn : a.card + s ≤ N) :
    ∃ b : Finset (Table X), (∀ f, Run A s f → f ∈ b) ∧ b.card ≤ (2*N^2 + N + 1)^(s+1) := by
  induction s generalizing A a with
  | zero =>
    refine ⟨a, ?_, ?_⟩
    · intro f h
      cases h with | output h => exact ha _ h
    · rw [pow_one]
      omega
  | succ s ih =>
    have step (g : Table X) := ih (insert g A) (insert g a) (by
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ha _ hf)) (by have := card_insert_le g a; omega)
    let b := fun g => (step g).choose
    refine ⟨(choices a).biUnion b, ?_, ?_⟩
    · intro f h
      apply mem_biUnion.mpr
      cases h with
      | output hf =>
        exact ⟨fun _ => false, mem_insert_self _ _,
          (step _).choose_spec.1 _ (.output (Set.subset_insert _ _ hf))⟩
      | step hg h => exact ⟨_, hg.mem_choices ha, (step _).choose_spec.1 _ h⟩
    · refine (card_biUnion_le_card_mul _ b _ (fun g _ => (step g).choose_spec.2)).trans ?_
      rw [pow_succ' _ (s+1)]
      exact Nat.mul_le_mul (card_choices a (N := N) (by omega)) (Nat.le_refl _)

theorem count_small {n s : ℕ} (hs : 4 ≤ s) (hn : n ≤ s) :
    (univ.filter (fun x : Table (Addr n) => Small s x)).card ≤ 2^(16*s*Nat.log 2 s) := by
  let a : Finset (Table (Addr n)) := (univ : Finset Bool).image (fun b _ => b) ∪
    (univ : Finset (Fin n)).image (fun i x => x i)
  have ha : ∀ f ∈ inputs n, f ∈ a := by
    rintro f (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ b))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hN : a.card + s ≤ 3*s := by
    have h : a.card ≤ (univ : Finset Bool).card + (univ : Finset (Fin n)).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [card_univ, card_univ, Fintype.card_bool, Fintype.card_fin] at h
    omega
  obtain ⟨b, hb, hc⟩ := cover s _ _ a ha hN
  refine (card_le_card (fun f hf => hb f (mem_filter.mp hf).2)).trans (hc.trans ?_)
  have hl : 2 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) hs
  have hp := Nat.lt_pow_succ_log_self (b := 2) (by decide) s
  calc
    _ ≤ (2^(6*Nat.log 2 s))^(s+1) := by
      apply Nat.pow_le_pow_left
      calc
        _ ≤ 32*s^2 := by nlinarith
        _ ≤ 2^5 * (2^(Nat.log 2 s + 1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.le _)
        _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end
end Probes
