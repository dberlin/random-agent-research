module

public import FiveOrigins
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
open scoped Classical
noncomputable section

variable {α β : Type}

/-- Count cells marked on both of their lines. The two marks must refer to
one cell; one cannot select the arms independently at different starts. -/
def junctions (A : Finset α) (B : Finset β) (L : β → Finset α) (R : α → Finset β) :=
  (A ×ˢ B).filter fun p => p.1 ∈ L p.2 ∧ p.2 ∈ R p.1

lemma simultaneous (A : Finset α) (B : Finset β) (L : β → Finset α) (R : α → Finset β)
    {l r : ℕ} (left : ∀ y ∈ B, L y ⊆ A ∧ l ≤ (L y).card)
    (right : ∀ x ∈ A, R x ⊆ B ∧ r ≤ (R x).card) :
    B.card * l + A.card * r ≤ (junctions A B L R).card + A.card * B.card := by
  have marks {U V : Type} (S : Finset U) (T : Finset V) (P : U → Finset V) (k : ℕ)
      (h : ∀ i ∈ S, P i ⊆ T ∧ k ≤ (P i).card) :
      S.card * k ≤ ∑ i ∈ S, ∑ j ∈ T, if j ∈ P i then 1 else 0 := by
    calc
      _ = ∑ _i ∈ S, k := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        simpa [inter_eq_right.mpr (h i hi).1] using (h i hi).2
  have a := marks B A L l left
  rw [sum_comm] at a
  have b := marks A B R r right
  have cap : A.card * B.card = ∑ _x ∈ A, ∑ _y ∈ B, (1 : ℕ) := by simp
  apply (Nat.add_le_add a b).trans
  have both : (junctions A B L R).card = ∑ p ∈ A ×ˢ B,
      if p.1 ∈ L p.2 ∧ p.2 ∈ R p.1 then (1 : ℕ) else 0 := by simp [junctions]
  rw [both,sum_product,cap,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases u : x ∈ L y <;> by_cases v : y ∈ R x <;> simp [u,v]

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

def slice (I : Type) [Fintype I] (n : ℕ) := powersetCard n (univ : Finset I)

def tripleJoins (f : Finset I → Finset J → Bool) :=
  junctions (slice I 3) (slice J 4) (fun y => starts (fun x => f x y)) (fun x => fourStarts (f x))

def pairJoins (f : Finset I → Finset J → Bool) :=
  junctions (slice I 2) (slice J 4) (fun y => pairStarts (fun x => f x y)) (fun x => fourStarts (f x))

theorem triple_junctions (hi : Fintype.card I = 7) (hj : Fintype.card J = 7)
    (f : Finset I → Finset J → Bool) : 35 ≤ (tripleJoins f).card := by
  have h := simultaneous (slice I 3) (slice J 4) (fun y => starts (fun x => f x y))
    (fun x => fourStarts (f x)) (fun y _ => ⟨filter_subset ..,seven_origins hi _⟩)
    (fun x _ => ⟨filter_subset ..,four_origins hj _⟩)
  have a : (slice I 3).card = 35 := by unfold slice; rw [card_powersetCard,card_univ,hi]; decide
  have b : (slice J 4).card = 35 := by unfold slice; rw [card_powersetCard,card_univ,hj]; decide
  rw [a,b] at h
  unfold tripleJoins; omega

theorem pair_junctions (hi : Fintype.card I = 5) (hj : Fintype.card J = 7)
    (f : Finset I → Finset J → Bool) : 40 ≤ (pairJoins f).card := by
  have h := simultaneous (slice I 2) (slice J 4) (fun y => pairStarts (fun x => f x y))
    (fun x => fourStarts (f x)) (fun y _ => ⟨filter_subset ..,Five.pair_origins hi _⟩)
    (fun x _ => ⟨filter_subset ..,four_origins hj _⟩)
  have a : (slice I 2).card = 10 := by unfold slice; rw [card_powersetCard,card_univ,hi]; decide
  have b : (slice J 4).card = 35 := by unfold slice; rw [card_powersetCard,card_univ,hj]; decide
  rw [a,b] at h
  unfold pairJoins; omega

end
end GeodesicConsensus.Origins
