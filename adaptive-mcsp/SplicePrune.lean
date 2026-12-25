module

public import SpliceModel
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A E G : Type}

private theorem small_incoming (s : Finset A) (ne : s.Nonempty) (bad : A → A → Prop)
    (d : ℕ) (out : ∀ a ∈ s, #{b ∈ s | bad a b} ≤ d) :
    ∃ a ∈ s, #{b ∈ s | bad b a} ≤ d := by
  by_contra! h
  have hi : (∑ _a ∈ s, d) < ∑ a ∈ s, #{b ∈ s | bad b a} :=
    sum_lt_sum_of_nonempty ne h
  have eq : (∑ a ∈ s, #{b ∈ s | bad b a}) = ∑ b ∈ s, #{a ∈ s | bad b a} := by
    simp only [card_filter]
    rw [sum_comm]
  rw [eq] at hi
  exact hi.not_ge (sum_le_sum out)

/-- Bounded outdegree suffices: at each deletion only the chosen vertex needs
an indegree bound. Loops do not constrain the resulting set. -/
theorem independent (bad : A → A → Prop) (d : ℕ) (s : Finset A)
    (out : ∀ a ∈ s, #{b ∈ s | bad a b} ≤ d) :
    ∃ t ⊆ s, s.card ≤ (2*d+1)*t.card ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬bad a b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain he | ne := s.eq_empty_or_nonempty
    · subst s; exact ⟨∅, by simp⟩
    obtain ⟨a,ha,hin⟩ := small_incoming s ne bad d out
    let del := insert a (s.filter (bad a) ∪ s.filter (fun b => bad b a))
    have hd : del.card ≤ 2*d+1 := by
      have hu := card_union_le (s.filter (bad a)) (s.filter (fun b => bad b a))
      rw [two_mul]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (hu.trans (Nat.add_le_add (out a ha) hin)) 1)
    have ss : s \ del ⊂ s := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h ha)).2 (mem_insert_self _ _)
    obtain ⟨u,hu,hsize,hgood⟩ := ih _ ss (fun b hb =>
      (card_le_card (filter_subset_filter _ ss.1)).trans (out b (ss.1 hb)))
    have clear (b) (hb : b ∈ u) : b ≠ a ∧ ¬bad a b ∧ ¬bad b a := by
      obtain ⟨bs,bd⟩ := mem_sdiff.mp (hu hb)
      simpa [del,bs] using bd
    refine ⟨insert a u, insert_subset ha (hu.trans ss.1), ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => (clear a h).1 rfl), Nat.mul_add, Nat.mul_one]
      have cover : s ⊆ s \ del ∪ del := by
        intro b hb
        by_cases h : b ∈ del
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,h⟩)
      have := (card_le_card cover).trans (card_union_le _ _)
      omega
    · intro b hb c hc hbc
      rcases mem_insert.mp hb with ba | bu <;> rcases mem_insert.mp hc with ca | cu
      · exact (hbc (ba.trans ca.symm)).elim
      · rw [ba]; exact (clear c cu).2.1
      · rw [ca]; exact (clear b bu).2.2
      · exact hgood b bu c cu hbc

private theorem prune_aux (lab : E → A → G) (l : ℕ) (cells : Finset (E × G))
    (s : Finset A) (live : ∀ a ∈ s, ∀ e, (e, lab e a) ∈ cells) :
    ∃ t ⊆ s, s.card ≤ t.card + cells.card*l ∧
      ∀ a ∈ t, ∀ e, l ≤ #{b ∈ t | lab e b = lab e a} := by
  induction cells using Finset.strongInductionOn generalizing s with
  | _ cells ih =>
    by_cases h : ∀ a ∈ s, ∀ e, l ≤ #{b ∈ s | lab e b = lab e a}
    · exact ⟨s, Subset.rfl, Nat.le_add_right _ _, h⟩
    push Not at h
    obtain ⟨a,ha,e,small⟩ := h
    let cell := (e,lab e a)
    have hc : cell ∈ cells := live a ha e
    let rest := s.filter (fun b => ¬lab e b = lab e a)
    have hs : rest ⊆ s := filter_subset _ _
    have next : ∀ b ∈ rest, ∀ i, (i,lab i b) ∈ cells.erase cell := by
      intro b hb i
      refine mem_erase.mpr ⟨?_,live b (hs hb) i⟩
      intro eq
      have hi : i = e := congrArg Prod.fst eq
      subst i
      exact (mem_filter.mp hb).2 (congrArg Prod.snd eq)
    obtain ⟨t,ht,price,ok⟩ := ih _ (erase_ssubset hc) rest next
    refine ⟨t,ht.trans hs,?_,ok⟩
    have eq := card_filter_add_card_filter_not (s := s) (fun b => lab e b = lab e a)
    rw [← card_erase_add_one hc, Nat.add_mul, Nat.one_mul]
    unfold rest at price
    omega

/-- Each deleted fibre is charged once to its edge and gate label, even if
previous deletions on other edges made it small. -/
theorem prune [Fintype E] [Fintype G] (lab : E → A → G) (l : ℕ) (s : Finset A) :
    ∃ t ⊆ s, s.card ≤ t.card + Fintype.card E * Fintype.card G * l ∧
      ∀ a ∈ t, ∀ e, l ≤ #{b ∈ t | lab e b = lab e a} := by
  simpa only [card_univ, Fintype.card_prod] using
    prune_aux lab l univ s (fun _ _ _ => mem_univ _)

#check independent
#check prune
#print axioms independent
#print axioms prune
end
end AdaptiveMCSP
