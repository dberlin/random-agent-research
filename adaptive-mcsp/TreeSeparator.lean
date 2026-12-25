module

public import SpliceTree
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {V : Type} [LinearOrder V] {H : ℕ}

private theorem fibre_insert {s : Finset V} {x : V} (hx : x ∉ s)
    (c : V → V) (a j : V) (w : V → ℕ) :
    (∑ y ∈ (insert x s).filter (fun y => Function.update c x a y = j), w y) =
      (if a = j then w x else 0) + ∑ y ∈ s.filter (fun y => c y = j), w y := by
  rw [sum_filter, sum_insert hx, Function.update_self, sum_filter]
  congr 1
  exact sum_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hx)]

/-- Remove the greatest vertex first. A heavy vertex pays for its own deletion.
A light vertex passes its weight to its parent; if that parent is later deleted,
the vertex becomes the root of a separate component. -/
private theorem weighted_separator (p : V → V) (hp : ∀ x, p x ≤ x) (hH : 1 ≤ H)
    (s : Finset V) (w : V → ℕ) :
    ∃ (S : Finset V) (c : V → V), S ⊆ s ∧ H * S.card ≤ ∑ x ∈ s, w x ∧
      (∀ x ∈ s \ S, c x ∈ s \ S) ∧
      (∀ j, (∑ y ∈ (s \ S).filter (fun y => c y = j), w y) < H) ∧
      ∀ x ∈ s \ S, p x ∈ s \ S → c x = c (p x) := by
  induction s using Finset.induction_on_max generalizing w with
  | empty => exact ⟨∅, id, by simp [show 0 < H from hH]⟩
  | insert x s high ih =>
    have hx : x ∉ s := fun h => (high x h).false
    rw [sum_insert hx]
    by_cases heavy : H ≤ w x
    · obtain ⟨S,c,hS,cost,ids,small,edge⟩ := ih w
      refine ⟨insert x S, c, insert_subset_insert x hS, ?_, ?_⟩
      · rw [card_insert_of_notMem (fun h => hx (hS h)), Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add heavy cost
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hx]
      exact ⟨ids,small,edge⟩
    let w' := fun y => w y + if p x = y then w x else 0
    have total (u : Finset V) : ∑ y ∈ u, w' y =
        (∑ y ∈ u, w y) + if p x ∈ u then w x else 0 := by
      unfold w'
      rw [sum_add_distrib, sum_ite_eq]
    obtain ⟨S,c,hS,cost,ids,small,edge⟩ := ih w'
    let a := if p x ∈ s \ S then c (p x) else x
    refine ⟨S, Function.update c x a, hS.trans (subset_insert _ _), ?_, ?_⟩
    · rw [total] at cost
      split at cost <;> omega
    rw [insert_sdiff_of_notMem _ (fun h => hx (hS h))]
    have fresh : x ∉ s \ S := fun h => hx (sdiff_subset h)
    have old (y) (hy : y ∈ s \ S) : Function.update c x a y = c y :=
      Function.update_of_ne (ne_of_mem_of_not_mem hy fresh) _ _
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · rw [Function.update_self]
        unfold a
        split
        · exact mem_insert_of_mem (ids _ ‹_›)
        · exact mem_insert_self _ _
      rw [old y hy]
      exact mem_insert_of_mem (ids y hy)
    · intro j
      rw [fibre_insert fresh]
      specialize small j
      rw [total] at small
      by_cases h : p x ∈ s \ S
      · simp only [a, ite_eq_left h, mem_filter, true_and, h] at small ⊢
        rwa [Nat.add_comm]
      simp only [a, ite_eq_right h]
      by_cases eq : x = j
      · subst j
        have empty : (s \ S).filter (fun y => c y = x) = ∅ :=
          filter_eq_empty_iff.mpr fun y hy => ne_of_mem_of_not_mem (ids y hy) fresh
        simpa [empty] using Nat.lt_of_not_ge heavy
      rw [ite_eq_right eq, zero_add]
      exact lt_of_le_of_lt (Nat.le_add_right _ _) small
    · intro y hy hpy
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hpy with eq | h
        · rw [eq]
        rw [Function.update_self, old _ h]
        exact ite_eq_left h
      have lt := (hp y).trans_lt (high y (sdiff_subset hy))
      have h := (mem_insert.mp hpy).resolve_left lt.ne
      rw [old y hy, old _ h]
      exact edge y hy h

/-- A sparse vertex separator for an arbitrary parent-before-child tree.
The component labels are vertices; only their fibres outside `S` are counted. -/
theorem tree_separator {m : ℕ} (T : Tree m) (hH : 1 ≤ H) :
    ∃ (S : Finset (Fin (m+1))) (c : Fin (m+1) → Fin (m+1)), H * S.card ≤ m+1 ∧
      (∀ j, #{v ∈ univ \ S | c v = j} ≤ H) ∧
      ∀ i : Fin m, i.succ ∉ S → T.parent i ∉ S → c i.succ = c (T.parent i) := by
  let p : Fin (m+1) → Fin (m+1) := Fin.cases 0 T.parent
  have hp : ∀ x, p x ≤ x := Fin.cases le_rfl fun i => (T.earlier i).le
  obtain ⟨S,c,_,cost,_,small,edge⟩ := weighted_separator p hp hH univ (fun _ => 1)
  refine ⟨S,c,?_,?_,?_⟩
  · simpa using cost
  · intro j
    simpa using (small j).le
  · intro i hi hpi
    exact edge i.succ (mem_sdiff.mpr ⟨mem_univ _,hi⟩) (mem_sdiff.mpr ⟨mem_univ _,hpi⟩)

#check tree_separator
#print axioms tree_separator
end AdaptiveMCSP
