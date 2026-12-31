module

public import QueryPairs
public import CubeDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {X A J : Type}

def only (a q : Bool × J → A) (b : Bool) := ∃ i : Bool × J,
  q i = a i ∧ i.1 = b ∧ ∀ j, q j = a j → j = i

def result (a : X → Bool × J → A) (q : Bool × J → A) : Promise X := fun x =>
  if h : ∃ b, only (a x) q b then some h.choose else none

lemma legal {a : X → Bool × J → A} {q : Bool × J → A} {x : X} {b : Bool} :
    result a q x = some b ↔ only (a x) q b := by
  unfold result
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · exact fun e => e ▸ h.choose_spec
    · rintro ⟨j,hj,eq,_⟩
      obtain ⟨i,_,hi,one⟩ := h.choose_spec
      rw [← eq,one j hj,hi]
  · rename_i h
    exact ⟨by simp,fun l => (h ⟨_,l⟩).elim⟩

variable [Fintype J]

def count (a q : Bool × J → A) (b : Bool) := #{j | q (b,j) = a (b,j)}

lemma count_le (a q : Bool × J → A) (b : Bool) : count a q b ≤ #{j | q j = a j} := by
  refine card_le_card_of_injOn (Prod.mk b) (fun j h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) ?_
  exact fun _ _ _ _ e => congrArg Prod.snd e

lemma count_legal {a q : Bool × J → A} {b : Bool} (h : only a q b) (c : Bool) :
    count a q c = if c = b then 1 else 0 := by
  obtain ⟨⟨d,j⟩,hit,rfl,one⟩ := h
  have eq (k : J) : q (c,k) = a (c,k) ↔ c = d ∧ k = j := by
    constructor
    · intro t
      exact Prod.mk.inj (one (c,k) t)
    · rintro ⟨rfl,rfl⟩
      exact hit
  change count a q c = if c = d then 1 else 0
  by_cases e : c = d
  · subst c
    simp [count,eq]
    exact card_eq_one.mpr ⟨j,by ext k; simp⟩
  simp [count,eq,e]

/-- A match of the chosen color is spoiled only when a *different*
    event (of either color) also matches. -/
lemma spoiled {a : X → Bool × J → A} {q : Bool × J → A} {x : X} {b : Bool} {j : J}
    (hit : q (b,j) = a x (b,j)) (fail : result a q x ≠ some b) :
    1 ≤ ∑ k, pair (a x) q (b,j) k := by
  have no : ¬∀ k, q k = a x k → k = (b,j) := fun h =>
    fail (legal.mpr ⟨(b,j),hit,rfl,h⟩)
  obtain ⟨k,hk,ne⟩ := not_forall.mp no |>.imp fun _ e => not_imp.mp e
  have h := single_le_sum (f:=fun l => pair (a x) q (b,j) l)
    (fun _ _ => pair_nn ..) (mem_univ k)
  have event : pair (a x) q (b,j) k = 1 := by
    unfold pair
    exact ite_eq_left ⟨Ne.symm ne,hit,hk⟩
  exact event.symm.le.trans h

end PartialComposition.Quantum.Samples
