module

public import DepthBias

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Finset Multi.ParityEdges

variable {b : ℕ}

/-- Number of leaves of an ordinary bit tree, not the number of OR queries. -/
def leafCount : Row b → ℕ
  | .leaf _ => 1
  | .test _ next => leafCount (next true) + leafCount (next false)

/-- Along any root-to-leaf path a coordinate is either fixed or free.
    Empty paths and contradictory tests require no special treatment. -/
def Rect (s : Finset (Cube b)) := ∀ i : Fin b,
  (∀ x ∈ s, ∀ y ∈ s, x i = y i) ∨ (∀ x ∈ s, flip i x ∈ s)

theorem Rect.pin {s : Finset (Cube b)} (h : Rect s) (j : Fin b) (c : Bool) :
    Rect (s.filter fun x => x j = c) := by
  intro i
  by_cases ij : i = j
  · subst i
    exact .inl fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rcases h i with fixed | free
  · exact .inl fun x hx y hy => fixed x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  · refine .inr fun x hx => mem_filter.mpr ⟨free x (mem_filter.mp hx).1,?_⟩
    exact (show flip i x j = x j from ite_eq_right (Ne.symm ij)).trans (mem_filter.mp hx).2

def vote (x : Cube b) (a : Bool) : ℝ := if parity x = a then 1 else -1

theorem Rect.leaf {s : Finset (Cube b)} (h : Rect s) (a : Bool) :
    |∑ x ∈ s, vote x a| ≤ 1 := by
  by_cases free : ∃ i, ∀ x ∈ s, flip i x ∈ s
  · obtain ⟨i,hi⟩ := free
    have eq : ∑ x ∈ s, vote x a = ∑ x ∈ s, -vote x a := by
      refine sum_bij' (fun x _ => flip i x) (fun x _ => flip i x) hi hi
        (fun x _ => flip_twice i x) (fun x _ => flip_twice i x) ?_
      intro x _
      rw [vote,vote,parity_flip]
      cases parity x <;> cases a <;> norm_num
    rw [sum_neg_distrib] at eq
    have zero : ∑ x ∈ s, vote x a = 0 := by linarith
    rw [zero,abs_zero]; exact zero_le_one
  · have small : s.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact funext fun i => (h i).resolve_right (not_exists.mp free i) x hx y hy
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have weight (x : Cube b) : |vote x a| = 1 := by unfold vote; split <;> norm_num
    simpa [weight] using (Nat.cast_le.mpr small : (s.card : ℝ) ≤ ↑(1:ℕ))

/-- Repeated bit tests are allowed; no normal form for Rossman's tree is
    assumed. Each reachable terminal has signed contribution at most one. -/
theorem leaf_sum (r : Row b) {s : Finset (Cube b)} (hs : Rect s) :
    |∑ x ∈ s, vote x (run x r).1| ≤ leafCount r := by
  induction r generalizing s with
  | leaf a => simpa only [run,leafCount,Nat.cast_one] using hs.leaf a
  | test j next ih =>
    let f (x : Cube b) := vote x (run x (.test j next)).1
    have price (c : Bool) : |∑ x ∈ s.filter (fun x => x j = c), f x| ≤ leafCount (next c) := by
      have eq : ∑ x ∈ s.filter (fun x => x j = c), f x =
          ∑ x ∈ s.filter (fun x => x j = c), vote x (run x (next c)).1 := by
        exact sum_congr rfl fun x hx => by simp only [f,run,(mem_filter.mp hx).2]
      rw [eq]; exact ih c (hs.pin j c)
    have neg : s.filter (fun x => ¬x j = true) = s.filter (fun x => x j = false) := by simp
    change |∑ x ∈ s, f x| ≤ _
    rw [← sum_filter_add_sum_filter_not s (fun x => x j = true) f,neg,leafCount,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (price true) (price false))

end Multi.DepthLadder
