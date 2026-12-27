module

public import MultiAnchorBalance
public import MultiAnchorPad
public import MultiAnchorSum

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {k r : ℕ}

theorem digit_block (F : Type*) [Field F] (hk : 0 < k) (a : ℕ) :
    ∃ n : Fin k → ℕ, Block F n (2^a) (digitPrice k a) := by
  cases a with
  | zero => exact ⟨fun _ => 0,by simpa [digitPrice] using Block.scalar F (fun _ : Fin k => 0)⟩
  | succ b =>
    have h := block F (lists k b)
    rw [(balanced hk b).1] at h
    exact ⟨_,h⟩

theorem digit_blocks (F : Type*) [Field F] (hk : 0 < k) (S : Finset ℕ) :
    ∃ n : Fin k → ℕ, Block F n (∑ a ∈ S, 2^a) (exactCost k S) := by
  unfold exactCost
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨_,Block.empty F (fun _ : Fin k => 0)⟩
  | insert a S ha ih =>
    obtain ⟨n,h⟩ := digit_block F hk a
    obtain ⟨m,h'⟩ := ih
    rw [sum_insert ha,sum_insert ha]
    exact ⟨fun i => max (n i) (m i),(h.pad (fun _ => le_max_left _ _)).add
      (h'.pad (fun _ => le_max_right _ _))⟩

/-- Prices at every positive width. The sum is over a binary expansion;
`digit_eq` expresses every positive bit as the paper's balanced product. -/
theorem exact_examples (F : Type*) [Field F] (hk : 0 < k) {S : Finset ℕ}
    (h : ∑ a ∈ S, 2^a = r) :
    ∃ (n : Fin k → ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : Tensor n W F),
      Fintype.card W = r ∧ T (base n) = 1 ∧ Full T ∧ disjointRank T = r ∧
      borderRank T = exactCost k S ∧ essentialRank T = exactCost k S := by
  obtain ⟨n,b⟩ := digit_blocks F hk S
  rw [h] at b
  exact ⟨n,b.exact⟩

end Anchor.Multi
end
