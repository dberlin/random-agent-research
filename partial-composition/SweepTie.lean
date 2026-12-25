module
public import RankParity

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Finset

variable {n : ℕ} [NeZero n]

def key (a : Vector ℕ n) (i : Fin n) := toLex (a[i.val], i)

/-- Minimize the count, breaking ties by the least binary candidate index. -/
def choose (a : Vector ℕ n) : Fin n :=
  (ofLex (univ.inf' univ_nonempty (key a))).2

private theorem choose_le (a : Vector ℕ n) (i : Fin n) :
    key a (choose a) ≤ key a i := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (key a)
  have h := inf'_le (key a) (mem_univ i)
  rw [hj] at h
  rw [choose, hj]
  exact h

theorem choose_min (a : Vector ℕ n) (i : Fin n) : a[(choose a).val] ≤ a[i.val] := by
  exact (Prod.Lex.le_iff.mp (choose_le a i)).elim le_of_lt fun p => p.1.le

omit [NeZero n] in
private theorem least_index {x y : ℕ} {i j : Fin n}
    (h : toLex (x, i) ≤ toLex (y, j)) (hy : y ≤ x) : i ≤ j := by
  exact ((Prod.Lex.le_iff.mp h).resolve_left (not_lt.mpr hy)).2

theorem choose_eq {m : ℕ} (a : Vector ℕ (2^m)) (w : Multiset (Finset (Fin m) × ℕ))
    (h : ∀ i j : Fin (2^m), a[i.val] ≤ a[j.val] ↔
      Greedy.cost w (word m i) ≤ Greedy.cost w (word m j)) :
    word m (choose a) = Greedy.pick (Equiv.refl _) w := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (Greedy.ranked (Equiv.refl _) w)
  have hr := inf'_le (Greedy.ranked (Equiv.refl _) w) (mem_univ (choose a))
  rw [hj] at hr
  rw [Greedy.pick, hj]
  apply congrArg (word m)
  apply le_antisymm
  · apply least_index (choose_le a j)
    exact (h j (choose a)).mpr ((Prod.Lex.le_iff.mp hr).elim le_of_lt fun p => p.1.le)
  · exact least_index hr ((h (choose a) j).mp (choose_min a j))

#check choose
#print axioms choose
#check choose_min
#print axioms choose_min
#check choose_eq
#print axioms choose_eq
end PartialComposition.Secret.Linear.Sweep
