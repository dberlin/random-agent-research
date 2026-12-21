import Mathlib
import Basic
import Numeric
import Split
import Tree

/-!
# Headline theorems

If the Boolean cube `{0,1}^n` is partitioned into `m` subcubes, there is a decision tree
querying one variable per node which names, on every input, a cell containing the input, with
at most `F m = ∏_{j=2}^{m} j^{1/(j-1)} ≤ exp ((log m)^2 / 2 + 2)` leaves and depth at most
`min n (m - 1)`.
-/

namespace SubcubeSearch

/-- Main theorem with the depth bound: product bound on the number of leaves, and depth at most
`min n (m - 1)`. -/
theorem exists_search_tree_depth {n m : ℕ} (cells : Fin m → Term n) (h : IsPartition cells) :
    ∃ t : DTree n (Fin m), (∀ x, Sat x (cells (t.eval x))) ∧ (t.leaves : ℝ) ≤ F m ∧
      t.depth ≤ min n (m - 1) := by
  obtain ⟨t, ht, hl, hd1, hd2⟩ := exists_tree_aux m cells Finset.univ Finset.univ (by simp)
    (fun x => by simpa using h x) (fun j _ i hi => absurd (Finset.mem_univ i) hi)
  refine ⟨t, fun x => (ht x).2, by simpa using hl, ?_⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hd1 hd2
  omega

/-- Main theorem: product bound on the number of leaves. -/
theorem exists_search_tree {n m : ℕ} (cells : Fin m → Term n) (h : IsPartition cells) :
    ∃ t : DTree n (Fin m), (∀ x, Sat x (cells (t.eval x))) ∧ (t.leaves : ℝ) ≤ F m := by
  obtain ⟨t, ht, hl, _⟩ := exists_search_tree_depth cells h
  exact ⟨t, ht, hl⟩

/-- The closed-form estimate. -/
theorem F_le_exp (m : ℕ) (hm : 1 ≤ m) :
    F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 2) :=
  F_le_exp' m hm

/-- Combined form. -/
theorem exists_search_tree_exp {n m : ℕ} (cells : Fin m → Term n) (h : IsPartition cells) :
    ∃ t : DTree n (Fin m), (∀ x, Sat x (cells (t.eval x))) ∧
      (t.leaves : ℝ) ≤ Real.exp ((Real.log m) ^ 2 / 2 + 2) := by
  obtain ⟨t, ht, hl⟩ := exists_search_tree cells h
  have hm : 1 ≤ m := by
    obtain ⟨j, _, _⟩ := h (fun _ => false)
    exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact j.elim0)
  exact ⟨t, ht, hl.trans (F_le_exp m hm)⟩

end SubcubeSearch

#print axioms SubcubeSearch.exists_search_tree
#print axioms SubcubeSearch.F_le_exp
#print axioms SubcubeSearch.exists_search_tree_exp
#print axioms SubcubeSearch.exists_search_tree_depth
