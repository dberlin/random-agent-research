import Mathlib
import Resolution

/-!
# Hitting refutations

A *Hitting refutation* of a CNF `Φ` is an unsatisfiable hitting formula `G` (every total
assignment falsifies exactly one clause of `G`) each of whose clauses is a weakening of a
clause of `Φ`.  A Hitting refutation with `m` clauses yields a tree-like Resolution refutation
of `Φ` itself of size at most `3 * F m ≤ 3 * exp ((log m)^2 / 2 + 2)`.

The notion of tree-like Resolution (`Deriv`, `Deriv.size`) is the one of `Resolution.lean`.
-/

namespace SubcubeSearch

variable {n : ℕ}

/-- The search tree of an unsatisfiable hitting formula: a decision tree with at most `F m`
leaves which names, on every input, the clause falsified by the input. -/
theorem exists_hitting_tree {m : ℕ} (G : Fin m → Clause n) (hG : IsUnsatHitting G) :
    ∃ t : DTree n (Fin m), (∀ x, ¬ Satisfies x (G (t.eval x))) ∧ (t.leaves : ℝ) ≤ F m := by
  classical
  -- the falsifiable clauses give a partition of the cube
  let S : Finset (Fin m) := Finset.univ.filter (fun j => ∃ y, ¬ Satisfies y (G j))
  have hP : ∀ x, ∃! j, j ∈ S ∧ Sat x (termOf (G j)) := by
    intro x
    obtain ⟨j, hj, huniq⟩ := hG x
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj⟩
    refine ⟨j, ⟨hjS, (sat_termOf_iff ⟨x, hj⟩ x).mpr hj⟩, ?_⟩
    rintro k ⟨hkS, hk⟩
    have hk' := (Finset.mem_filter.mp hkS).2
    exact huniq k ((sat_termOf_iff hk' x).mp hk)
  obtain ⟨t, ht, hl, _, _⟩ := exists_tree_aux S.card (fun j => termOf (G j)) S Finset.univ rfl hP
    (fun j _ i hi => absurd (Finset.mem_univ i) hi)
  refine ⟨t, fun x => ?_, ?_⟩
  · obtain ⟨hS, hsat⟩ := ht x
    exact (sat_termOf_iff (Finset.mem_filter.mp hS).2 x).mp hsat
  · have hcard : S.card ≤ m := by
      have := Finset.card_le_univ S
      simpa using this
    exact hl.trans (F_mono hcard)

/-- A Hitting refutation of `Φ` with `m` clauses yields a tree-like Resolution refutation
of `Φ` of size at most `3 * F m`. -/
theorem exists_refutation_of_hitting_refutation {n m : ℕ} (Φ : Set (Clause n))
    (G : Fin m → Clause n) (hG : IsUnsatHitting G)
    (hw : ∀ j, ∃ C ∈ Φ, C ⊆ G j) :
    ∃ d : Deriv Φ ∅, (d.size : ℝ) ≤ 3 * F m := by
  choose C hCΦ hCsub using hw
  obtain ⟨t, ht, hl⟩ := exists_hitting_tree G hG
  -- falsifying `G j` falsifies its subclause `C j`
  obtain ⟨d, hd⟩ := exists_refutation_of_tree Φ C hCΦ t (fun x hsat => by
    obtain ⟨l, hlC, hlx⟩ := hsat
    exact ht x ⟨l, hCsub _ hlC, hlx⟩)
  refine ⟨d, ?_⟩
  have hd' : (d.size : ℝ) + 1 ≤ 3 * (t.leaves : ℝ) := by exact_mod_cast hd
  linarith

/-- The same with the closed-form bound. -/
theorem exists_refutation_of_hitting_refutation_exp {n m : ℕ} (Φ : Set (Clause n))
    (G : Fin m → Clause n) (hG : IsUnsatHitting G)
    (hw : ∀ j, ∃ C ∈ Φ, C ⊆ G j) :
    ∃ d : Deriv Φ ∅, (d.size : ℝ) ≤ 3 * Real.exp ((Real.log m) ^ 2 / 2 + 2) := by
  obtain ⟨d, hd⟩ := exists_refutation_of_hitting_refutation Φ G hG hw
  have hm : 1 ≤ m := by
    obtain ⟨j, _, _⟩ := hG (fun _ => false)
    exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact j.elim0)
  have hF := F_le_exp m hm
  exact ⟨d, by linarith⟩

end SubcubeSearch

#print axioms SubcubeSearch.exists_refutation_of_hitting_refutation
#print axioms SubcubeSearch.exists_refutation_of_hitting_refutation_exp
