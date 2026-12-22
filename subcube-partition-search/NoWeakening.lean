import Mathlib
import Resolution

/-!
# Lemma 7 without the weakening rule, and syntactic hitting formulas

* `Deriv.NoWeaken d`: the derivation `d` uses no weakening step.
* `exists_deriv_of_tree_noWeaken`: below a path `ρ` of a decision tree with `L` leaves one
  derives, without weakening, some subclause of the blocker of `ρ` with at most `2L - 1` nodes.
* `exists_refutation_of_tree_noWeaken`: the variant of Lemma 7 without weakening: a
  refutation with at most `2L - 1` nodes and no weakening step.
* `exists_refutation_of_partition_noWeaken`, `exists_refutation_of_hitting_noWeaken`:
  Corollary 3(a), (b) without weakening, with size at most `2 F(m)`.
* `IsHittingFormula`, `isUnsatHitting_of_hitting`: a hitting formula in the sense of
  Filmus–Hirsch–Riazanov–Smal–Vinyals (every two clauses contain a pair of contrary literals)
  that is unsatisfiable satisfies `IsUnsatHitting`.
-/

namespace SubcubeSearch

variable {n : ℕ}

/-- The derivation uses no weakening step. -/
def Deriv.NoWeaken {Φ : Set (Clause n)} : {C : Clause n} → Deriv Φ C → Prop
  | _, Deriv.ax _ => True
  | _, Deriv.weaken _ _ => False
  | _, Deriv.res _ _ _ _ d₁ d₂ => d₁.NoWeaken ∧ d₂.NoWeaken

theorem blocker_update_false {ρ : Term n} {i : Fin n} (hρ : ρ i = none) {l : Lit n}
    (hl : l ∈ blocker (Function.update ρ i (some false))) (hne : l ≠ (i, true)) :
    l ∈ blocker ρ := by
  obtain ⟨i', s⟩ := l
  rw [mem_blocker] at hl ⊢
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self] at hl
    cases s
    · simp at hl
    · exact absurd rfl hne
  · simpa [Function.update_of_ne hi] using hl

theorem blocker_update_true {ρ : Term n} {i : Fin n} (hρ : ρ i = none) {l : Lit n}
    (hl : l ∈ blocker (Function.update ρ i (some true))) (hne : l ≠ (i, false)) :
    l ∈ blocker ρ := by
  obtain ⟨i', s⟩ := l
  rw [mem_blocker] at hl ⊢
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self] at hl
    cases s
    · exact absurd rfl hne
    · simp at hl
  · simpa [Function.update_of_ne hi] using hl

/-- Without weakening: below a path `ρ` one derives some subclause of the blocker of `ρ`, with
at most `2 L - 1` nodes. -/
theorem exists_deriv_of_tree_noWeaken {ι : Type} (Φ : Set (Clause n)) (cl : ι → Clause n)
    (hcl : ∀ j, cl j ∈ Φ) :
    ∀ (t : DTree n ι) (ρ : Term n), (∀ x, Sat x ρ → ¬ Satisfies x (cl (t.eval x))) →
      ∃ C ⊆ blocker ρ, ∃ d : Deriv Φ C, d.NoWeaken ∧ d.size + 1 ≤ 2 * t.leaves := by
  intro t
  induction t with
  | leaf j =>
    intro ρ h
    have hsub : cl j ⊆ blocker ρ := by
      intro l hl
      rw [mem_blocker]
      by_contra hne
      let x : Fin n → Bool := fun i => if i = l.1 then l.2 else (ρ i).getD false
      have hx : Sat x ρ := by
        intro i b hb
        by_cases hi : i = l.1
        · simp only [x, ite_eq_left hi]
          rw [hi] at hb
          rw [hb] at hne
          cases b <;> cases h2 : l.2 <;> simp_all
        · simp only [x, ite_eq_right hi, hb, Option.getD_some]
      exact h x hx ⟨l, hl, by simp [x]⟩
    exact ⟨cl j, hsub, Deriv.ax (hcl j), trivial, by simp [Deriv.size, DTree.leaves]⟩
  | node i t0 t1 ih0 ih1 =>
    intro ρ h
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        obtain ⟨C, hC, d, hd, hs⟩ := ih0 ρ (fun x hx => by
          have h' := h x hx
          have hxi : x i = false := hx i false hρ
          simpa [DTree.eval, hxi] using h')
        exact ⟨C, hC, d, hd, by simp only [DTree.leaves]; omega⟩
      | true =>
        obtain ⟨C, hC, d, hd, hs⟩ := ih1 ρ (fun x hx => by
          have h' := h x hx
          have hxi : x i = true := hx i true hρ
          simpa [DTree.eval, hxi] using h')
        exact ⟨C, hC, d, hd, by simp only [DTree.leaves]; omega⟩
    | none =>
      have hext : ∀ β x, Sat x (Function.update ρ i (some β)) → Sat x ρ ∧ x i = β := by
        intro β x hx
        refine ⟨fun i' b hb => ?_, ?_⟩
        · have hi : i' ≠ i := by
            intro hi
            rw [hi, hρ] at hb
            cases hb
          apply hx i' b
          rw [Function.update_of_ne hi]
          exact hb
        · exact hx i β (Function.update_self ..)
      obtain ⟨C0, hC0, d0, hd0, hs0⟩ := ih0 (Function.update ρ i (some false)) (fun x hx => by
        obtain ⟨hx', hxi⟩ := hext false x hx
        have h' := h x hx'
        simpa [DTree.eval, hxi] using h')
      obtain ⟨C1, hC1, d1, hd1, hs1⟩ := ih1 (Function.update ρ i (some true)) (fun x hx => by
        obtain ⟨hx', hxi⟩ := hext true x hx
        have h' := h x hx'
        simpa [DTree.eval, hxi] using h')
      by_cases h0 : (i, true) ∈ C0
      · by_cases h1 : (i, false) ∈ C1
        · refine ⟨C0.erase (i, true) ∪ C1.erase (i, false), ?_, Deriv.res i h0 h1 rfl d0 d1,
            ⟨hd0, hd1⟩, by simp only [Deriv.size, DTree.leaves]; omega⟩
          intro l hl
          rcases Finset.mem_union.mp hl with hl | hl
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            exact blocker_update_false hρ (hC0 hl) hne
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            exact blocker_update_true hρ (hC1 hl) hne
        · refine ⟨C1, fun l hl => blocker_update_true hρ (hC1 hl) (fun he => h1 (he ▸ hl)), d1,
            hd1, by simp only [DTree.leaves]; omega⟩
      · refine ⟨C0, fun l hl => blocker_update_false hρ (hC0 hl) (fun he => h0 (he ▸ hl)), d0,
          hd0, by simp only [DTree.leaves]; omega⟩

/-- **Lemma 7 without weakening.**  If the decision tree `t` names, on every total assignment
`x`, a clause `cl (t.eval x) ∈ Φ` falsified by `x`, then `Φ` has a tree-like Resolution
refutation without weakening steps and with at most `2 * t.leaves - 1` nodes. -/
theorem exists_refutation_of_tree_noWeaken {ι : Type} (Φ : Set (Clause n)) (cl : ι → Clause n)
    (hcl : ∀ j, cl j ∈ Φ) (t : DTree n ι) (h : ∀ x, ¬ Satisfies x (cl (t.eval x))) :
    ∃ d : Deriv Φ ∅, d.NoWeaken ∧ d.size + 1 ≤ 2 * t.leaves := by
  obtain ⟨C, hC, d, hd, hs⟩ :=
    exists_deriv_of_tree_noWeaken Φ cl hcl t (fun _ => none) (fun x _ => h x)
  have hempty : blocker (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext l
    simp [mem_blocker]
  rw [hempty, Finset.subset_empty] at hC
  subst hC
  exact ⟨d, hd, hs⟩

/-- **Corollary 3(a) without weakening**: size at most `2 F(m)`. -/
theorem exists_refutation_of_partition_noWeaken {m : ℕ} (cells : Fin m → Term n)
    (h : IsPartition cells) :
    ∃ d : Deriv (Set.range fun j => blocker (cells j)) ∅, d.NoWeaken ∧ (d.size : ℝ) ≤ 2 * F m := by
  obtain ⟨t, ht, hl⟩ := exists_search_tree cells h
  obtain ⟨d, hw, hd⟩ := exists_refutation_of_tree_noWeaken (Set.range fun j => blocker (cells j))
    (fun j => blocker (cells j)) (fun j => ⟨j, rfl⟩) t
    (fun x => not_satisfies_blocker.mpr (ht x))
  refine ⟨d, hw, ?_⟩
  have hd' : (d.size : ℝ) + 1 ≤ 2 * (t.leaves : ℝ) := by exact_mod_cast hd
  linarith

/-- **Corollary 3(b) without weakening**: size at most `2 F(m)`. -/
theorem exists_refutation_of_hitting_noWeaken {m : ℕ} (cl : Fin m → Clause n)
    (h : IsUnsatHitting cl) :
    ∃ d : Deriv (Set.range cl) ∅, d.NoWeaken ∧ (d.size : ℝ) ≤ 2 * F m := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun j => ∃ y, ¬ Satisfies y (cl j))
  have hP : ∀ x, ∃! j, j ∈ S ∧ Sat x (termOf (cl j)) := by
    intro x
    obtain ⟨j, hj, huniq⟩ := h x
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj⟩
    refine ⟨j, ⟨hjS, (sat_termOf_iff ⟨x, hj⟩ x).mpr hj⟩, ?_⟩
    rintro k ⟨hkS, hk⟩
    have hk' := (Finset.mem_filter.mp hkS).2
    exact huniq k ((sat_termOf_iff hk' x).mp hk)
  obtain ⟨t, ht, hl, _, _⟩ := exists_tree_aux S.card (fun j => termOf (cl j)) S Finset.univ rfl hP
    (fun j _ i hi => absurd (Finset.mem_univ i) hi)
  obtain ⟨d, hw, hd⟩ := exists_refutation_of_tree_noWeaken (Set.range cl) cl (fun j => ⟨j, rfl⟩) t
    (fun x => by
      obtain ⟨hS, hsat⟩ := ht x
      exact (sat_termOf_iff (Finset.mem_filter.mp hS).2 x).mp hsat)
  refine ⟨d, hw, ?_⟩
  have hd' : (d.size : ℝ) + 1 ≤ 2 * (t.leaves : ℝ) := by exact_mod_cast hd
  have hcard : S.card ≤ m := by
    have := Finset.card_le_univ S
    simpa using this
  have hF : F S.card ≤ F m := F_mono hcard
  linarith

/-! ### Hitting formulas in the syntactic sense -/

/-- A hitting formula in the sense of [1, Definition 2.1]: every two distinct clauses contain a
pair of contrary literals. -/
def IsHittingFormula {m : ℕ} (cl : Fin m → Clause n) : Prop :=
  ∀ j k, j ≠ k → ∃ i s, (i, s) ∈ cl j ∧ (i, !s) ∈ cl k

/-- An unsatisfiable hitting formula in the syntactic sense satisfies `IsUnsatHitting`. -/
theorem isUnsatHitting_of_hitting {m : ℕ} (cl : Fin m → Clause n) (hh : IsHittingFormula cl)
    (hu : ∀ x : Fin n → Bool, ∃ j, ¬ Satisfies x (cl j)) : IsUnsatHitting cl := by
  intro x
  obtain ⟨j, hj⟩ := hu x
  refine ⟨j, hj, fun k hk => ?_⟩
  by_contra hkj
  obtain ⟨i, s, h1, h2⟩ := hh j k (Ne.symm hkj)
  apply hk
  refine ⟨(i, !s), h2, ?_⟩
  have : x i ≠ s := fun he => hj ⟨(i, s), h1, he⟩
  cases hs : s <;> cases hx : x i <;> simp_all

end SubcubeSearch

#print axioms SubcubeSearch.exists_refutation_of_tree_noWeaken
#print axioms SubcubeSearch.exists_refutation_of_partition_noWeaken
#print axioms SubcubeSearch.exists_refutation_of_hitting_noWeaken
#print axioms SubcubeSearch.isUnsatHitting_of_hitting
