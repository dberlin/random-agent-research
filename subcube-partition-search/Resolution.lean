import Mathlib
import Basic
import Numeric
import Split
import Tree
import Headline

/-!
# Translation to tree-like Resolution

## The notion of Resolution formalized here

* A *literal* over the variables `Fin n` is a pair `(i, s) : Fin n × Bool`; `(i, true)` is the
  positive literal `x_i` and `(i, false)` is the negative literal `¬ x_i`.
* A *clause* is a finite set of literals, read as a disjunction (`Satisfies x C` says that the
  total assignment `x` makes some literal of `C` true).  The empty clause is `∅`.
* `Deriv Φ C` is the type of **tree-like** Resolution derivations of the clause `C` from the
  set of axioms `Φ`.  It is an inductive type of trees, so a derived clause which is used
  twice has to be derived twice.  The rules are
  * `ax`: an axiom `C ∈ Φ`;
  * `weaken`: from `C` derive any `D ⊇ C`;
  * `res`: from `C ∋ x_i` and `D ∋ ¬ x_i` derive `(C \ {x_i}) ∪ (D \ {¬ x_i})`.
* `Deriv.size` is the number of nodes of the derivation tree (axiom leaves, weakenings and
  resolution steps all count one).
* A *refutation* of `Φ` is a derivation of the empty clause, `Deriv Φ ∅`.  Soundness of the
  system is `Deriv.sound`.

## Results

* `exists_refutation_of_tree`: a decision tree with `L` leaves which names, on every input, a
  clause of `Φ` falsified by the input gives a tree-like refutation of `Φ` with at most
  `3 L - 1` nodes (`L` axioms, at most `L` weakenings, `L - 1` resolution steps).
* `exists_refutation_of_partition`: the negations of the cells of a partition of the cube into
  `m` subcubes have a tree-like refutation of size at most `3 * F m`.
* `exists_refutation_of_hitting`: the same for any family of `m` clauses such that every total
  assignment falsifies exactly one of them (an unsatisfiable hitting formula).
-/

namespace SubcubeSearch

variable {n : ℕ}

/-- A literal over the variables `Fin n`: `(i, true)` is `x_i` and `(i, false)` is `¬ x_i`. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- A clause: a finite set of literals, read as a disjunction. -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- The total assignment `x` satisfies the clause `C`. -/
def Satisfies (x : Fin n → Bool) (C : Clause n) : Prop :=
  ∃ l ∈ C, x l.1 = l.2

/-- Tree-like Resolution derivations (with weakening) of a clause from the axioms `Φ`. -/
inductive Deriv (Φ : Set (Clause n)) : Clause n → Type
  /-- An axiom. -/
  | ax {C : Clause n} (h : C ∈ Φ) : Deriv Φ C
  /-- Weakening: from `C` derive a superset `D`. -/
  | weaken {C D : Clause n} (h : C ⊆ D) (d : Deriv Φ C) : Deriv Φ D
  /-- Resolution on the variable `i`: from `C ∋ x_i` and `D ∋ ¬ x_i` derive
  `E = (C \ {x_i}) ∪ (D \ {¬ x_i})`. -/
  | res {C D E : Clause n} (i : Fin n) (hC : (i, true) ∈ C) (hD : (i, false) ∈ D)
      (hE : E = C.erase (i, true) ∪ D.erase (i, false))
      (d₁ : Deriv Φ C) (d₂ : Deriv Φ D) : Deriv Φ E

namespace Deriv

/-- The number of nodes of a derivation tree. -/
def size {Φ : Set (Clause n)} : {C : Clause n} → Deriv Φ C → ℕ
  | _, ax _ => 1
  | _, weaken _ d => d.size + 1
  | _, res _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1

/-- Soundness: an assignment satisfying all axioms satisfies every derived clause. -/
theorem sound {Φ : Set (Clause n)} {C : Clause n} (d : Deriv Φ C) (x : Fin n → Bool)
    (hx : ∀ D ∈ Φ, Satisfies x D) : Satisfies x C := by
  induction d with
  | ax h => exact hx _ h
  | weaken h d ih =>
    obtain ⟨l, hl, hlx⟩ := ih
    exact ⟨l, h hl, hlx⟩
  | res i hC hD hE d₁ d₂ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁, hx₁⟩ := ih₁
    obtain ⟨l₂, hl₂, hx₂⟩ := ih₂
    rw [hE]
    by_cases h1 : l₁ = (i, true)
    · by_cases h2 : l₂ = (i, false)
      · rw [h1] at hx₁
        rw [h2] at hx₂
        simp only at hx₁ hx₂
        rw [hx₁] at hx₂
        cases hx₂
      · exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, hl₂⟩), hx₂⟩
    · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1, hl₁⟩), hx₁⟩

/-- In particular a refutable set of axioms is unsatisfiable. -/
theorem unsat_of_refutation {Φ : Set (Clause n)} (d : Deriv Φ ∅) (x : Fin n → Bool) :
    ∃ D ∈ Φ, ¬ Satisfies x D := by
  by_contra h
  push Not at h
  obtain ⟨l, hl, _⟩ := d.sound x h
  simp at hl

end Deriv

/-- The clause falsified exactly by the points of the subcube `T` (the negation of `T`). -/
def blocker (T : Term n) : Clause n :=
  Finset.univ.filter (fun l : Lit n => T l.1 = some (!l.2))

theorem mem_blocker {T : Term n} {l : Lit n} : l ∈ blocker T ↔ T l.1 = some (!l.2) := by
  simp [blocker]

theorem not_satisfies_blocker {T : Term n} {x : Fin n → Bool} :
    ¬ Satisfies x (blocker T) ↔ Sat x T := by
  unfold Satisfies Sat
  constructor
  · intro h i b hb
    by_contra hne
    apply h
    refine ⟨(i, !b), mem_blocker.mpr (by simpa using hb), ?_⟩
    cases hx : x i <;> cases b <;> simp_all
  · rintro h ⟨l, hl, hlx⟩
    have h' := h l.1 _ (mem_blocker.mp hl)
    rw [hlx] at h'
    simp at h'

/-- The generalized translation: below a path `ρ` of the tree one derives the blocker of `ρ`. -/
theorem exists_deriv_of_tree {ι : Type} (Φ : Set (Clause n)) (cl : ι → Clause n)
    (hcl : ∀ j, cl j ∈ Φ) :
    ∀ (t : DTree n ι) (ρ : Term n), (∀ x, Sat x ρ → ¬ Satisfies x (cl (t.eval x))) →
      ∃ d : Deriv Φ (blocker ρ), d.size + 1 ≤ 3 * t.leaves := by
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
    exact ⟨Deriv.weaken hsub (Deriv.ax (hcl j)), by simp [Deriv.size, DTree.leaves]⟩
  | node i t0 t1 ih0 ih1 =>
    intro ρ h
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        obtain ⟨d, hd⟩ := ih0 ρ (fun x hx => by
          have h' := h x hx
          have hxi : x i = false := hx i false hρ
          simpa [DTree.eval, hxi] using h')
        exact ⟨d, by simp only [DTree.leaves]; omega⟩
      | true =>
        obtain ⟨d, hd⟩ := ih1 ρ (fun x hx => by
          have h' := h x hx
          have hxi : x i = true := hx i true hρ
          simpa [DTree.eval, hxi] using h')
        exact ⟨d, by simp only [DTree.leaves]; omega⟩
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
      obtain ⟨d0, hd0⟩ := ih0 (Function.update ρ i (some false)) (fun x hx => by
        obtain ⟨hx', hxi⟩ := hext false x hx
        have h' := h x hx'
        simpa [DTree.eval, hxi] using h')
      obtain ⟨d1, hd1⟩ := ih1 (Function.update ρ i (some true)) (fun x hx => by
        obtain ⟨hx', hxi⟩ := hext true x hx
        have h' := h x hx'
        simpa [DTree.eval, hxi] using h')
      have hC : (i, true) ∈ blocker (Function.update ρ i (some false)) := by
        rw [mem_blocker]
        simp
      have hD : (i, false) ∈ blocker (Function.update ρ i (some true)) := by
        rw [mem_blocker]
        simp
      have hE : blocker ρ = (blocker (Function.update ρ i (some false))).erase (i, true) ∪
          (blocker (Function.update ρ i (some true))).erase (i, false) := by
        ext ⟨i', s⟩
        simp only [Finset.mem_union, Finset.mem_erase, mem_blocker, Prod.mk.injEq, ne_eq, not_and]
        by_cases hi : i' = i
        · rw [hi]
          cases s <;> simp [hρ]
        · simp [hi]
      exact ⟨Deriv.res i hC hD hE d0 d1, by simp only [Deriv.size, DTree.leaves]; omega⟩

/-- **From a search tree to a tree-like refutation.**  If the decision tree `t` names, on every
total assignment `x`, a clause `cl (t.eval x) ∈ Φ` falsified by `x`, then `Φ` has a tree-like
Resolution refutation with at most `3 * t.leaves - 1` nodes. -/
theorem exists_refutation_of_tree {ι : Type} (Φ : Set (Clause n)) (cl : ι → Clause n)
    (hcl : ∀ j, cl j ∈ Φ) (t : DTree n ι) (h : ∀ x, ¬ Satisfies x (cl (t.eval x))) :
    ∃ d : Deriv Φ ∅, d.size + 1 ≤ 3 * t.leaves := by
  have key := exists_deriv_of_tree Φ cl hcl t (fun _ => none) (fun x _ => h x)
  have hempty : blocker (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext l
    simp [mem_blocker]
  rw [hempty] at key
  exact key

/-- **Partitions.**  The negations of the cells of a partition of the cube into `m` subcubes
have a tree-like Resolution refutation of size at most `3 * F m`. -/
theorem exists_refutation_of_partition {m : ℕ} (cells : Fin m → Term n)
    (h : IsPartition cells) :
    ∃ d : Deriv (Set.range fun j => blocker (cells j)) ∅, (d.size : ℝ) ≤ 3 * F m := by
  obtain ⟨t, ht, hl⟩ := exists_search_tree cells h
  obtain ⟨d, hd⟩ := exists_refutation_of_tree (Set.range fun j => blocker (cells j))
    (fun j => blocker (cells j)) (fun j => ⟨j, rfl⟩) t
    (fun x => not_satisfies_blocker.mpr (ht x))
  refine ⟨d, ?_⟩
  have hd' : (d.size : ℝ) + 1 ≤ 3 * (t.leaves : ℝ) := by exact_mod_cast hd
  linarith

/-! ### Hitting formulas given by clauses -/

/-- `cl` is an unsatisfiable hitting formula: every total assignment falsifies exactly one of
the clauses. -/
def IsUnsatHitting {m : ℕ} (cl : Fin m → Clause n) : Prop :=
  ∀ x : Fin n → Bool, ∃! j, ¬ Satisfies x (cl j)

/-- The partial assignment falsifying a clause (meaningful for non-tautological clauses). -/
def termOf (C : Clause n) : Term n := fun i =>
  if (i, true) ∈ C then some false else if (i, false) ∈ C then some true else none

theorem sat_termOf_iff {C : Clause n} (hC : ∃ y, ¬ Satisfies y C) (x : Fin n → Bool) :
    Sat x (termOf C) ↔ ¬ Satisfies x C := by
  obtain ⟨y, hy⟩ := hC
  have hnt : ∀ i, (i, true) ∈ C → (i, false) ∈ C → False := by
    intro i h1 h2
    apply hy
    cases hyi : y i
    · exact ⟨(i, false), h2, hyi⟩
    · exact ⟨(i, true), h1, hyi⟩
  have hb : blocker (termOf C) = C := by
    ext ⟨i, s⟩
    rw [mem_blocker]
    unfold termOf
    cases s
    · by_cases h1 : (i, true) ∈ C
      · have h2 : (i, false) ∉ C := fun h2 => hnt i h1 h2
        simp [h1, h2]
      · by_cases h2 : (i, false) ∈ C <;> simp [h1, h2]
    · by_cases h1 : (i, true) ∈ C
      · simp [h1]
      · by_cases h2 : (i, false) ∈ C <;> simp [h1, h2]
  rw [← not_satisfies_blocker, hb]

theorem F_mono : Monotone F := by
  apply monotone_nat_of_le_succ
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [F_one]
    simp [F]
  · rw [F_succ k hk]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
      apply Real.one_le_rpow
      · exact_mod_cast (by omega : 1 ≤ k + 1)
      · push_cast
        have : (0 : ℝ) < k := by exact_mod_cast hk
        apply div_nonneg zero_le_one
        linarith
    have := F_pos k
    nlinarith

/-- **Hitting formulas.**  An unsatisfiable hitting formula with `m` clauses has a tree-like
Resolution refutation of size at most `3 * F m`. -/
theorem exists_refutation_of_hitting {m : ℕ} (cl : Fin m → Clause n) (h : IsUnsatHitting cl) :
    ∃ d : Deriv (Set.range cl) ∅, (d.size : ℝ) ≤ 3 * F m := by
  classical
  -- the falsifiable clauses give a partition of the cube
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
  obtain ⟨d, hd⟩ := exists_refutation_of_tree (Set.range cl) cl (fun j => ⟨j, rfl⟩) t
    (fun x => by
      obtain ⟨hS, hsat⟩ := ht x
      exact (sat_termOf_iff (Finset.mem_filter.mp hS).2 x).mp hsat)
  refine ⟨d, ?_⟩
  have hd' : (d.size : ℝ) + 1 ≤ 3 * (t.leaves : ℝ) := by exact_mod_cast hd
  have hcard : S.card ≤ m := by
    have := Finset.card_le_univ S
    simpa using this
  have hF : F S.card ≤ F m := F_mono hcard
  linarith

end SubcubeSearch

#print axioms SubcubeSearch.exists_refutation_of_tree
#print axioms SubcubeSearch.exists_refutation_of_partition
#print axioms SubcubeSearch.exists_refutation_of_hitting
#print axioms SubcubeSearch.Deriv.sound
