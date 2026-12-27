module

public import FilteredWords.EstDefs

@[expose] public section

/-! # Tree lemmas for note §4

Reachability and scopes, gates of valid trees, the subparse `subAt`, and replacement of the subtree
at a gate (`repl`) with its linear context map (`ctxMap`). -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)

@[simp] theorem gate_leaf (π : Pc) : P.gate (.leaf π) = P.owner π := rfl
@[simp] theorem gate_un (π : Pc) (t : Tree Pc) : P.gate (.un π t) = P.owner π := rfl
@[simp] theorem gate_bin (π : Pc) (t₁ t₂ : Tree Pc) : P.gate (.bin π t₁ t₂) = P.owner π := rfl

section Reach

variable [DecidableEq Pos] {P}

theorem edge_scope (hP : P.WF) {g c : G} (h : P.Edge g c) : P.scope c ⊆ P.scope g := by
  obtain ⟨π, rfl, h | h⟩ := h
  · obtain ⟨h1, rfl⟩ := h
    rcases Nat.lt_or_ge (P.arity π) 2 with h2 | h2
    · rw [hP.un_scope π (by omega)]
    · rw [← hP.bin_union π (by have := hP.arity_le π; omega)]
      exact subset_union_left
  · obtain ⟨h1, rfl⟩ := h
    rw [← hP.bin_union π h1]
    exact subset_union_right

theorem edge_rank (hP : P.WF) {g c : G} (h : P.Edge g c) : P.rank c < P.rank g := by
  obtain ⟨π, rfl, h | h⟩ := h
  · obtain ⟨h1, rfl⟩ := h; exact hP.rank1 π h1
  · obtain ⟨h1, rfl⟩ := h; exact hP.rank2 π h1

theorem reach_scope (hP : P.WF) {g c : G} (h : P.Reach g c) : P.scope c ⊆ P.scope g := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (edge_scope hP e).trans ih

theorem reach_rank (hP : P.WF) {g c : G} (h : P.Reach g c) : P.rank c ≤ P.rank g := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (edge_rank hP e).le.trans ih

theorem transGen_rank (hP : P.WF) {g c : G} (h : Relation.TransGen P.Edge g c) :
    P.rank c < P.rank g := by
  induction h with
  | single e => exact edge_rank hP e
  | tail _ e ih => exact (edge_rank hP e).trans ih

theorem transGen_scope (hP : P.WF) {g c : G} (h : Relation.TransGen P.Edge g c) :
    P.scope c ⊆ P.scope g :=
  reach_scope hP h.to_reflTransGen

theorem scope_inter_nonempty (hP : P.WF) {g c : G} (h : P.Reach g c) :
    (P.scope g ∩ P.scope c).Nonempty := by
  obtain ⟨i, hi⟩ := hP.scope_ne c
  exact ⟨i, mem_inter.2 ⟨reach_scope hP h hi, hi⟩⟩

theorem not_disjoint_of_reach (hP : P.WF) {g c : G} (h : P.Reach g c) :
    ¬ Disjoint (P.scope g) (P.scope c) := by
  intro hd
  obtain ⟨i, hi⟩ := scope_inter_nonempty hP h
  exact (disjoint_left.1 hd (mem_inter.1 hi).1) (mem_inter.1 hi).2

theorem reach_iff_eq_or_transGen {g c : G} :
    P.Reach g c ↔ g = c ∨ Relation.TransGen P.Edge g c := by
  unfold Reach
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

end Reach

section Trees

variable [DecidableEq G] {P}

@[simp] theorem gates_leaf (π : Pc) : P.gates (.leaf π) = {P.owner π} := rfl
@[simp] theorem gates_un (π : Pc) (t : Tree Pc) :
    P.gates (.un π t) = insert (P.owner π) (P.gates t) := rfl
@[simp] theorem gates_bin (π : Pc) (t₁ t₂ : Tree Pc) :
    P.gates (.bin π t₁ t₂) = insert (P.owner π) (P.gates t₁ ∪ P.gates t₂) := rfl

theorem gate_mem_gates (t : Tree Pc) : P.gate t ∈ P.gates t := by
  cases t <;> simp

variable [DecidableEq Pos]

/-- Every gate of a valid tree is reachable from the tree's gate. -/
theorem gates_reach {t : Tree Pc} (ht : P.Valid t) : ∀ g ∈ P.gates t, P.Reach (P.gate t) g := by
  induction t with
  | leaf π =>
    intro g hg
    simp only [gates_leaf, mem_singleton] at hg
    subst hg; exact Relation.ReflTransGen.refl
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    intro g hg
    simp only [gates_un, mem_insert] at hg
    rcases hg with rfl | hg
    · exact Relation.ReflTransGen.refl
    · have e : P.Edge (P.owner π) (P.gate t) := ⟨π, rfl, Or.inl ⟨by omega, h2.symm⟩⟩
      exact Relation.ReflTransGen.head e (ih h3 g hg)
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    intro g hg
    simp only [gates_bin, mem_insert, mem_union] at hg
    rcases hg with rfl | hg | hg
    · exact Relation.ReflTransGen.refl
    · have e : P.Edge (P.owner π) (P.gate t₁) := ⟨π, rfl, Or.inl ⟨by omega, h2.symm⟩⟩
      exact Relation.ReflTransGen.head e (ih₁ h4 g hg)
    · have e : P.Edge (P.owner π) (P.gate t₂) := ⟨π, rfl, Or.inr ⟨h1, h3.symm⟩⟩
      exact Relation.ReflTransGen.head e (ih₂ h5 g hg)

theorem gates_scope (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t) :
    P.scope g ⊆ P.scope (P.gate t) :=
  reach_scope hP (gates_reach ht g hg)

theorem gates_rank (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t) :
    P.rank g ≤ P.rank (P.gate t) :=
  reach_rank hP (gates_reach ht g hg)

/-- The top gate does not occur in the subtrees of a unary node. -/
theorem owner_not_mem_un (hP : P.WF) {π : Pc} {t : Tree Pc} (ht : P.Valid (.un π t)) :
    P.owner π ∉ P.gates t := by
  obtain ⟨h1, h2, h3⟩ := ht
  intro hm
  have := gates_rank hP h3 hm
  rw [h2] at this
  have := hP.rank1 π (by omega)
  omega

theorem owner_not_mem_bin₁ (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (ht : P.Valid (.bin π t₁ t₂)) :
    P.owner π ∉ P.gates t₁ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  intro hm
  have := gates_rank hP h4 hm
  rw [h2] at this
  have := hP.rank1 π (by omega)
  omega

theorem owner_not_mem_bin₂ (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (ht : P.Valid (.bin π t₁ t₂)) :
    P.owner π ∉ P.gates t₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  intro hm
  have := gates_rank hP h5 hm
  rw [h3] at this
  have := hP.rank2 π h1
  omega

theorem gates_disjoint_bin (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (ht : P.Valid (.bin π t₁ t₂)) :
    Disjoint (P.gates t₁) (P.gates t₂) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  rw [disjoint_left]
  intro g hg1 hg2
  have s1 := gates_scope hP h4 hg1
  have s2 := gates_scope hP h5 hg2
  rw [h2] at s1; rw [h3] at s2
  obtain ⟨i, hi⟩ := hP.scope_ne g
  exact disjoint_left.1 (hP.bin_disj π h1) (s1 hi) (s2 hi)

/-- Domain of the word of a valid tree: exactly the scope of its gate. -/
theorem word_eq_none_iff (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) (i : Pos) :
    P.word t i = none ↔ i ∉ P.scope (P.gate t) := by
  induction t with
  | leaf π =>
    have := hP.leaf_dom π ht i
    simp only [word, gate_leaf]
    rw [← this, Option.not_isSome_iff_eq_none]
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [word, gate_un]
    rw [ih h3, h2, hP.un_scope π h1]
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    simp only [word, gate_bin, Option.or_eq_none_iff]
    rw [ih₁ h4, ih₂ h5, h2, h3, ← hP.bin_union π h1, mem_union, not_or]

theorem word_eq_none_of_not_mem (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {i : Pos}
    (hi : i ∉ P.scope (P.gate t)) : P.word t i = none :=
  (word_eq_none_iff hP ht i).2 hi

/-! ### The subparse at a gate -/

theorem subAt_un (π : Pc) (t : Tree Pc) (g : G) :
    P.subAt (.un π t) g = if P.owner π = g then .un π t else P.subAt t g := rfl

theorem subAt_bin (π : Pc) (t₁ t₂ : Tree Pc) (g : G) :
    P.subAt (.bin π t₁ t₂) g = if P.owner π = g then .bin π t₁ t₂ else
      if g ∈ P.gates t₁ then P.subAt t₁ g else P.subAt t₂ g := rfl

theorem subAt_self (t : Tree Pc) : P.subAt t (P.gate t) = t := by
  cases t <;> simp [subAt]

theorem subAt_valid {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t) :
    P.Valid (P.subAt t g) ∧ P.gate (P.subAt t g) = g := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg
    subst hg; exact ⟨ht, rfl⟩
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    rw [subAt_un]
    by_cases ho : P.owner π = g
    · simp only [ho, ite_true]; exact ⟨⟨h1, h2, h3⟩, ho⟩
    · simp only [ho, ite_false]
      simp only [gates_un, mem_insert] at hg
      exact ih h3 (hg.resolve_left (Ne.symm ho))
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    rw [subAt_bin]
    by_cases ho : P.owner π = g
    · simp only [ho, ite_true]; exact ⟨⟨h1, h2, h3, h4, h5⟩, ho⟩
    · simp only [ho, ite_false]
      simp only [gates_bin, mem_insert, mem_union] at hg
      by_cases hg1 : g ∈ P.gates t₁
      · simp only [hg1, ite_true]; exact ih₁ h4 hg1
      · simp only [hg1, ite_false]
        exact ih₂ h5 ((hg.resolve_left (Ne.symm ho)).resolve_left hg1)

/-! ### Replacement of the subtree at a gate -/

/-- Replace the subtree at gate `g` (first occurrence, as in `subAt`) by `s`. -/
def repl (t : Tree Pc) (g : G) (s : Tree Pc) : Tree Pc :=
  match t with
  | .leaf π => if P.owner π = g then s else .leaf π
  | .un π t₁ => if P.owner π = g then s else .un π (repl t₁ g s)
  | .bin π t₁ t₂ => if P.owner π = g then s else
      if g ∈ P.gates t₁ then .bin π (repl t₁ g s) t₂ else .bin π t₁ (repl t₂ g s)

/-- The linear context map of the hole at gate `g`. -/
def ctxMap (t : Tree Pc) (g : G) : V →ₗ[F] V :=
  match t with
  | .leaf _ => LinearMap.id
  | .un π t₁ => if P.owner π = g then LinearMap.id else P.unMap π ∘ₗ ctxMap t₁ g
  | .bin π t₁ t₂ => if P.owner π = g then LinearMap.id else
      if g ∈ P.gates t₁ then (P.binMap π).flip (P.vec t₂) ∘ₗ ctxMap t₁ g
      else P.binMap π (P.vec t₁) ∘ₗ ctxMap t₂ g

theorem vec_repl {t : Tree Pc} {g : G} (hg : g ∈ P.gates t) (s : Tree Pc) :
    P.vec (P.repl t g s) = P.ctxMap t g (P.vec s) := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg
    subst hg; simp [repl, ctxMap]
  | un π t ih =>
    by_cases ho : P.owner π = g
    · simp [repl, ctxMap, ho]
    · simp only [gates_un, mem_insert] at hg
      simp [repl, ctxMap, ho, vec, ih (hg.resolve_left (Ne.symm ho))]
  | bin π t₁ t₂ ih₁ ih₂ =>
    by_cases ho : P.owner π = g
    · simp [repl, ctxMap, ho]
    · simp only [gates_bin, mem_insert, mem_union] at hg
      by_cases hg1 : g ∈ P.gates t₁
      · simp [repl, ctxMap, ho, hg1, vec, ih₁ hg1]
      · simp [repl, ctxMap, ho, hg1, vec,
          ih₂ ((hg.resolve_left (Ne.symm ho)).resolve_left hg1)]

theorem repl_subAt {t : Tree Pc} {g : G} (hg : g ∈ P.gates t) :
    P.repl t g (P.subAt t g) = t := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg
    subst hg; simp [repl, subAt]
  | un π t ih =>
    by_cases ho : P.owner π = g
    · simp [repl, subAt, ho]
    · simp only [gates_un, mem_insert] at hg
      simp [repl, subAt, ho, ih (hg.resolve_left (Ne.symm ho))]
  | bin π t₁ t₂ ih₁ ih₂ =>
    by_cases ho : P.owner π = g
    · simp [repl, subAt, ho]
    · simp only [gates_bin, mem_insert, mem_union] at hg
      by_cases hg1 : g ∈ P.gates t₁
      · simp [repl, subAt, ho, hg1, ih₁ hg1]
      · simp [repl, subAt, ho, hg1, ih₂ ((hg.resolve_left (Ne.symm ho)).resolve_left hg1)]

theorem gates_repl_subset (t : Tree Pc) (g : G) (s : Tree Pc) :
    P.gates (P.repl t g s) ⊆ P.gates t ∪ P.gates s := by
  induction t with
  | leaf π =>
    by_cases ho : P.owner π = g
    · simp [repl, ho]
    · simp [repl, ho]
  | un π t ih =>
    by_cases ho : P.owner π = g
    · simp only [repl, ho, ite_true]; exact subset_union_right
    · simp only [repl, ho, ite_false, gates_un]
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := ih hx; simp only [mem_union] at this ⊢; rcases this with h | h <;> simp [h]
  | bin π t₁ t₂ ih₁ ih₂ =>
    by_cases ho : P.owner π = g
    · simp only [repl, ho, ite_true]; exact subset_union_right
    · by_cases hg1 : g ∈ P.gates t₁
      · simp only [repl, ho, hg1, ite_true, ite_false, gates_bin]
        intro x hx
        simp only [mem_insert, mem_union] at hx
        rcases hx with rfl | hx | hx
        · simp
        · have := ih₁ hx; simp only [mem_union] at this ⊢; rcases this with h | h <;> simp [h]
        · simp [hx]
      · simp only [repl, ho, hg1, ite_false, gates_bin]
        intro x hx
        simp only [mem_insert, mem_union] at hx
        rcases hx with rfl | hx | hx
        · simp
        · simp [hx]
        · have := ih₂ hx; simp only [mem_union] at this ⊢; rcases this with h | h <;> simp [h]

theorem repl_valid {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t) {s : Tree Pc}
    (hs : P.Valid s) (hsg : P.gate s = g) :
    P.Valid (P.repl t g s) ∧ P.gate (P.repl t g s) = P.gate t := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg
    subst hg; simp [repl, hs, hsg]
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    by_cases ho : P.owner π = g
    · simp only [repl, ho, ite_true, gate_un]; exact ⟨hs, hsg⟩
    · simp only [gates_un, mem_insert] at hg
      obtain ⟨v, e⟩ := ih h3 (hg.resolve_left (Ne.symm ho))
      simp only [repl, ho, ite_false, gate_un]
      exact ⟨⟨h1, e.trans h2, v⟩, trivial⟩
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    by_cases ho : P.owner π = g
    · simp only [repl, ho, ite_true, gate_bin]; exact ⟨hs, hsg⟩
    · simp only [gates_bin, mem_insert, mem_union] at hg
      by_cases hg1 : g ∈ P.gates t₁
      · obtain ⟨v, e⟩ := ih₁ h4 hg1
        simp only [repl, ho, hg1, ite_true, ite_false, gate_bin]
        exact ⟨⟨h1, e.trans h2, h3, v, h5⟩, trivial⟩
      · obtain ⟨v, e⟩ := ih₂ h5 ((hg.resolve_left (Ne.symm ho)).resolve_left hg1)
        simp only [repl, ho, hg1, ite_false, gate_bin]
        exact ⟨⟨h1, h2, e.trans h3, h4, v⟩, trivial⟩

/-- The word after replacement: the new subtree's word on the hole's scope, the old word elsewhere. -/
theorem word_repl (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t)
    {s : Tree Pc} (hs : P.Valid s) (hsg : P.gate s = g) (i : Pos) :
    P.word (P.repl t g s) i = if i ∈ P.scope g then P.word s i else P.word t i := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg
    subst hg
    simp only [repl, ite_true]
    by_cases hi : i ∈ P.scope (P.owner π)
    · simp [hi]
    · simp only [hi, ite_false]
      rw [word_eq_none_of_not_mem hP hs (by rw [hsg]; exact hi),
        word_eq_none_of_not_mem hP (t := .leaf π) ht hi]
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    by_cases ho : P.owner π = g
    · subst ho
      simp only [repl, ite_true]
      by_cases hi : i ∈ P.scope (P.owner π)
      · simp [hi]
      · simp only [hi, ite_false]
        rw [word_eq_none_of_not_mem hP hs (by rw [hsg]; exact hi),
          word_eq_none_of_not_mem hP (t := .un π t) ⟨h1, h2, h3⟩ hi]
    · simp only [gates_un, mem_insert] at hg
      simp only [repl, ho, ite_false, word]
      exact ih h3 (hg.resolve_left (Ne.symm ho))
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    by_cases ho : P.owner π = g
    · subst ho
      simp only [repl, ite_true]
      by_cases hi : i ∈ P.scope (P.owner π)
      · simp [hi]
      · simp only [hi, ite_false]
        rw [word_eq_none_of_not_mem hP hs (by rw [hsg]; exact hi),
          word_eq_none_of_not_mem hP (t := .bin π t₁ t₂) ⟨h1, h2, h3, h4, h5⟩ hi]
    · simp only [gates_bin, mem_insert, mem_union] at hg
      by_cases hg1 : g ∈ P.gates t₁
      · simp only [repl, ho, hg1, ite_true, ite_false, word]
        rw [ih₁ h4 hg1]
        by_cases hi : i ∈ P.scope g
        · have hi2 : i ∉ P.scope (P.gate t₂) := by
            rw [h3]; intro hi2
            exact disjoint_left.1 (hP.bin_disj π h1) (h2 ▸ gates_scope hP h4 hg1 hi) hi2
          simp [hi, word_eq_none_of_not_mem hP h5 hi2]
        · simp [hi]
      · have hg2 := (hg.resolve_left (Ne.symm ho)).resolve_left hg1
        simp only [repl, ho, hg1, ite_false, word]
        rw [ih₂ h5 hg2]
        by_cases hi : i ∈ P.scope g
        · have hi1 : i ∉ P.scope (P.gate t₁) := by
            rw [h2]; intro hi1
            exact disjoint_left.1 (hP.bin_disj π h1) hi1 (h3 ▸ gates_scope hP h5 hg2 hi)
          simp [hi, word_eq_none_of_not_mem hP h4 hi1]
        · simp [hi]

theorem word_subAt (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g : G} (hg : g ∈ P.gates t)
    {i : Pos} (hi : i ∈ P.scope g) : P.word (P.subAt t g) i = P.word t i := by
  obtain ⟨v, e⟩ := subAt_valid ht hg
  have := word_repl hP ht hg v e i
  rw [repl_subAt hg] at this
  simpa [hi] using this.symm

/-- Replacement at `g` does not disturb a gate `g'` with disjoint scope. -/
theorem subAt_repl_of_disjoint (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g g' : G}
    (hg : g ∈ P.gates t) (hg' : g' ∈ P.gates t) (hd : Disjoint (P.scope g) (P.scope g'))
    {s : Tree Pc} (hs : P.Valid s) (hsg : P.gate s = g) :
    g' ∈ P.gates (P.repl t g s) ∧ P.subAt (P.repl t g s) g' = P.subAt t g' := by
  -- gates of `s` have scope inside `scope g`, hence differ from `g'`
  have hns : ∀ {x : G}, x ∈ P.gates s → x ≠ g' := by
    intro x hx hx'
    subst hx'
    have := gates_scope hP hs hx
    rw [hsg] at this
    obtain ⟨i, hi⟩ := hP.scope_ne x
    exact disjoint_left.1 hd (this hi) hi
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg hg'
    subst hg; subst hg'
    obtain ⟨i, hi⟩ := hP.scope_ne (P.owner π)
    exact absurd hd (by rw [disjoint_self]; exact (nonempty_iff_ne_empty.1 ⟨i, hi⟩))
  | un π t ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    have hog : P.owner π ≠ g := by
      intro ho; subst ho
      exact not_disjoint_of_reach hP (gates_reach (t := .un π t) ⟨h1, h2, h3⟩ g' hg') hd
    have hog' : P.owner π ≠ g' := by
      intro ho; subst ho
      exact not_disjoint_of_reach hP (gates_reach (t := .un π t) ⟨h1, h2, h3⟩ g hg) hd.symm
    simp only [gates_un, mem_insert] at hg hg'
    obtain ⟨m, e⟩ := ih h3 (hg.resolve_left (Ne.symm hog)) (hg'.resolve_left (Ne.symm hog'))
    simp only [repl, hog, ite_false, gates_un, mem_insert, subAt_un, hog', e]
    exact ⟨Or.inr m, trivial⟩
  | bin π t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    have ht : P.Valid (.bin π t₁ t₂) := ⟨h1, h2, h3, h4, h5⟩
    have hog : P.owner π ≠ g := by
      intro ho; subst ho
      exact not_disjoint_of_reach hP (gates_reach ht g' hg') hd
    have hog' : P.owner π ≠ g' := by
      intro ho; subst ho
      exact not_disjoint_of_reach hP (gates_reach ht g hg) hd.symm
    simp only [gates_bin, mem_insert, mem_union] at hg hg'
    have hg := hg.resolve_left (Ne.symm hog)
    have hg' := hg'.resolve_left (Ne.symm hog')
    by_cases hg1 : g ∈ P.gates t₁
    · simp only [repl, hog, hg1, ite_true, ite_false, gates_bin, mem_insert, mem_union,
        subAt_bin, hog']
      by_cases hg'1 : g' ∈ P.gates t₁
      · obtain ⟨m, e⟩ := ih₁ h4 hg1 hg'1
        simp [m, e, hg'1]
      · have hm : g' ∉ P.gates (P.repl t₁ g s) := by
          intro hm
          rcases mem_union.1 (gates_repl_subset t₁ g s hm) with h | h
          · exact hg'1 h
          · exact hns h rfl
        simp [hm, hg'1, hg'.resolve_left hg'1]
    · have hg2 := hg.resolve_left hg1
      simp only [repl, hog, hg1, ite_false, gates_bin, mem_insert, mem_union, subAt_bin, hog']
      by_cases hg'1 : g' ∈ P.gates t₁
      · simp [hg'1]
      · obtain ⟨m, e⟩ := ih₂ h5 hg2 (hg'.resolve_left hg'1)
        simp [m, e, hg'1]

/-- Two gates of a valid tree with intersecting scopes are comparable by reachability. -/
theorem reach_of_not_disjoint (hP : P.WF) {t : Tree Pc} (ht : P.Valid t) {g g' : G}
    (hg : g ∈ P.gates t) (hg' : g' ∈ P.gates t) (hd : ¬ Disjoint (P.scope g) (P.scope g')) :
    P.Reach g g' ∨ P.Reach g' g := by
  induction t with
  | leaf π =>
    simp only [gates_leaf, mem_singleton] at hg hg'
    subst hg; subst hg'
    exact Or.inl Relation.ReflTransGen.refl
  | un π t ih =>
    have ht' := ht
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [gates_un, mem_insert] at hg hg'
    rcases hg with rfl | hg
    · exact Or.inl (gates_reach ht' g' (by simp [hg']))
    rcases hg' with rfl | hg'
    · exact Or.inr (gates_reach ht' g (by simp [hg]))
    exact ih h3 hg hg'
  | bin π t₁ t₂ ih₁ ih₂ =>
    have ht' := ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    simp only [gates_bin, mem_insert, mem_union] at hg hg'
    rcases hg with rfl | hg
    · exact Or.inl (gates_reach ht' g' (by simp [hg']))
    rcases hg' with rfl | hg'
    · exact Or.inr (gates_reach ht' g (by simp [hg]))
    have hdisj := hP.bin_disj π h1
    rw [← h2, ← h3] at hdisj
    rcases hg with hg | hg <;> rcases hg' with hg' | hg'
    · exact ih₁ h4 hg hg'
    · exact absurd ((hdisj.mono (gates_scope hP h4 hg) (gates_scope hP h5 hg'))) hd
    · exact absurd ((hdisj.mono (gates_scope hP h4 hg') (gates_scope hP h5 hg)).symm) hd
    · exact ih₂ h5 hg hg'

end Trees

end Program

end FilteredWords
