module

public import FilteredWords.EstDefs

@[expose] public section

/-! # Tree facts for the estimator analysis (note §§1–3)

Basic facts about valid parses: the word of a parse at `g` is defined exactly on the scope of `g`;
reachability lowers rank and shrinks scopes; the two children of a binary piece reach disjoint gate
sets; a gate occurs at most once in a parse; the subparse `subAt τ g` at a gate of `τ` is a valid
parse at `g` whose children are again the subparses of `τ` at their gates; position weights multiply
over the two halves of a product; and the flows of the parses of a word sum to one
(`Program.flow_sum`). Auxiliary lemma names carry the prefix `pl_`. -/

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)

section Basic

lemma pl_gate_leaf (π : Pc) : P.gate (.leaf π) = P.owner π := rfl
lemma pl_gate_un (π : Pc) (t : Tree Pc) : P.gate (.un π t) = P.owner π := rfl
lemma pl_gate_bin (π : Pc) (t₁ t₂ : Tree Pc) : P.gate (.bin π t₁ t₂) = P.owner π := rfl

lemma pl_word_leaf (π : Pc) : P.word (.leaf π) = P.leafWord π := rfl
lemma pl_word_un (π : Pc) (t : Tree Pc) : P.word (.un π t) = P.word t := rfl
lemma pl_word_bin (π : Pc) (t₁ t₂ : Tree Pc) :
    P.word (.bin π t₁ t₂) = fun i => (P.word t₁ i).or (P.word t₂ i) := rfl

lemma pl_vec_leaf (π : Pc) : P.vec (.leaf π) = P.leafVec π := rfl
lemma pl_vec_un (π : Pc) (t : Tree Pc) : P.vec (.un π t) = P.unMap π (P.vec t) := rfl
lemma pl_vec_bin (π : Pc) (t₁ t₂ : Tree Pc) :
    P.vec (.bin π t₁ t₂) = P.binMap π (P.vec t₁) (P.vec t₂) := rfl

lemma pl_valid_un {π : Pc} {t : Tree Pc} :
    P.Valid (.un π t) ↔ P.arity π = 1 ∧ P.gate t = P.child1 π ∧ P.Valid t := Iff.rfl
lemma pl_valid_bin {π : Pc} {t₁ t₂ : Tree Pc} :
    P.Valid (.bin π t₁ t₂) ↔ P.arity π = 2 ∧ P.gate t₁ = P.child1 π ∧ P.gate t₂ = P.child2 π ∧
      P.Valid t₁ ∧ P.Valid t₂ := Iff.rfl

variable [DecidableEq G]

lemma pl_gate_mem_gates (t : Tree Pc) : P.gate t ∈ P.gates t := by
  cases t <;> simp [gates, gate, Tree.top]

lemma pl_gates_un (π : Pc) (t : Tree Pc) : P.gates (.un π t) = insert (P.owner π) (P.gates t) := rfl
lemma pl_gates_bin (π : Pc) (t₁ t₂ : Tree Pc) :
    P.gates (.bin π t₁ t₂) = insert (P.owner π) (P.gates t₁ ∪ P.gates t₂) := rfl

lemma pl_subAt_gate (t : Tree Pc) : P.subAt t (P.gate t) = t := by
  cases t <;> simp [subAt, gate, Tree.top]

/-- A property inherited by the children of every node holds at every subparse. -/
lemma pl_subAt_inherit (Q : Tree Pc → Prop)
    (hun : ∀ π t, Q (.un π t) → Q t) (hbin : ∀ π t₁ t₂, Q (.bin π t₁ t₂) → Q t₁ ∧ Q t₂) :
    ∀ (τ : Tree Pc), Q τ → ∀ g ∈ P.gates τ, Q (P.subAt τ g)
  | .leaf π, h, g, _ => by simpa [subAt] using h
  | .un π t, h, g, hg => by
      simp only [subAt]
      split_ifs with h1
      · exact h
      · rw [pl_gates_un, mem_insert] at hg
        rcases hg with hg | hg
        · exact absurd hg.symm h1
        · exact pl_subAt_inherit Q hun hbin t (hun _ _ h) g hg
  | .bin π t₁ t₂, h, g, hg => by
      simp only [subAt]
      split_ifs with h1 h2
      · exact h
      · exact pl_subAt_inherit Q hun hbin t₁ (hbin _ _ _ h).1 g h2
      · rw [pl_gates_bin, mem_insert, mem_union] at hg
        rcases hg with hg | hg | hg
        · exact absurd hg.symm h1
        · exact absurd hg h2
        · exact pl_subAt_inherit Q hun hbin t₂ (hbin _ _ _ h).2 g hg

/-- A zero state at a subparse forces a zero state at the root (linearity in each argument). -/
lemma pl_vec_subAt_ne {τ : Tree Pc} (h : P.vec τ ≠ 0) : ∀ g ∈ P.gates τ, P.vec (P.subAt τ g) ≠ 0 := by
  refine P.pl_subAt_inherit (fun t => P.vec t ≠ 0) ?_ ?_ τ h
  · intro π t ht h0
    exact ht (by rw [pl_vec_un, h0, map_zero])
  · intro π t₁ t₂ ht
    refine ⟨fun h0 => ht ?_, fun h0 => ht ?_⟩
    · rw [pl_vec_bin, h0, map_zero, LinearMap.zero_apply]
    · rw [pl_vec_bin, h0, map_zero]

end Basic

section WF

lemma pl_edge_child1 {π : Pc} (h : 1 ≤ P.arity π) : P.Edge (P.owner π) (P.child1 π) :=
  ⟨π, rfl, Or.inl ⟨h, rfl⟩⟩

lemma pl_edge_child2 {π : Pc} (h : P.arity π = 2) : P.Edge (P.owner π) (P.child2 π) :=
  ⟨π, rfl, Or.inr ⟨h, rfl⟩⟩

variable [DecidableEq Pos]

lemma pl_edge_rank (hP : P.WF) {g c : G} (h : P.Edge g c) : P.rank c < P.rank g := by
  obtain ⟨π, rfl, (⟨h1, rfl⟩ | ⟨h2, rfl⟩)⟩ := h
  · exact hP.rank1 π h1
  · exact hP.rank2 π h2

lemma pl_reach_rank_le (hP : P.WF) {g h : G} (hr : P.Reach g h) : P.rank h ≤ P.rank g := by
  induction hr with
  | refl => exact le_rfl
  | tail _ he ih => exact (P.pl_edge_rank hP he).le.trans ih

lemma pl_reach_rank_lt (hP : P.WF) {g h : G} (hr : P.Reach g h) (hne : g ≠ h) :
    P.rank h < P.rank g := by
  induction hr with
  | refl => exact absurd rfl hne
  | tail hb he _ => exact lt_of_lt_of_le (P.pl_edge_rank hP he) (P.pl_reach_rank_le hP hb)

lemma pl_edge_scope (hP : P.WF) {g c : G} (h : P.Edge g c) : P.scope c ⊆ P.scope g := by
  obtain ⟨π, rfl, (⟨h1, rfl⟩ | ⟨h2, rfl⟩)⟩ := h
  · rcases (show P.arity π = 1 ∨ P.arity π = 2 by have := hP.arity_le π; omega) with h | h
    · rw [hP.un_scope π h]
    · rw [← hP.bin_union π h]; exact subset_union_left
  · rw [← hP.bin_union π h2]; exact subset_union_right

lemma pl_reach_scope (hP : P.WF) {g h : G} (hr : P.Reach g h) : P.scope h ⊆ P.scope g := by
  induction hr with
  | refl => exact Subset.refl _
  | tail _ he ih => exact (P.pl_edge_scope hP he).trans ih

lemma pl_reach_children_disj (hP : P.WF) {π : Pc} (h2 : P.arity π = 2) {h : G}
    (h1r : P.Reach (P.child1 π) h) (h2r : P.Reach (P.child2 π) h) : False := by
  obtain ⟨i, hi⟩ := hP.scope_ne h
  exact Finset.disjoint_left.mp (hP.bin_disj π h2) (P.pl_reach_scope hP h1r hi)
    (P.pl_reach_scope hP h2r hi)

lemma pl_word_dom (hP : P.WF) : ∀ {t : Tree Pc}, P.Valid t →
    ∀ i, (P.word t i).isSome ↔ i ∈ P.scope (P.gate t)
  | .leaf π, hv, i => hP.leaf_dom π hv i
  | .un π t, hv, i => by
      obtain ⟨h1, h2, h3⟩ := hv
      rw [pl_word_un, pl_word_dom hP h3 i, h2, hP.un_scope π h1, pl_gate_un]
  | .bin π t₁ t₂, hv, i => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      rw [pl_gate_bin, ← hP.bin_union π h1, mem_union, ← h2, ← h3, ← pl_word_dom hP h4 i,
        ← pl_word_dom hP h5 i]
      simp only [pl_word_bin]
      cases P.word t₁ i <;> simp

lemma pl_word_none_or (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (hv : P.Valid (.bin π t₁ t₂)) (i : Pos) :
    P.word t₁ i = none ∨ P.word t₂ i = none := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  by_contra hc
  simp only [not_or, ← ne_eq, Option.ne_none_iff_isSome] at hc
  rw [P.pl_word_dom hP h4, h2] at hc
  rw [P.pl_word_dom hP h5, h3] at hc
  exact Finset.disjoint_left.mp (hP.bin_disj π h1) hc.1 hc.2

variable [DecidableEq G]

lemma pl_gates_reach (hP : P.WF) : ∀ {t : Tree Pc}, P.Valid t → ∀ h ∈ P.gates t,
    P.Reach (P.gate t) h
  | .leaf π, _, h, hh => by
      simp only [gates, mem_singleton] at hh
      subst hh; exact Relation.ReflTransGen.refl
  | .un π t, hv, h, hh => by
      obtain ⟨h1, h2, h3⟩ := hv
      rw [pl_gates_un, mem_insert] at hh
      rcases hh with rfl | hh
      · exact .refl
      · have := pl_gates_reach hP h3 h hh
        rw [h2] at this
        exact Relation.ReflTransGen.head (P.pl_edge_child1 (π := π) (by omega)) this
  | .bin π t₁ t₂, hv, h, hh => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      rw [pl_gates_bin, mem_insert, mem_union] at hh
      rcases hh with rfl | hh | hh
      · exact .refl
      · have := pl_gates_reach hP h4 h hh
        rw [h2] at this
        exact Relation.ReflTransGen.head (P.pl_edge_child1 (π := π) (by omega)) this
      · have := pl_gates_reach hP h5 h hh
        rw [h3] at this
        exact Relation.ReflTransGen.head (P.pl_edge_child2 h1) this

lemma pl_gates_rank_le (hP : P.WF) {t : Tree Pc} (hv : P.Valid t) {h : G} (hh : h ∈ P.gates t) :
    P.rank h ≤ P.rank (P.gate t) :=
  P.pl_reach_rank_le hP (P.pl_gates_reach hP hv h hh)

lemma pl_owner_not_mem_un (hP : P.WF) {π : Pc} {t : Tree Pc} (hv : P.Valid (.un π t)) :
    P.owner π ∉ P.gates t := by
  obtain ⟨h1, h2, h3⟩ := hv
  intro hm
  have := P.pl_gates_rank_le hP h3 hm
  rw [h2] at this
  have := hP.rank1 π (by omega)
  omega

lemma pl_gates_disj (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (hv : P.Valid (.bin π t₁ t₂)) :
    Disjoint (P.gates t₁) (P.gates t₂) ∧ P.owner π ∉ P.gates t₁ ∧ P.owner π ∉ P.gates t₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  refine ⟨Finset.disjoint_left.mpr fun h hh1 hh2 => ?_, fun hm => ?_, fun hm => ?_⟩
  · have r1 := P.pl_gates_reach hP h4 h hh1
    have r2 := P.pl_gates_reach hP h5 h hh2
    rw [h2] at r1; rw [h3] at r2
    exact P.pl_reach_children_disj hP h1 r1 r2
  · have := P.pl_gates_rank_le hP h4 hm
    rw [h2] at this
    have := hP.rank1 π (by omega)
    omega
  · have := P.pl_gates_rank_le hP h5 hm
    rw [h3] at this
    have := hP.rank2 π h1
    omega

lemma pl_subAt_un (hP : P.WF) {π : Pc} {t : Tree Pc} (hv : P.Valid (.un π t)) {g : G}
    (hg : g ∈ P.gates t) : P.subAt (.un π t) g = P.subAt t g := by
  have hne : P.owner π ≠ g := fun h => P.pl_owner_not_mem_un hP hv (h ▸ hg)
  simp [subAt, hne]

lemma pl_subAt_bin_left (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (hv : P.Valid (.bin π t₁ t₂))
    {g : G} (hg : g ∈ P.gates t₁) : P.subAt (.bin π t₁ t₂) g = P.subAt t₁ g := by
  have hne : P.owner π ≠ g := fun h => (P.pl_gates_disj hP hv).2.1 (h ▸ hg)
  simp [subAt, hne, hg]

lemma pl_subAt_bin_right (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (hv : P.Valid (.bin π t₁ t₂))
    {g : G} (hg : g ∈ P.gates t₂) : P.subAt (.bin π t₁ t₂) g = P.subAt t₂ g := by
  have hne : P.owner π ≠ g := fun h => (P.pl_gates_disj hP hv).2.2 (h ▸ hg)
  have hg1 : g ∉ P.gates t₁ := fun h => Finset.disjoint_left.mp (P.pl_gates_disj hP hv).1 h hg
  simp [subAt, hne, hg1]

/-- The planted parses of `τ`: at every gate of `τ` the subparse is a valid parse at that gate,
and the children of that subparse are the subparses of `τ` at their gates. -/
lemma pl_subAt_spec (hP : P.WF) : ∀ {τ : Tree Pc}, P.Valid τ → ∀ g ∈ P.gates τ,
    P.Valid (P.subAt τ g) ∧ P.gate (P.subAt τ g) = g ∧
    (∀ π t₁, P.subAt τ g = .un π t₁ → P.gate t₁ ∈ P.gates τ ∧ P.subAt τ (P.gate t₁) = t₁) ∧
    (∀ π t₁ t₂, P.subAt τ g = .bin π t₁ t₂ →
      (P.gate t₁ ∈ P.gates τ ∧ P.subAt τ (P.gate t₁) = t₁) ∧
      (P.gate t₂ ∈ P.gates τ ∧ P.subAt τ (P.gate t₂) = t₂))
  | .leaf π, hv, g, hg => by
      simp only [gates, mem_singleton] at hg
      subst hg
      refine ⟨by simpa [subAt] using hv, rfl, ?_, ?_⟩
      · intro π' t₁ h; simp [subAt] at h
      · intro π' t₁ t₂ h; simp [subAt] at h
  | .un π t, hv, g, hg => by
      have hv' := hv
      obtain ⟨h1, h2, h3⟩ := hv'
      rw [pl_gates_un, mem_insert] at hg
      rcases hg with rfl | hg
      · rw [show P.owner π = P.gate (.un π t) from rfl, pl_subAt_gate]
        refine ⟨hv, rfl, ?_, ?_⟩
        · intro π' t₁ h
          cases h
          exact ⟨by rw [pl_gates_un]; exact mem_insert_of_mem (P.pl_gate_mem_gates _),
            by rw [P.pl_subAt_un hP hv (P.pl_gate_mem_gates _), pl_subAt_gate]⟩
        · intro π' t₁ t₂ h; cases h
      · obtain ⟨i1, i2, i3, i4⟩ := pl_subAt_spec hP h3 g hg
        have hs : ∀ c ∈ P.gates t, P.subAt (.un π t) c = P.subAt t c :=
          fun c hc => P.pl_subAt_un hP hv hc
        have hsub : P.gates t ⊆ P.gates (.un π t) := by
          rw [pl_gates_un]; exact subset_insert _ _
        rw [hs g hg]
        refine ⟨i1, i2, ?_, ?_⟩
        · intro π' t₁ h
          obtain ⟨j1, j2⟩ := i3 π' t₁ h
          exact ⟨hsub j1, by rw [hs _ j1, j2]⟩
        · intro π' t₁ t₂ h
          obtain ⟨⟨j1, j2⟩, ⟨j3, j4⟩⟩ := i4 π' t₁ t₂ h
          exact ⟨⟨hsub j1, by rw [hs _ j1, j2]⟩, ⟨hsub j3, by rw [hs _ j3, j4]⟩⟩
  | .bin π t₁ t₂, hv, g, hg => by
      have hv' := hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv'
      rw [pl_gates_bin, mem_insert, mem_union] at hg
      have hsub1 : P.gates t₁ ⊆ P.gates (.bin π t₁ t₂) := by
        rw [pl_gates_bin]; exact (subset_union_left).trans (subset_insert _ _)
      have hsub2 : P.gates t₂ ⊆ P.gates (.bin π t₁ t₂) := by
        rw [pl_gates_bin]; exact (subset_union_right).trans (subset_insert _ _)
      have hs1 : ∀ c ∈ P.gates t₁, P.subAt (.bin π t₁ t₂) c = P.subAt t₁ c :=
        fun c hc => P.pl_subAt_bin_left hP hv hc
      have hs2 : ∀ c ∈ P.gates t₂, P.subAt (.bin π t₁ t₂) c = P.subAt t₂ c :=
        fun c hc => P.pl_subAt_bin_right hP hv hc
      rcases hg with rfl | hg | hg
      · rw [show P.owner π = P.gate (.bin π t₁ t₂) from rfl, pl_subAt_gate]
        refine ⟨hv, rfl, ?_, ?_⟩
        · intro π' t h; cases h
        · intro π' s₁ s₂ h
          cases h
          exact ⟨⟨hsub1 (P.pl_gate_mem_gates _), by rw [hs1 _ (P.pl_gate_mem_gates _), pl_subAt_gate]⟩,
            ⟨hsub2 (P.pl_gate_mem_gates _), by rw [hs2 _ (P.pl_gate_mem_gates _), pl_subAt_gate]⟩⟩
      · obtain ⟨i1, i2, i3, i4⟩ := pl_subAt_spec hP h4 g hg
        rw [hs1 g hg]
        refine ⟨i1, i2, ?_, ?_⟩
        · intro π' t h
          obtain ⟨j1, j2⟩ := i3 π' t h
          exact ⟨hsub1 j1, by rw [hs1 _ j1, j2]⟩
        · intro π' s₁ s₂ h
          obtain ⟨⟨j1, j2⟩, ⟨j3, j4⟩⟩ := i4 π' s₁ s₂ h
          exact ⟨⟨hsub1 j1, by rw [hs1 _ j1, j2]⟩, ⟨hsub1 j3, by rw [hs1 _ j3, j4]⟩⟩
      · obtain ⟨i1, i2, i3, i4⟩ := pl_subAt_spec hP h5 g hg
        rw [hs2 g hg]
        refine ⟨i1, i2, ?_, ?_⟩
        · intro π' t h
          obtain ⟨j1, j2⟩ := i3 π' t h
          exact ⟨hsub2 j1, by rw [hs2 _ j1, j2]⟩
        · intro π' s₁ s₂ h
          obtain ⟨⟨j1, j2⟩, ⟨j3, j4⟩⟩ := i4 π' s₁ s₂ h
          exact ⟨⟨hsub2 j1, by rw [hs2 _ j1, j2]⟩, ⟨hsub2 j3, by rw [hs2 _ j3, j4]⟩⟩

end WF

section Weight

variable [Fintype Pos]

lemma pl_wordWeight_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (y : Pos → Option Sym) : 0 ≤ wordWeight wt y :=
  prod_nonneg fun i _ => by cases y i <;> simp [hwt]

lemma pl_wordWeight_or (wt : Pos → Sym → ℝ) (y₁ y₂ : Pos → Option Sym)
    (h : ∀ i, y₁ i = none ∨ y₂ i = none) :
    wordWeight wt (fun i => (y₁ i).or (y₂ i)) = wordWeight wt y₁ * wordWeight wt y₂ := by
  unfold wordWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h]

variable [DecidableEq Pos]

lemma pl_wordWeight_bin (hP : P.WF) (wt : Pos → Sym → ℝ) {π : Pc} {t₁ t₂ : Tree Pc}
    (hv : P.Valid (.bin π t₁ t₂)) :
    wordWeight wt (P.word (.bin π t₁ t₂)) = wordWeight wt (P.word t₁) * wordWeight wt (P.word t₂) := by
  rw [pl_word_bin]
  exact pl_wordWeight_or wt _ _ (P.pl_word_none_or hP hv)

variable [DecidableEq G]

/-- Positive weight passes to every subparse of a valid parse. -/
lemma pl_wordWeight_subAt_pos (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    {τ : Tree Pc} (hv : P.Valid τ) (hw : 0 < wordWeight wt (P.word τ)) :
    ∀ g ∈ P.gates τ, 0 < wordWeight wt (P.word (P.subAt τ g)) := by
  intro g hg
  refine (P.pl_subAt_inherit (fun t => P.Valid t ∧ 0 < wordWeight wt (P.word t)) ?_ ?_ τ ⟨hv, hw⟩
    g hg).2
  · intro π t ⟨h1, h2⟩
    exact ⟨h1.2.2, by rwa [pl_word_un] at h2⟩
  · intro π t₁ t₂ ⟨h1, h2⟩
    rw [P.pl_wordWeight_bin hP wt h1] at h2
    have n1 := pl_wordWeight_nonneg hwt (P.word t₁)
    have n2 := pl_wordWeight_nonneg hwt (P.word t₂)
    refine ⟨⟨h1.2.2.2.1, ?_⟩, ⟨h1.2.2.2.2, ?_⟩⟩
    · rcases n1.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h2; exact absurd h2 (lt_irrefl 0)
    · rcases n2.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at h2; exact absurd h2 (lt_irrefl 0)

end Weight

end Program

end FilteredWords
