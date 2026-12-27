module

public import FilteredWords.Basic

@[expose] public section

/-! # Decomposable programs with a field decoration (note §1)

A program (after Vatsa–Eiers §§2–4) has finitely many gates `G` and pieces `Pc`. Every piece belongs
to one gate (`owner`) and is

* a leaf (`arity = 0`): a fixed word `leafWord` on the owner's scope, decorated by a vector `leafVec`;
* unary (`arity = 1`): a child gate `child1` with the same scope, decorated by a linear map `unMap`;
* binary (`arity = 2`): children `child1`, `child2` whose scopes partition the owner's scope into two
  disjoint (nonempty) parts, decorated by a bilinear map `binMap`.

Positions are a finite type `Pos`; a word on a scope is a partial assignment `Pos → Option Sym`
defined exactly on the scope. All gates share one vector space `V` (gates of smaller dimension embed
into it; the bound `D` of the note is `finrank V`). Acyclicity is witnessed by a `rank` function that
decreases from a gate to its children.

A parse is a tree of pieces (`Tree`), valid when each child subtree is a parse at the corresponding
child gate. Its word, vector and flow are computed bottom up. -/

namespace FilteredWords

open Finset

/-- The data of a decorated program. Fields not relevant for a piece's arity are ignored. -/
structure Program (F V Pos Sym G Pc : Type*) [Field F] [AddCommGroup V] [Module F V] where
  scope : G → Finset Pos
  owner : Pc → G
  arity : Pc → ℕ
  child1 : Pc → G
  child2 : Pc → G
  leafWord : Pc → Pos → Option Sym
  leafVec : Pc → V
  unMap : Pc → V →ₗ[F] V
  binMap : Pc → V →ₗ[F] V →ₗ[F] V
  rank : G → ℕ

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Well-formedness of a program: nonempty scopes, leaf words defined exactly on the scope, unary
children on the same scope, binary children partitioning the scope disjointly, acyclicity. -/
structure Program.WF [DecidableEq Pos] (P : Program F V Pos Sym G Pc) : Prop where
  scope_ne : ∀ g, (P.scope g).Nonempty
  arity_le : ∀ π, P.arity π ≤ 2
  leaf_dom : ∀ π, P.arity π = 0 → ∀ i, (P.leafWord π i).isSome ↔ i ∈ P.scope (P.owner π)
  un_scope : ∀ π, P.arity π = 1 → P.scope (P.child1 π) = P.scope (P.owner π)
  bin_disj : ∀ π, P.arity π = 2 → Disjoint (P.scope (P.child1 π)) (P.scope (P.child2 π))
  bin_union : ∀ π, P.arity π = 2 →
    P.scope (P.child1 π) ∪ P.scope (P.child2 π) = P.scope (P.owner π)
  rank1 : ∀ π, 1 ≤ P.arity π → P.rank (P.child1 π) < P.rank (P.owner π)
  rank2 : ∀ π, P.arity π = 2 → P.rank (P.child2 π) < P.rank (P.owner π)

/-- Trees of pieces (candidate parses). -/
inductive Tree (Pc : Type*) where
  | leaf (π : Pc)
  | un (π : Pc) (t : Tree Pc)
  | bin (π : Pc) (t₁ t₂ : Tree Pc)
  deriving DecidableEq

namespace Tree

/-- The top piece of a tree. -/
def top : Tree Pc → Pc
  | leaf π => π
  | un π _ => π
  | bin π _ _ => π

/-- Number of gate occurrences (nodes). -/
def size : Tree Pc → ℕ
  | leaf _ => 1
  | un _ t => t.size + 1
  | bin _ t₁ t₂ => t₁.size + t₂.size + 1

end Tree

/-- The weight of a (partial) word: product of position-letter weights over its domain. -/
def wordWeight [Fintype Pos] (wt : Pos → Sym → ℝ) (y : Pos → Option Sym) : ℝ :=
  ∏ i ∈ (Finset.univ : Finset Pos), (y i).elim 1 (wt i)

namespace Program

variable (P : Program F V Pos Sym G Pc)

/-- The gate of a tree: the owner of its top piece. -/
def gate (t : Tree Pc) : G := P.owner t.top

/-- Validity of a parse. -/
def Valid : Tree Pc → Prop
  | .leaf π => P.arity π = 0
  | .un π t => P.arity π = 1 ∧ P.gate t = P.child1 π ∧ Valid t
  | .bin π t₁ t₂ => P.arity π = 2 ∧ P.gate t₁ = P.child1 π ∧ P.gate t₂ = P.child2 π ∧
      Valid t₁ ∧ Valid t₂

/-- The word of a tree (a product combines the two partial assignments). -/
def word : Tree Pc → Pos → Option Sym
  | .leaf π => P.leafWord π
  | .un _ t => word t
  | .bin _ t₁ t₂ => fun i => (word t₁ i).or (word t₂ i)

/-- The field vector (state) of a tree. -/
def vec : Tree Pc → V
  | .leaf π => P.leafVec π
  | .un π t => P.unMap π (vec t)
  | .bin π t₁ t₂ => P.binMap π (vec t₁) (vec t₂)

/-- The set of gates occurring in a tree. -/
def gates [DecidableEq G] : Tree Pc → Finset G
  | .leaf π => {P.owner π}
  | .un π t => insert (P.owner π) (gates t)
  | .bin π t₁ t₂ => insert (P.owner π) (gates t₁ ∪ gates t₂)

/-- `g` has `c` as a child gate. -/
def Edge (g c : G) : Prop :=
  ∃ π, P.owner π = g ∧ ((1 ≤ P.arity π ∧ P.child1 π = c) ∨ (P.arity π = 2 ∧ P.child2 π = c))

/-- Reachability (reflexive). -/
def Reach : G → G → Prop := Relation.ReflTransGen P.Edge

section Finite

variable [Fintype Pc]

/-- Valid parses at `g` form a finite set. -/
theorem valid_finite [DecidableEq Pos] (hP : P.WF) (g : G) :
    {t : Tree Pc | P.Valid t ∧ P.gate t = g}.Finite := by
  induction hr : P.rank g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hr
    -- every valid tree at g is built from one piece owned by g and valid subtrees at children
    let S : Set (Tree Pc) :=
      (⋃ π ∈ (Set.univ : Set Pc), ({Tree.leaf π} : Set (Tree Pc))) ∪
      (⋃ π ∈ {π : Pc | 1 ≤ P.arity π ∧ P.owner π = g},
        Tree.un π '' {t | P.Valid t ∧ P.gate t = P.child1 π}) ∪
      (⋃ π ∈ {π : Pc | P.arity π = 2 ∧ P.owner π = g},
        Set.image2 (Tree.bin π) {t | P.Valid t ∧ P.gate t = P.child1 π}
          {t | P.Valid t ∧ P.gate t = P.child2 π})
    have hS : S.Finite := by
      refine (Set.Finite.union (Set.Finite.union ?_ ?_) ?_)
      · exact Set.Finite.biUnion Set.finite_univ (fun _ _ => Set.finite_singleton _)
      · refine Set.Finite.biUnion (Set.toFinite _) (fun π hπ => ?_)
        exact (ih _ (by rw [← hπ.2]; exact hP.rank1 π hπ.1) _ rfl).image _
      · refine Set.Finite.biUnion (Set.toFinite _) (fun π hπ => ?_)
        exact Set.Finite.image2 _
          (ih _ (by rw [← hπ.2]; exact hP.rank1 π (by rw [hπ.1]; omega)) _ rfl)
          (ih _ (by rw [← hπ.2]; exact hP.rank2 π hπ.1) _ rfl)
    refine hS.subset ?_
    rintro t ⟨hv, hg⟩
    cases t with
    | leaf π => exact Or.inl (Or.inl (Set.mem_biUnion (Set.mem_univ π) rfl))
    | un π t =>
      obtain ⟨h1, h2, h3⟩ := hv
      refine Or.inl (Or.inr (Set.mem_biUnion (x := π) ⟨by omega, hg⟩ ⟨t, ⟨h3, h2⟩, rfl⟩))
    | bin π t₁ t₂ =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      exact Or.inr (Set.mem_biUnion (x := π) ⟨h1, hg⟩ ⟨t₁, ⟨h4, h2⟩, t₂, ⟨h5, h3⟩, rfl⟩)

/-- The finite set of valid parses at gate `g`. -/
noncomputable def parses [DecidableEq Pos] (hP : P.WF) (g : G) : Finset (Tree Pc) :=
  (P.valid_finite hP g).toFinset

theorem mem_parses [DecidableEq Pos] (hP : P.WF) {g : G} {t : Tree Pc} :
    t ∈ P.parses hP g ↔ P.Valid t ∧ P.gate t = g := by
  simp [parses]

variable [DecidableEq Pos] [DecidableEq (Pos → Option Sym)]

/-- The language of gate `g` (distinct words). -/
noncomputable def lang (hP : P.WF) (g : G) : Finset (Pos → Option Sym) :=
  (P.parses hP g).image P.word

/-- Multiplicity `m_g(y)`: the number of pieces of `g` containing `y` (not the number of parses). -/
noncomputable def mult (g : G) (y : Pos → Option Sym) : ℕ := by
  classical exact
    (Finset.univ.filter (fun π : Pc => P.owner π = g ∧
      ∃ t, P.Valid t ∧ t.top = π ∧ P.word t = y)).card

/-- The flow of a parse at its own word: product over gate occurrences of reciprocal
multiplicities. -/
noncomputable def flow : Tree Pc → ℝ
  | .leaf π => ((P.mult (P.owner π) (P.leafWord π) : ℕ) : ℝ)⁻¹
  | t@(.un π t₁) => ((P.mult (P.owner π) (P.word t) : ℕ) : ℝ)⁻¹ * flow t₁
  | t@(.bin π t₁ t₂) => ((P.mult (P.owner π) (P.word t) : ℕ) : ℝ)⁻¹ * flow t₁ * flow t₂

end Finite

end Program

end FilteredWords
