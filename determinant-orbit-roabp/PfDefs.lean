module

public import Mathlib
public import Pfaffian

@[expose] public section

/-!
# Definitions for the paired-rim minor (Lemma `le:rim` of the paper)

Vertices are `Fin n`.  For even `c, r` with `c + r ≤ n`, the centers are `[0, c)`, the rim is
`[c, c + r)` (0-indexed), paired as `{c, c+1}, {c+2, c+3}, …`, and `rimSwap c r` exchanges the two
vertices of each rim pair (identity elsewhere).

* `HasPM G S`: the vertex set `S` has a perfect matching using edges of the graph `G`.
* `Admissible G₁ G₂ c r A S`: `A` is a set of centers, `S` a set of rim vertices, and for every
  collection `P ⊆ S` of whole rim pairs, `A ∪ (S \ P)` has a perfect matching in `G₁` and
  `(C \ A) ∪ σ(S \ P)` has one in `G₂` (`P = ∅` is the plain condition of the paper).
-/

namespace DetOrbit

variable {n : ℕ}

/-- `S` has a perfect matching inside the graph `G`. -/
def HasPM (G : Finset (Edge n)) (S : Finset (Fin n)) : Prop :=
  ∃ M ∈ pms S, ∀ e ∈ M, ∃ h : e.1 < e.2, (⟨e, h⟩ : Edge n) ∈ G

/-- The centers `[0, c)`. -/
def ctr (n c : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val < c

/-- The rim `[c, c + r)`. -/
def rim (n c r : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => c ≤ v.val ∧ v.val < c + r

/-- Exchange the two vertices of each rim pair `{c + 2k, c + 2k + 1}`; identity off the rim. -/
def rimSwap (c r : ℕ) (v : Fin n) : Fin n :=
  if c ≤ v.val ∧ v.val < c + r then
    (if (v.val - c) % 2 = 0 then (if h : v.val + 1 < n then ⟨v.val + 1, h⟩ else v)
      else ⟨v.val - 1, by omega⟩)
  else v

/-- The index `(A, S)` is admissible for the graphs `G₁, G₂` (deletion-closed form). -/
def Admissible (G₁ G₂ : Finset (Edge n)) (c r : ℕ) (A S : Finset (Fin n)) : Prop :=
  A ⊆ ctr n c ∧ S ⊆ rim n c r ∧
    ∀ P ⊆ S, (∀ v ∈ P, rimSwap c r v ∈ P) →
      HasPM G₁ (A ∪ (S \ P)) ∧ HasPM G₂ ((ctr n c \ A) ∪ (S \ P).image (rimSwap c r))

end DetOrbit
