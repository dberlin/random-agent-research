import Mathlib
import Basic
import Bound
import DoubleCover
import Exact

/-!
# Headline theorems

Let a graph on `v` vertices with `m > 0` edges have its edges partitioned into `t` induced
matchings (empty classes allowed), and suppose `t · v ≤ 4 m`, which holds in particular when every
matching has at least `v / 4` edges. Then

* `t ≤ 2 log₂ v` if the graph is bipartite (`headline_exact`);
* `t ≤ 2 log₂ (2 v) = 2 log₂ v + 2` in general (`headline_general_exact`).

`headline` and `headline_general` are the earlier, weaker statements with an additional `+ 84`,
proved by a different argument (`Bound.lean`); they are kept unchanged.

In the bipartite statements the graph has sides `α` and `β` and its edges are a finite set
`E ⊆ α × β`; in the general statements it is a `SimpleGraph` and the classes are finite sets of
edges `Sym2 V`.
-/

namespace InducedMatchingCovers

open Finset Real

/-- **Theorem 1, exact form (bipartite graphs).** Let `E ⊆ α × β` be the edge set of a bipartite
graph with `v = |α| + |β|` vertices and `m = |E| > 0` edges, and let `M 0, …, M (t-1)` be induced
matchings of this graph that partition `E`. If `t · v ≤ 4 m`, then `t ≤ 2 log₂ v`. -/
theorem headline_exact {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (t : ℕ) (M : Fin t → Finset (α × β))
    (hsub : ∀ c, M c ⊆ E)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
    (hind : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c)
    (hpart : ∀ e ∈ E, ∃! c, e ∈ M c)
    (hpos : 0 < E.card)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) :=
  bipartite_exact ⟨hsub, hmatch, hind, hpart⟩ hpos hsize

/-- **Theorem 1, exact form (all graphs).** Let `G` be a simple graph on `v = |V|` vertices with
`m > 0` edges, and let `M 0, …, M (t-1)` be induced matchings of `G` that partition the edge set.
If `t · v ≤ 4 m`, then `t ≤ 2 log₂ (2 v) = 2 log₂ v + 2`. -/
theorem headline_general_exact {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (M : Fin t → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hpart : ∀ e ∈ G.edgeFinset, ∃! c, e ∈ M c)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : t * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (t : ℝ) ≤ 2 * logb 2 (2 * Fintype.card V) := by
  have hP := isInducedPartition_lift G M hsub hmatch hind hpart
  have hc := card_lift G
  have h := bipartite_exact hP (by rw [hc]; omega) (by rw [hc]; nlinarith)
  have : (Fintype.card V : ℝ) + Fintype.card V = 2 * Fintype.card V := by ring
  rwa [this] at h

/-- **Theorem 1 (bipartite graphs).** Let `E ⊆ α × β` be the edge set of a bipartite graph with
`v = |α| + |β|` vertices and `m = |E| > 0` edges, and let `M 0, …, M (t-1)` be induced matchings
of this graph that partition `E`. If `t · v ≤ 4 m`, then `t ≤ 2 log₂ v + 84`. -/
theorem headline {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (t : ℕ) (M : Fin t → Finset (α × β))
    (hsub : ∀ c, M c ⊆ E)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
    (hind : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c)
    (hpart : ∀ e ∈ E, ∃! c, e ∈ M c)
    (hpos : 0 < E.card)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) + 84 :=
  bipartite_bound ⟨hsub, hmatch, hind, hpart⟩ hpos hsize

/-- **Theorem 1 (all graphs).** Let `G` be a simple graph on `v = |V|` vertices with `m > 0`
edges, and let `M 0, …, M (t-1)` be induced matchings of `G` (two distinct edges of one class
share no vertex; an edge of `G` joining two vertices covered by a class belongs to that class)
that partition the edge set. If `t · v ≤ 4 m`, then `t ≤ 2 log₂ (2 v) + 84`. -/
theorem headline_general {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (M : Fin t → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hpart : ∀ e ∈ G.edgeFinset, ∃! c, e ∈ M c)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : t * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (t : ℝ) ≤ 2 * logb 2 (2 * Fintype.card V) + 84 := by
  have hP := isInducedPartition_lift G M hsub hmatch hind hpart
  have hc := card_lift G
  have h := bipartite_bound hP (by rw [hc]; omega) (by rw [hc]; nlinarith)
  have : (Fintype.card V : ℝ) + Fintype.card V = 2 * Fintype.card V := by ring
  rwa [this] at h

end InducedMatchingCovers

#print axioms InducedMatchingCovers.headline_exact
#print axioms InducedMatchingCovers.headline_general_exact
#print axioms InducedMatchingCovers.headline
#print axioms InducedMatchingCovers.headline_general
