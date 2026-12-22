import Mathlib
import Basic
import DoubleCover
import Cover
import CoverHeadline
import Fractional
import Lemma13

/-!
# Theorem 3(a) for every `T`

Let a list of `r` induced matchings be an `ℓ`-fold cover of a graph with `v` vertices and
`m > 0` edges (every edge lies in exactly `ℓ ≥ 1` entries of the list; repetitions and empty
entries allowed), put `T = r / ℓ` (any positive rational number) and suppose `T v ≤ 4 m`. Then

* `T ≤ 2 log₂ v` if the graph is bipartite (`frac_exact`);
* `T ≤ 2 log₂ (2 v)` in general (`frac_general_exact`).

The proof is Proposition 12 (`Phi_le`) and Lemma 13 (`lemma13`); the general case uses the
bipartite double cover (`isInducedCover_lift`).
-/

namespace InducedMatchingCovers

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 3(a), bipartite graphs, every `T`.** Let `E ⊆ α × β` be the edge set of a bipartite
graph with `v = |α| + |β|` vertices and `m = |E| > 0` edges, and let `M 0, …, M (r-1)` be induced
matchings of this graph such that every edge lies in exactly `ℓ ≥ 1` of them. If
`(r / ℓ) · v ≤ 4 m`, then `r / ℓ ≤ 2 log₂ v`. -/
theorem frac_exact {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r ℓ : ℕ) (M : Fin r → Finset (α × β))
    (hsub : ∀ c, M c ⊆ E)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
    (hind : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c)
    (hcov : ∀ e ∈ E, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hpos : 0 < E.card)
    (hsize : (r : ℝ) / ℓ * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (r : ℝ) / ℓ ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) := by
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  exact bipartite_frac ⟨hsub, hmatch, hind, hcov⟩ hℓ (by field_simp) hpos hsize

/-- **Theorem 3(a), all graphs, every `T`.** Let `G` be a simple graph on `v = |V|` vertices with
`m > 0` edges, and let `M 0, …, M (r-1)` be induced matchings of `G` such that every edge lies in
exactly `ℓ ≥ 1` of them. If `(r / ℓ) · v ≤ 4 m`, then `r / ℓ ≤ 2 log₂ (2 v)`. -/
theorem frac_general_exact (G : SimpleGraph V) [DecidableRel G.Adj] (r ℓ : ℕ)
    (M : Fin r → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hpos : 0 < G.edgeFinset.card)
    (hsize : (r : ℝ) / ℓ * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (r : ℝ) / ℓ ≤ 2 * logb 2 (2 * Fintype.card V) := by
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hC := isInducedCover_lift G M hsub hmatch hind hcov
  have hc := card_lift G
  have hc' : ((liftE G).card : ℝ) = 2 * G.edgeFinset.card := by rw [hc]; push_cast; ring
  have h := bipartite_frac hC hℓ (T := (r : ℝ) / ℓ) (by field_simp) (by rw [hc]; omega)
    (by rw [hc']; nlinarith)
  have : (Fintype.card V : ℝ) + Fintype.card V = 2 * Fintype.card V := by ring
  rwa [this] at h

end InducedMatchingCovers

#print axioms InducedMatchingCovers.Phi_le
#print axioms InducedMatchingCovers.lemma13
#print axioms InducedMatchingCovers.bipartite_frac
#print axioms InducedMatchingCovers.frac_exact
#print axioms InducedMatchingCovers.frac_general_exact
