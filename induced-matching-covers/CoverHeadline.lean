import Mathlib
import Basic
import DoubleCover
import Cover

/-!
# Theorem 3(a) for integral `T`

Let a list of `r` induced matchings be an `ℓ`-fold cover of a graph with `v` vertices and
`m > 0` edges (every edge lies in exactly `ℓ` entries of the list; repetitions and empty entries
allowed), and suppose that `T = r / ℓ` is an integer and `T v ≤ 4 m`. Then

* `T ≤ 2 log₂ v` if the graph is bipartite (`cover_exact`, `cover_exact'`);
* `T ≤ 2 log₂ (2 v)` in general (`cover_general_exact`, `cover_general_exact'`).

The primed versions state the hypothesis with `T = r / ℓ` as a real number and `ℓ ∣ r`. For
`ℓ = 1` these are Theorem 1 (`headline_exact`, `headline_general_exact`). The general case uses
the bipartite double cover, through which an `ℓ`-fold cover lifts to an `ℓ`-fold cover
(`isInducedCover_lift`).
-/

namespace InducedMatchingCovers

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The lift of an `ℓ`-fold cover by induced matchings to the bipartite double cover. -/
theorem isInducedCover_lift (G : SimpleGraph V) [DecidableRel G.Adj] {r ℓ : ℕ}
    (M : Fin r → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ) :
    IsInducedCover (liftE G) ℓ (liftM M) where
  sub c p hp := by
    unfold liftM at hp; unfold liftE
    rw [Finset.mem_filter] at hp ⊢
    have := hsub c hp.2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact ⟨Finset.mem_univ _, this⟩
  matching c p hp q hq h := by
    unfold liftM at hp hq
    rw [Finset.mem_filter] at hp hq
    rcases h with h | h
    · have := hmatch c _ hp.2 _ hq.2 p.1 (Sym2.mem_mk_left _ _)
        (by rw [h]; exact Sym2.mem_mk_left _ _)
      rw [h, Sym2.congr_right] at this
      exact Prod.ext h this
    · have := hmatch c _ hp.2 _ hq.2 p.2 (Sym2.mem_mk_right _ _)
        (by rw [h]; exact Sym2.mem_mk_right _ _)
      rw [h, Sym2.congr_left] at this
      exact Prod.ext this h
  induced c p hp q hq hE := by
    unfold liftM at hp hq ⊢; unfold liftE at hE
    rw [Finset.mem_filter] at hp hq hE ⊢
    exact ⟨Finset.mem_univ _, hind c p.1 q.2 hE.2 ⟨_, hp.2, Sym2.mem_mk_left _ _⟩
      ⟨_, hq.2, Sym2.mem_mk_right _ _⟩⟩
  cover p hp := by
    unfold liftE at hp
    rw [Finset.mem_filter] at hp
    have he : s(p.1, p.2) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
    rw [← hcov _ he]
    congr 1
    ext c
    simp [liftM]

/-- **Theorem 3(a), bipartite graphs, integral `T`.** Let `E ⊆ α × β` be the edge set of a
bipartite graph with `v = |α| + |β|` vertices and `m = |E| > 0` edges, and let
`M 0, …, M (r-1)` be induced matchings of this graph such that every edge lies in exactly `ℓ ≥ 1`
of them. If `r = T ℓ` and `T · v ≤ 4 m`, then `T ≤ 2 log₂ v`. -/
theorem cover_exact {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r ℓ T : ℕ) (M : Fin r → Finset (α × β))
    (hsub : ∀ c, M c ⊆ E)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
    (hind : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c)
    (hcov : ∀ e ∈ E, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hr : r = T * ℓ)
    (hpos : 0 < E.card)
    (hsize : T * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (T : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) :=
  bipartite_cover_exact ⟨hsub, hmatch, hind, hcov⟩ hℓ hr hpos hsize

/-- **Theorem 3(a), all graphs, integral `T`.** Let `G` be a simple graph on `v = |V|` vertices
with `m > 0` edges, and let `M 0, …, M (r-1)` be induced matchings of `G` such that every edge
lies in exactly `ℓ ≥ 1` of them. If `r = T ℓ` and `T · v ≤ 4 m`, then `T ≤ 2 log₂ (2 v)`. -/
theorem cover_general_exact (G : SimpleGraph V) [DecidableRel G.Adj] (r ℓ T : ℕ)
    (M : Fin r → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hr : r = T * ℓ)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : T * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (T : ℝ) ≤ 2 * logb 2 (2 * Fintype.card V) := by
  have hC := isInducedCover_lift G M hsub hmatch hind hcov
  have hc := card_lift G
  have h := bipartite_cover_exact hC hℓ hr (by rw [hc]; omega) (by rw [hc]; nlinarith)
  have : (Fintype.card V : ℝ) + Fintype.card V = 2 * Fintype.card V := by ring
  rwa [this] at h

/-- **Theorem 3(a), bipartite graphs, integral `T`**, with `T = r / ℓ` as a real number. -/
theorem cover_exact' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r ℓ : ℕ) (M : Fin r → Finset (α × β))
    (hsub : ∀ c, M c ⊆ E)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
    (hind : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c)
    (hcov : ∀ e ∈ E, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hdvd : ℓ ∣ r)
    (hpos : 0 < E.card)
    (hsize : (r : ℝ) / ℓ * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (r : ℝ) / ℓ ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) := by
  obtain ⟨T, hT⟩ := hdvd
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hrT : (r : ℝ) / ℓ = T := by rw [hT]; push_cast; field_simp
  rw [hrT] at hsize ⊢
  exact cover_exact E r ℓ T M hsub hmatch hind hcov hℓ (by rw [hT, mul_comm])
    hpos (by exact_mod_cast hsize)

/-- **Theorem 3(a), all graphs, integral `T`**, with `T = r / ℓ` as a real number. -/
theorem cover_general_exact' (G : SimpleGraph V) [DecidableRel G.Adj] (r ℓ : ℕ)
    (M : Fin r → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hdvd : ℓ ∣ r)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : (r : ℝ) / ℓ * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (r : ℝ) / ℓ ≤ 2 * logb 2 (2 * Fintype.card V) := by
  obtain ⟨T, hT⟩ := hdvd
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hrT : (r : ℝ) / ℓ = T := by rw [hT]; push_cast; field_simp
  rw [hrT] at hsize ⊢
  exact cover_general_exact G r ℓ T M hsub hmatch hind hcov hℓ (by rw [hT, mul_comm])
    hpos (by exact_mod_cast hsize)

end InducedMatchingCovers

#print axioms InducedMatchingCovers.cover_exact
#print axioms InducedMatchingCovers.cover_general_exact
#print axioms InducedMatchingCovers.cover_exact'
#print axioms InducedMatchingCovers.cover_general_exact'
