import Mathlib
import Basic
import Bound

/-!
# General graphs through the bipartite double cover

For a simple graph `G` on `V`, the bipartite double cover has sides `V` and `V` and an edge
`(u, w)` for every ordered pair with `G.Adj u w`. A class `M c` of edges of `G` lifts to the
ordered pairs `(u, w)` with `s(u, w) ∈ M c`. Matchings lift to matchings, induced matchings to
induced matchings, an edge partition to an edge partition; the numbers of vertices and of edges
double (`isInducedPartition_lift`, `card_lift`).
-/

namespace InducedMatchingCovers

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of the bipartite double cover. -/
def liftE (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter (fun p => G.Adj p.1 p.2)

/-- Lift of a class of edges. -/
def liftM {t : ℕ} (M : Fin t → Finset (Sym2 V)) (c : Fin t) : Finset (V × V) :=
  univ.filter (fun p => s(p.1, p.2) ∈ M c)

theorem isInducedPartition_lift (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (M : Fin t → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hpart : ∀ e ∈ G.edgeFinset, ∃! c, e ∈ M c) :
    IsInducedPartition (liftE G) (liftM M) where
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
    · have := hmatch c _ hp.2 _ hq.2 p.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_left _ _)
      rw [h, Sym2.congr_right] at this
      exact Prod.ext h this
    · have := hmatch c _ hp.2 _ hq.2 p.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
      rw [h, Sym2.congr_left] at this
      exact Prod.ext this h
  induced c p hp q hq hE := by
    unfold liftM at hp hq ⊢; unfold liftE at hE
    rw [Finset.mem_filter] at hp hq hE ⊢
    exact ⟨Finset.mem_univ _, hind c p.1 q.2 hE.2 ⟨_, hp.2, Sym2.mem_mk_left _ _⟩
      ⟨_, hq.2, Sym2.mem_mk_right _ _⟩⟩
  part p hp := by
    unfold liftE at hp
    rw [Finset.mem_filter] at hp
    have he : s(p.1, p.2) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
    obtain ⟨c, hc, hu⟩ := hpart _ he
    refine ⟨c, ?_, ?_⟩
    · show p ∈ liftM M c
      unfold liftM; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩
    · intro c' hc'
      have hc'' : p ∈ liftM M c' := hc'
      unfold liftM at hc''; rw [Finset.mem_filter] at hc''
      exact hu c' hc''.2

theorem card_lift (G : SimpleGraph V) [DecidableRel G.Adj] :
    (liftE G).card = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (liftE G).filter (fun p => p.1 = u) = (G.neighborFinset u).image (fun w => (u, w)) := by
    ext ⟨a, b⟩
    simp only [liftE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, rfl⟩; exact ⟨b, hab, rfl, rfl⟩
    · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨hw, rfl⟩
  rw [this, Finset.card_image_of_injective]
  intro w w' h
  simpa using h

end InducedMatchingCovers
