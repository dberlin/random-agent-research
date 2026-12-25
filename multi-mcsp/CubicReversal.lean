module

public import VertexTransport
public import ShoreGraph
public import CliqueGraph

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

/- The two starting families of Theorem 8, before the connectivity gadget.
   There are 12t vertices and 18t edges in both. -/

def yesGraph {t : ℕ} (g : Graphs (2*t)) :=
  relabel (Fintype.equivFinOfCardEq (show Fintype.card (ShoreVertex (2*t)) = 12*t by
    rw [shore_vertices]; omega)) (shore g)

def noGraph (t : ℕ) :=
  relabel (Fintype.equivFinOfCardEq (show Fintype.card (Fin 4 × Fin (3*t)) = 12*t by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)) (cliqueGraph (3*t))

def cubicWidth (t : ℕ) := (aux (12*t)).card + 18*t

variable {t : ℕ}

theorem yes_injective : Function.Injective (yesGraph (t := t)) :=
  (relabel_injective _).comp shore_injective

theorem yes_simple (g : Graphs (2*t)) : Graph (yesGraph g) :=
  relabel_simple _ (shore_graph g)

theorem no_simple (t : ℕ) : Graph (noGraph t) :=
  relabel_simple _ (cliqueGraph_graph _)

theorem cubic_pair (g : Graphs (2*t)) (v : Fin (12*t)) :
    #{e ∈ yesGraph g | v ∈ e} = 3 ∧ #{e ∈ noGraph t | v ∈ e} = 3 := by
  unfold yesGraph noGraph
  rw [relabel_degree, relabel_degree, shore_degree, cliqueGraph_degree]
  exact ⟨rfl,rfl⟩

theorem yes_base (g : Graphs (2*t)) : base (yesGraph g) = cubicWidth t := by
  unfold base yesGraph cubicWidth
  rw [relabel_card, shore_card]
  omega

theorem no_base (t : ℕ) : base (noGraph t) = cubicWidth t := by
  unfold base noGraph cubicWidth
  rw [relabel_card, cliqueGraph_card]
  omega

theorem cubic_joint (ht : 0 < t) (g : Graphs (2*t)) (s : ℕ) :
    (Fits (targets (code (12*t)) (aux (12*t)) (yesGraph g)) s ↔ cubicWidth t + 6*t ≤ s) ∧
    (Fits (targets (code (12*t)) (aux (12*t)) (noGraph t)) s ↔ cubicWidth t + 9*t ≤ s) := by
  have hn : 2 ≤ 12*t := by omega
  unfold yesGraph noGraph cubicWidth
  rw [relabel_joint hn _ (shore_graph g) (shore_cover g),
    relabel_joint hn _ (cliqueGraph_graph _) (cliqueGraph_cover _), shore_card, cliqueGraph_card]
  omega

abbrev YesLists (t : ℕ) := Listings (yesGraph (t := t)) (cubicWidth t)
abbrev NoList (t : ℕ) := Fin (cubicWidth t) ≃ ↥(targets (code (12*t)) (aux (12*t)) (noGraph t))

theorem cubic_lists (t : ℕ) : Nonempty (YesLists t) ∧ Nonempty (NoList t) := by
  refine ⟨listings _ yes_simple yes_base, ⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  rw [Fintype.card_coe, count_targets (code_separates _) (no_simple t)]
  exact no_base t

/-- The three counting conclusions for explicit cubic graphs and arbitrary fixed
reference lists. Here h = 2t, so the two Markov losses are each 2^(-2t). -/
theorem cubic_tails {H : Type} [Fintype H] {k : ℕ} (tag : Fin (cubicWidth t) ↪ Finset H)
    (L : YesLists t) (L₀ : NoList t) (hh : 2^k ≤ 2*t) (s₁ s₀ s₂ : ℕ)
    (pairCut : Cut (Fintype.card (CodeBit (12*t) ⊕ H) + 1) k (18*t+cubicWidth t) s₁ (4*t))
    (noCut : Cut (Fintype.card (CodeBit (12*t) ⊕ H) + 1) k (cubicWidth t) s₀ (2*t))
    (bestCut : Cut (Fintype.card (CodeBit (12*t) ⊕ H) + 1) k (18*t) s₂ (2*t)) :
    #{p : Orders (cubicWidth t) | (2*t).factorial^9 <
      #{g | Fits {selector tag L (g,p)} s₁} * 2^(2*t)} * 2^(2*t) ≤ (cubicWidth t).factorial ∧
    #{p : Orders (cubicWidth t) | Fits {address tag (fun i => (L₀ (p i)).val)} s₀} *
      2^(2*t) ≤ (cubicWidth t).factorial ∧
    #{g | ∃ p, Fits {selector tag L (g,p)} s₂} * 2^(2*t) ≤ (2*t).factorial^9 := by
  have hm : 2^k ≤ cubicWidth t := by unfold cubicWidth; omega
  have e : 9*(2*t) = 18*t := by omega
  have f : 2*t+2*t = 4*t := by omega
  exact selector_tails tag L yes_simple yes_injective L₀ hh hm s₁ s₀ s₂
    (by rwa [e, f]) noCut (by rwa [e])

#check cubic_joint
#check cubic_tails
#print axioms cubic_pair
#print axioms cubic_joint
#print axioms cubic_lists
#print axioms cubic_tails
end Multi.OrderReversal
