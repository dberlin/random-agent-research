module
public import Defs
public import FO4
public import TransferGraph
public import NOTransfer
public import YESTransfer
public import OrderDiameter
public import OnePortDiff
public import NonIsoTransfer
public import PayloadTransfer

/-!
# Bounded-Degree Graph Transfer for Variable-Dimension Weisfeiler–Leman

Main headline theorems combining:
- `TransferGraph`: the linear "Simpler linear transfer" from a generic colored
  matrix schema `S` (`ColoredMatrixGraph S`) to an uncolored simple graph
  `transferGraph G L P hL hP` on a shared vertex type `TransferVertex S L P`
  (identical order on both graphs, maximum degree `≤ 3`, bipartite, connected,
  girth `≥ 2 * L` for odd `L = 3` or `L ≥ 23`, arbitrary heap padding `P ≥ 3`).
- `NOTransfer`: owner-only lift proving the NO direction for all `m ≥ 1` and
  all finite/infinite horizons (`no_transfer_empty_N`, `no_transfer`).
- `YESTransfer`: 4-variable first-order (`FO4`) definability of header, anchors,
  bit representatives, ports, triple centers, and original adjacency, proving the
  YES direction for all `m ≥ 4` (i.e., joint `k`-WL for every `k ≥ 3`,
  `yes_transfer`).

Coverage note: partial formalization — proves the complete bounded-degree graph
transfer (all structural promises + exact two-sided `(k+1)`-pair bijective game
equivalence for all `k ≥ 3`); the external CLNS matrix compiler itself is not
formalized here.
-/

@[expose] public section
namespace WlTransfer

/-- Exact two-sided `(k + 1)`-pair bijective pebble game equivalence (joint `k`-WL
for every `k ≥ 3`, i.e. `m = k + 1 ≥ 4`) under the linear subcubic bipartite
transfer `transferGraph`. -/
theorem wl_transfer_iff {S : ColoredMatrixSchema} (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {m : ℕ} (hm : 4 ≤ m) :
    DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m (emptyPos m) ↔
    DuplicatorWinsUncolored (transferGraph G₀ L P hL hP)
      (transferGraph G₁ L P hL hP) m (emptyPos m) :=
  ⟨no_transfer G₀ G₁ L P hL hP m, yes_transfer G₀ G₁ L P hL hP hm⟩

/-- Combined structural + exact joint `k`-WL transfer package (`k ≥ 3`):
both transferred uncolored graphs share the same finite vertex set
`TransferVertex S L P`, have maximum degree `≤ 3`, are bipartite, are connected,
have girth `≥ 2 * L`, and preserve the `(k + 1)`-pair bijective pebble game
exactly. -/
theorem wl_subcubic_bipartite_transfer {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {k : ℕ} (hk : 3 ≤ k) :
    (∀ x, (transferGraph G₀ L P hL hP).degree x ≤ 3) ∧
    (∀ x, (transferGraph G₁ L P hL hP).degree x ≤ 3) ∧
    (∀ x y, (transferGraph G₀ L P hL hP).Adj x y → bipartColor x ≠ bipartColor y) ∧
    (∀ x y, (transferGraph G₁ L P hL hP).Adj x y → bipartColor x ≠ bipartColor y) ∧
    (transferGraph G₀ L P hL hP).Connected ∧
    (transferGraph G₁ L P hL hP).Connected ∧
    (∀ {v₀} (p : (transferGraph G₀ L P hL hP).Walk v₀ v₀), p.IsCycle → 2 * L ≤ p.length) ∧
    (∀ {v₀} (p : (transferGraph G₁ L P hL hP).Walk v₀ v₀), p.IsCycle → 2 * L ≤ p.length) ∧
    (DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
        OrigVertex.color OrigVertex.color (k + 1) (emptyPos (k + 1)) ↔
      DuplicatorWinsUncolored (transferGraph G₀ L P hL hP)
        (transferGraph G₁ L P hL hP) (k + 1) (emptyPos (k + 1))) := by
  refine ⟨transferGraph_degree_le_three G₀ L P hL hP,
          transferGraph_degree_le_three G₁ L P hL hP,
          transferGraph_bipartite G₀ L P hL hP,
          transferGraph_bipartite G₁ L P hL hP,
          transferGraph_connected G₀ L P hL hP,
          transferGraph_connected G₁ L P hL hP,
          fun p hp => transferGraph_girth_ge G₀ L P hL hP p hp,
          fun p hp => transferGraph_girth_ge G₁ L P hL hP p hp,
          wl_transfer_iff G₀ G₁ L P hL hP (by omega)⟩

end WlTransfer
