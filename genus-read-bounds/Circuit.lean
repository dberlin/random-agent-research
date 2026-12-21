import Mathlib
import Basic

/-!
# Layered constant-width circuits, orientable genus, and the two assumed outside facts

This file contains only definitions and the precise statements of the two hypotheses of the
headline theorem.  Nothing here is an axiom: the hypotheses are a `Prop` (`GenusSuperadditive`)
and a structure (`PlanarSimulator`) that appear as explicit arguments of the theorems.
-/

namespace GenusReadBounds

/-! ## Orientable genus of a finite graph, via rotation systems

Mathlib has no surface topology.  We use the classical combinatorial description
(Heffter 1891, Edmonds 1960, Youngs 1963): cellular embeddings of a connected graph in closed
orientable surfaces correspond to rotation systems, the faces are the orbits of the face
permutation, and the genus is read off from Euler's formula.  The orientable genus of a graph
is the sum over its connected components of their minimal genera (Battle–Harary–Kodama–Youngs
1962), which is what minimising the formula below over all rotation systems computes
(a rotation system of a graph is a product of rotation systems of its components, and
`V - E + F = 2c - 2 * (sum of genera)`; a component that is a single vertex has one face).
The equivalence of this definition with the topological one is classical and is *not*
formalised here. -/

section Genus

variable {V : Type}

/-- A rotation system on `G`: a permutation `σ` of the darts (oriented edges) that keeps the
tail vertex of each dart and permutes the darts at each vertex in a single cycle. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- the "next dart around the tail vertex" permutation -/
  σ : Equiv.Perm G.Dart
  fst_σ : ∀ d : G.Dart, (σ d).fst = d.fst
  transitive : ∀ d d' : G.Dart, d.fst = d'.fst → ∃ k : ℕ, (σ ^ k) d = d'

/-- Number of faces of the embedding given by a rotation system: the number of orbits of the
face permutation `d ↦ σ (reverse d)` on darts, plus one face for each isolated vertex. -/
noncomputable def RotationSystem.faces {G : SimpleGraph V} (R : RotationSystem G) : ℕ :=
  Nat.card (Quot fun d d' : G.Dart => d' = R.σ d.symm) +
    Nat.card {v : V // ∀ u, ¬ G.Adj v u}

/-- Total genus of the embedding given by a rotation system, from Euler's formula
`V - E + F = 2c - 2g` (`c` = number of connected components). -/
noncomputable def RotationSystem.genus {G : SimpleGraph V} (R : RotationSystem G) : ℕ :=
  (2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet - Nat.card V - R.faces) / 2

/-- The orientable genus of a (finite) graph: the least genus of a rotation system. -/
noncomputable def orientableGenus (G : SimpleGraph V) : ℕ :=
  ⨅ R : RotationSystem G, R.genus

/-- The orientable genus of the subgraph of `G` induced on the vertex set `S`. -/
noncomputable def genusOn (G : SimpleGraph V) (S : Set V) : ℕ :=
  orientableGenus (G.induce S)

/-- **Assumed outside fact 1 (surface topology).**  The orientable genus is superadditive
over pairwise vertex-disjoint induced subgraphs: if `T 0, …, T (k-1)` are pairwise disjoint
subsets of the finite vertex set `S`, then `∑ genus(G[T i]) ≤ genus(G[S])`.

This is monotonicity of the genus under taking subgraphs together with the additivity of
the orientable genus over connected components / blocks:
J. Battle, F. Harary, Y. Kodama, J. W. T. Youngs, *Additivity of the genus of a graph*,
Bull. Amer. Math. Soc. 68 (1962) 565–568 (quoted as Theorem 2 in Allender et al.,
arXiv:2609.11822v2).  It is the only topological input of the "delete at most `g` layers"
step, which in this form is also stated in Nedeljković, Theoretical Computer Science 1088
(2026) 116289, and in the weaker `3g+10` form is Lemma 4 of Allender et al. -/
def GenusSuperadditive : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (k : ℕ) (T : Fin k → Finset V),
    (∀ i, T i ⊆ S) → (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
    ∑ i, genusOn G (T i : Set V) ≤ genusOn G (S : Set V)

end Genus

/-! ## Layered circuits of width `w` -/

/-- A row of `w` Boolean values. -/
abbrev Row (w : ℕ) : Type := Fin w → Bool

/-- The gates of P2-Proof §1: constants, one-letter Boolean tests of an input letter
(arbitrary predicate of that single letter, so complemented tests are included), and AND / OR
of a set of vertices of the previous row (a singleton set is a copy; the empty AND is `1`, the
empty OR is `0`).  There is no negation gate. -/
inductive Gate (Γ : Type) (n w : ℕ) : Type
  | const (b : Bool)
  | lit (j : Fin n) (t : Γ → Bool)
  | and (S : Finset (Fin w))
  | or (S : Finset (Fin w))

namespace Gate

variable {Γ : Type} {n w : ℕ}

/-- Value of a gate, given the input `x` and the values `prev` of the previous row. -/
def eval (x : Fin n → Γ) (prev : Row w) : Gate Γ n w → Bool
  | const b => b
  | lit j t => t (x j)
  | and S => decide (∀ i ∈ S, prev i = true)
  | or S => decide (∃ i ∈ S, prev i = true)

/-- The input letter tested by a gate, if it is a literal. -/
def letter : Gate Γ n w → Option (Fin n)
  | lit j _ => some j
  | _ => none

/-- The predecessors (in the previous row) of a gate. -/
def preds : Gate Γ n w → Finset (Fin w)
  | and S => S
  | or S => S
  | _ => ∅

end Gate

/-- A layered ("next-row") circuit with exactly `w` vertices in each of its `depth` rows
(pad short rows with isolated `const false` vertices), on `n` input letters from `Γ`.
`gate r i` is the vertex in slot `i` of row `r`; only rows `r < depth` belong to the circuit.
Input literals may occur in any row and count towards the width. -/
structure LCircuit (Γ : Type) (n w : ℕ) where
  depth : ℕ
  gate : ℕ → Fin w → Gate Γ n w

namespace LCircuit

variable {Γ : Type} {n w : ℕ}

/-- Evaluate row `r` from the values `q` of the previous row. -/
def step (C : LCircuit Γ n w) (x : Fin n → Γ) (r : ℕ) (q : Row w) : Row w :=
  fun i => (C.gate r i).eval x q

/-- `C.run x a len q`: evaluate the `len` rows `a, a+1, …, a+len-1`, where the gates of row
`a` read the boundary row `q`; the result is the row `a+len-1` (or `q` if `len = 0`). -/
def run (C : LCircuit Γ n w) (x : Fin n → Γ) (a : ℕ) : ℕ → Row w → Row w
  | 0, q => q
  | len + 1, q => C.step x (a + len) (run C x a len q)

/-- The value of vertex `(t, o)` (row `t`, slot `o`) of the circuit on input `x`.  Row `0`
has no predecessors: its AND/OR gates see the all-`false` boundary (so they are constants). -/
def value (C : LCircuit Γ n w) (x : Fin n → Γ) (t : ℕ) (o : Fin w) : Bool :=
  C.run x 0 (t + 1) (fun _ => false) o

/-- Number of literal occurrences testing letter `j` in the rows `a, …, b-1`. -/
def litsSeg (C : LCircuit Γ n w) (a b : ℕ) (j : Fin n) : ℕ :=
  ∑ r ∈ Finset.Ico a b, (Finset.univ.filter fun i : Fin w => (C.gate r i).letter = some j).card

/-- `L`: the total number of literal occurrences (input-test vertices) of the circuit. -/
def litCount (C : LCircuit Γ n w) : ℕ :=
  ∑ r ∈ Finset.range C.depth,
    (Finset.univ.filter fun i : Fin w => ((C.gate r i).letter).isSome).card

/-- The underlying undirected graph on the vertices `(row, slot)`: `(r, i)` is joined to
`(r+1, j)` when `(r, i)` is a predecessor of the gate `(r+1, j)`. -/
def graph (C : LCircuit Γ n w) : SimpleGraph (ℕ × Fin w) :=
  SimpleGraph.fromRel fun u v => v.1 = u.1 + 1 ∧ u.2 ∈ (C.gate v.1 v.2).preds

/-- The vertices in rows `a, …, b-1`. -/
def rows (w : ℕ) (a b : ℕ) : Finset (ℕ × Fin w) := Finset.Ico a b ×ˢ Finset.univ

/-- The orientable genus of the subgraph induced on the rows `a, …, b-1`. -/
noncomputable def segGenus (C : LCircuit Γ n w) (a b : ℕ) : ℕ :=
  genusOn C.graph (rows w a b : Set (ℕ × Fin w))

/-- The orientable genus of the underlying graph of the circuit (no drawing in layer order is
assumed). -/
noncomputable def genus (C : LCircuit Γ n w) : ℕ := C.segGenus 0 C.depth

end LCircuit

/-- **Assumed fact 2 (planar segments; P2-Proof §1 before the cuts).**  A *planar simulator*
for width `w` is one fixed finite monoid `P`, all of whose subgroups are solvable, such that
every segment of rows `a, …, b-1` of every width-`w` layered circuit whose induced graph is
planar (genus `0`) is simulated by a single program over `P` that reads each letter exactly as
often as it is tested by a literal of the segment, together with a fixed decoder `δ` that
turns the value of the program into the transfer map "boundary row `q` ↦ last row of the
segment".

Its existence for every `w` is the content of P2-Proof §1, sections "Cylinder and strip
factors", "Online induction" and the first paragraph of "Literal reads and cuts"
(project write-up `P2-Proof.md`, hardening round 15; origin
`joins/round-14/PlanarSegments.md` §§1–3).  That argument relies on K. A. Hansen,
*Constant width planar computation characterizes ACC⁰*, Theory Comput. Syst. 39 (2006),
Theorem 2 (a planar layered graph with a unique source and sink has a layer-respecting
cylindrical embedding) and on the solvability of the subgroups of the cylinder monoid
(compare Hansen–Miltersen–Vinay, *Circuits on cylinders*, §5).  **It is not a published
theorem and it is not machine-checked here**; it enters only as this structure, which is an
explicit argument of the theorems below.  (The written proof moreover gives the reads in layer
order; only the read counts are needed and assumed.) -/
structure PlanarSimulator (w : ℕ) where
  /-- the fixed monoid (`P_w`, with boundary and scratch registers, in the written proof) -/
  P : Type
  [monoid : Monoid P]
  [finite : Finite P]
  solvable : SolvableSubgroups P
  sim : ∀ {n : ℕ} (C : LCircuit A5 n w) (a b : ℕ), a < b → C.segGenus a b = 0 →
    ∃ (π : Program A5 n P) (δ : P → Row w → Row w),
      (∀ j : Fin n, π.reads j = C.litsSeg a b j) ∧
      ∀ (x : Fin n → A5) (q : Row w), δ (π.eval x) q = C.run x a (b - a) q

attribute [instance] PlanarSimulator.monoid PlanarSimulator.finite

end GenusReadBounds
