# Literal reads versus genus for constant-width layered circuits (Lean 4)

Lean 4 + Mathlib formalization of the result "P2" of
the project write-up `P2-Proof.md` (hardening round 15; not included in this repository)
(origin: `PlanarSegments.md`, round 14).

**Status in one sentence.** The headline theorem is machine-checked *conditionally on one
explicitly named hypothesis*: the paper's own planar simulation claim of §1
(`PlanarSimulator`). The lower-bound half of the argument (§2 and §4 of the written proof)
is machine-checked with no hypotheses at all. Nothing is an `axiom`; there is no `sorry` and
no `native_decide`.

**Update, 2026-12-20.** The second hypothesis of the first version, `GenusSuperadditive`,
is now proved (`Superadditive.lean`, theorem `genusSuperadditive`) for the combinatorial
rotation-system genus defined in `Circuit.lean`. `HeadlineTopFree.lean` states the two
headline theorems with `PlanarSimulator` as their only assumed input:
`genus_read_lower_bound'` and `linear_reads_force_polynomial_genus'`. The sections below
describe the first version, in which `GenusSuperadditive` was still an argument; read
"hypothesis 1" there as discharged. Still not formalized: that this combinatorial genus
equals the topological one, and all of §1.

## Headline statement

For a fixed width `w`: a layered AND/OR circuit with constants and one-letter input tests
(no other negation), with at most `w` vertices per row, whose underlying graph has orientable
genus `g`, and one of whose vertices computes a nonconstant Boolean predicate of the ordered
product of `n` letters of `A₅`, has at least

    c · n · min( log₂ log₂ n ,  log₂ n / log₂ (g + 2) )

literal occurrences, for all `n ≥ n₀`, where `c > 0` and `n₀` depend only on `w`.

In Lean (`Headline.lean`):

```lean
theorem genus_read_lower_bound (w : ℕ) (hT : GenusSuperadditive) (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        c * (n : ℝ) *
            min (logb 2 (logb 2 n)) (logb 2 n / logb 2 ((C.genus : ℝ) + 2))
          ≤ (C.litCount : ℝ)
```

The two arguments `hT` and `S` are the assumptions; see "What is assumed" below. The
constants are `c = min(1/4, 1/(2 log₂ D))/2` and `n₀ = max(4, ⌈2^(16 (log₂ B)²)⌉)`, where
`B, D` are the constants of the stretch bound for the monoid `S.P × (Fin w → OW)`.

A corollary proven from it in the same file:

```lean
theorem linear_reads_force_polynomial_genus (w : ℕ) (hT : GenusSuperadditive)
    (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 < lam → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        (C.litCount : ℝ) ≤ lam * (n : ℝ) →
        (n : ℝ) ^ (c / lam) ≤ (C.genus : ℝ) + 2
```

## What is assumed (the complete list)

Both assumptions are ordinary arguments of the theorems. If either were false, the headline
theorem would be vacuously true; it must not be read as an unconditional theorem.

### 1. `hT : GenusSuperadditive` (classical surface topology; from the literature)

```lean
def GenusSuperadditive : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (k : ℕ) (T : Fin k → Finset V),
    (∀ i, T i ⊆ S) → (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
    ∑ i, genusOn G (T i : Set V) ≤ genusOn G (S : Set V)
```

The orientable genus is superadditive over pairwise vertex-disjoint induced subgraphs. This
is monotonicity of the genus under subgraphs plus additivity over connected components:
J. Battle, F. Harary, Y. Kodama, J. W. T. Youngs, *Additivity of the genus of a graph*,
Bull. Amer. Math. Soc. 68 (1962) 565–568 (Theorem 2 as quoted in Allender et al.,
arXiv:2609.11822v2). It is the only topological input of the step "a layered graph of genus
`g` has at most `g` greedy nonplanar prefixes", which in the form "deleting at most `g`
layers makes the graph planar" is also stated in Nedeljković, Theoretical Computer Science
1088 (2026) 116289, and in the weaker `3g+10` form is Lemma 4 of Allender et al.

Mathlib has no surface topology. `orientableGenus` is defined here combinatorially, by
rotation systems and Euler's formula, summed over connected components (`Circuit.lean`).
That this equals the topological orientable genus is the classical Heffter–Edmonds–Youngs
correspondence and is **not** formalized. `GenusSuperadditive` is a statement about this
combinatorial genus, and it is not proven here.

### 2. `S : PlanarSimulator w` (the paper's own §1 claim; **not** a published theorem)

```lean
structure PlanarSimulator (w : ℕ) where
  P : Type
  [monoid : Monoid P]
  [finite : Finite P]
  solvable : SolvableSubgroups P
  sim : ∀ {n : ℕ} (C : LCircuit A5 n w) (a b : ℕ), a < b → C.segGenus a b = 0 →
    ∃ (π : Program A5 n P) (δ : P → Row w → Row w),
      (∀ j : Fin n, π.reads j = C.litsSeg a b j) ∧
      ∀ (x : Fin n → A5) (q : Row w), δ (π.eval x) q = C.run x a (b - a) q
```

One fixed finite monoid `P` with only solvable subgroups, such that every *planar* segment
of rows of every width-`w` circuit is simulated by one program over `P` reading each letter
exactly once per literal occurrence, with a fixed decoder giving the transfer map from the
incoming boundary row to the last row. This is P2-Proof §1 ("Cylinder and strip factors",
"Online induction", first paragraph of "Literal reads and cuts"). That argument uses
K. A. Hansen, *Constant width planar computation characterizes ACC⁰*, Theory Comput. Syst.
39 (2006), Theorem 2 (layer-respecting cylindrical embedding of a planar layered graph with
unique source and sink), and a solvability argument for the cylinder monoid in the style of
Hansen–Miltersen–Vinay, *Circuits on cylinders*, §5. **None of this is formalized.** It is
the part of the written proof whose own final disposition names its weakest steps
(cyclic start order at the wrapping block; full reset from the old fresh copy). The hypothesis
is trivially satisfiable for `w = 0`; for `w ≥ 1` its consistency is exactly the truth of
the §1 claim.

### Not assumed

Barrington–Straubing's Theorem 1.4 is **not** used and not assumed. The written proof does
not rely on it either: its §2 proves its own bound for `s` products with an arbitrary
decoder, and that bound is proven here in Lean (`stretch_bound`).

## What is machine-checked without any hypothesis

* **The uniform stretch bound, P2-Proof §2** (`Collision.lean`):

  ```lean
  theorem stretch_bound (M : Type) [Monoid M] [Finite M] (hM : SolvableSubgroups M) :
      ∃ B D : ℕ, 2 ≤ B ∧ 2 ≤ D ∧
        ∀ (n s : ℕ) (prog : Fin s → Program A5 n M) (dec : (Fin s → M) → Bool) (φ : A5 → Bool),
          (∃ g g', φ g ≠ φ g') →
          (∀ x : Fin n → A5, dec (fun σ => (prog σ).eval x) = φ (List.ofFn x).prod) →
          (∀ j : Fin n, 1 ≤ ∑ σ, (prog σ).reads j) ∧
          ∀ k : ℕ, 1 ≤ k →
            (Finset.univ.filter fun j : Fin n => ∑ σ, (prog σ).reads j ≤ k).card
              ≤ B ^ (D ^ k) * (s + 1) ^ k
  ```

  For a finite monoid `M` with only solvable subgroups: if a nonconstant predicate of the
  product of `n` letters of `A₅` is decoded (by an arbitrary function) from the values of
  `s` programs over `M`, then every letter is read, and at most `B^(D^k) (s+1)^k` letters
  are read at most `k` times. Its ingredients, all proven:
  * `exists_framed_words` (`Solvable.lean`): equal-length words `U g` over `A₅` with product
    `g` whose image under every letter-to-`M` table has a forward product and a reversed
    product independent of `g`;
  * `exists_sweep_structure`, `exists_mono_path` (`Thinning.lean`): the multiplicity
    thinning and the monochromatic increasing path;
  * the collision argument and the class pigeonhole (`Collision.lean`).
* **The arithmetic of §4** (`Arith.lean`, `arith_bound`), with the explicit threshold
  `n ≥ 4`, `log₂ n ≥ 16 (log₂ B)²` and constant `min(1/4, 1/(2 log₂ D))/2`.
* **Closure lemmas** for `SolvableSubgroups` (products, opposite, finite powers, monoids of
  idempotents) (`Solvable.lean`).
* **Sanity checks of the genus definition** (`GenusSanity.lean`): every finite graph has a
  rotation system and the genus is attained (`nonempty_rotationSystem`,
  `exists_rotationSystem_genus_eq`); edgeless graphs, single rows of a circuit, `K₂`, `K₃`
  have genus `0`; `K₇` has genus at least `1` (`one_le_orientableGenus_top_fin7`). These show
  the definition is not vacuous; they do not prove it equals the topological genus.

## What is machine-checked from the two hypotheses

* `compile` (`Compiler.lean`): P2-Proof §1 "Literal reads and cuts". From `hT` and `S`, the
  first `D` rows of any width-`w` circuit of genus `g` are computed by `s ≤ g + 1` programs
  over the fixed monoid `S.P × (Fin w → OW)` (solvable subgroups) and a fixed decoder, with
  total reads of each letter equal to its number of literal occurrences. This is the greedy
  cut with the terminal row read into `w` overwrite registers.
* `genus_read_lower_bound` and `linear_reads_force_polynomial_genus` (`Headline.lean`).

## Differences from the written proof

* **Constants.** Lean has `B = r + 2`, `D = 4 · |M|^60`, with `r` the (non-explicit) length
  of the framed words; the paper has `8r` with `r = 180·P·T₀ + 10` and `C = 4q²`. The Lean
  proof uses all 60 letters of `A₅` in the colouring where the paper uses two generators.
  The paper's explicit numbers are therefore not checked; the shape of the bound is.
* **`(s+1)^k` in place of `F_k = Σ_{j ≤ min(k,s)} C(s,j)`.** Enough for §4.
* **Thinning.** The Lean proof compares whole extended spans and discards one letter when it
  cuts, instead of the paper's adjacent-occurrence intervals with alternate representatives.
  The paper's version of that step is not what was checked.
* **Framed words.** Proven through a group inside a local monoid `eTe` of minimal size and
  perfectness of `A₅`, not through the paper's minimal ideal and explicit shortest words.
* **Reads.** The paper states reads in layer order; only the read counts are assumed and
  used.
* **Output anywhere.** The output vertex may be in any row; truncation needs no separate
  genus argument because `compile` applies `hT` to the whole circuit.

## Not formalized

* P2-Proof §1 before the cuts (this is hypothesis 2), including the strip/aperiodic variant
  and the taps.
* The Euler-characteristic count of bad prefixes (replaced by hypothesis 1).
* P2-Proof §2 with side letters `x_B` and the "Inversion and exceptions" paragraph.
* P2-Proof §3 (two-stretch link box) and the sharper exponent it gives for `L ≤ λn`.
* The last paragraph of §4 (matrix-entry predicates).

## Files

| File | Content |
| --- | --- |
| `Solvable.lean` | `A5`, `SolvableSubgroups`, closure lemmas, `exists_framed_words` |
| `Thinning.lean` | `exists_sweep_structure`, `exists_mono_path` |
| `Arith.lean` | `arith_bound` |
| `Basic.lean` | programs over a monoid: `Instr`, `Program`, `eval`, `reads` |
| `Circuit.lean` | rotation systems and genus, `GenusSuperadditive`, layered circuits, `PlanarSimulator` (definitions only) |
| `Collision.lean` | `stretch_bound` |
| `Compiler.lean` | `OW`, `CompMonoid`, `compile` |
| `GenusSanity.lean` | sanity theorems for the genus definition |
| `Headline.lean` | `genus_read_lower_bound`, `linear_reads_force_polynomial_genus`, `#print axioms` |

## Build

Lean 4.36.0, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory:

    lake --packages=../.lake/v436/local.json build

The build ends with

    'GenusReadBounds.linear_reads_force_polynomial_genus' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GenusReadBounds.stretch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GenusReadBounds.compile' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GenusReadBounds.genus_read_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
