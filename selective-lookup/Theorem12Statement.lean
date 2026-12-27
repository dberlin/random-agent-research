module

public import Theorem6Statement

/-!
# Statement of Theorem 12 ("A sharp scale boundary at depth five")

The paper's text (`M = 2 ^ b`, `log` is `log₂`):

> A description is a path domain and a fixed sign function there. The list is
> common to all tables for given pins. Probe choices may use the entire table,
> the pins and previous answers. [...] Unlike Theorem 6 it separates table
> pairs outside small Hamming balls, not every distinct pair.
>
> **Theorem 12.** Fix `λ, Δ > 0`, `P₀ > λ/2`, and take
> `λ ≤ A ≤ b/(2 log b)`, `H = ⌊M/b^λ⌋`, `J = 1 + ⌊log(A/λ)/log(5/4)⌋`.
> There is one depth-five circuit of `O(M J)` total wires with layers literal,
> XOR, XOR, three-input AND, XOR. Its bit `Q(x,Y)` is linear in the table and
> of degree at most two in the addresses. For any pins leaving `a ≥ M/b^A`
> address bits free let `m = min(a,H)`. Allow `h` probes per path with
> `p_* = m - 2h ≥ max(m b^(-λ/40), (√2+Δ)√M)`. On every nonempty path domain
> `D` for any realizing table, and for all tables `Y, Y'` at distance at least
> `t₀ = ⌈M/b^(P₀)⌉`, `|E_{x∈D} (-1)^(Q(x,Y)+Q(x,Y'))| ≤ τ = 2^(-Ω(p_*))`.
> The expectation is uniform; the two comparison tables need not realize this
> path. Thus if a fraction `α` of all tables admit trees of agreement at least
> `1/2+δ` with the circuit on the restricted cube, for `4δ² > τ` the list size
> is at least `(α 2^M)/(∑_{i<t₀} binom(M,i)) · (4δ²-τ)/(1-τ)`. For fixed
> `α, δ > 0` this is `2^(M-o(M))`. In particular for any fixed `A > λ` and
> `h ≤ m/4`, linear wires suffice to force nearly a full table of description
> throughout the stated range.

Lean statements in this file (namespace `SelectiveLookup`, auxiliary
definitions in `SelectiveLookup.Thm12`):

* `Theorem12Main`: the circuit and the separation bound (up to "need not
  realize this path"), together with the structural remark of the proof that
  every gate below the output has at most two address functions as the table
  varies (`Thm12.TwoFunctions`).
* `Theorem12Cost`: the list-size consequence (for any depth-five circuit with
  the separation property).
* `Theorem12Budget`: "for fixed `α, δ > 0` this is `2^(M-o(M))`", in the form:
  once `τ ≤ 2δ²`, for every `ε > 0` and all large `b` the list has at least
  `2^((1-ε)M)` members.
* `Theorem12Regime`: the last sentence: for fixed `λ ≤ A` all `a ≥ M/b^A` and
  `h ≤ m/4` satisfy the hypotheses of `Theorem12Main` for large `b` (so `J`
  is a constant and the wire bound is linear), and `τ → 0`.
* `Theorem12`: the conjunction.

Modelling choices, all recorded here.

* The circuit is a `Circuit b B 5` of `Circuit.lean` (layers numbered from
  `0`): layer `0` literals (unary bottom gates), layers `1, 2` XOR, layer `3`
  ANDs with exactly three pins, layer `4` the output XOR; `Thm12.Shape` also
  demands that there are no skips (stronger than the paper, which allows
  literals to skip layers).
* "Total wires" counts every pin of every gate, including the literal pins of
  layer 0 and the wires into the output (`Thm12.totalWires`).
* "Linear in the table": `Q(x, Y ⊕ Y') = Q(x,Y) ⊕ Q(x,Y')`
  (`Thm12.LinearInTable`). "Degree at most two in the addresses": for every
  table, `Q` is a polynomial of degree at most two over `F₂` in the `B b`
  address bits (`Thm12.QuadraticInAddr`).
* The constants (`c` in `τ = 2^(-c p_*)` and the wire constant) depend only on
  `λ, Δ, P₀` and on the upper balance constant `C₀` of the model
  (`B ≤ C₀ M / b`); they do not depend on `A`, `b`, `B`. No lower bound on `B`
  is assumed.
* Pins, probes, path domains and probe trees are those of Theorem 6
  (`Thm6.cube`, `Thm6.Probe`, `Thm6.PTree`), with probes reading gates of the
  layers `0..3` (`Thm12.ProbesValid`, `Thm12.TValid`). As in Theorem 6, a path
  domain is `Thm12.pathDomain C free pin Y₀ ps` for a table `Y₀` and a list of
  at most `h` probes with answers (a branch of the adaptive tree that reads
  these gates in this order); empty domains are allowed, the bound being
  trivial there.
* Hamming distance of tables: `Thm12.hd`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (cube Probe PTree)

/-! ### Parameters -/

/-- `H = ⌊M / b^λ⌋`. -/
def capH (lam : ℝ) (b : ℕ) : ℕ := ⌊(2 : ℝ) ^ b / (b : ℝ) ^ lam⌋₊

/-- `J = 1 + ⌊log(A/λ) / log(5/4)⌋`. -/
def numScales (lam A : ℝ) : ℕ := 1 + ⌊Real.log (A / lam) / Real.log (5 / 4)⌋₊

/-- `t₀ = ⌈M / b^(P₀)⌉`. -/
def tZero (P0 : ℝ) (b : ℕ) : ℕ := ⌈(2 : ℝ) ^ b / (b : ℝ) ^ P0⌉₊

/-- `m = min(a, H)`. -/
def mOf (lam : ℝ) (b a : ℕ) : ℕ := min a (capH lam b)

/-- `p_* = m - 2h`. -/
def pStar (lam : ℝ) (b a h : ℕ) : ℝ := (mOf lam b a : ℝ) - 2 * h

/-- The hypothesis `p_* ≥ max(m b^(-λ/40), (√2+Δ)√M)`. -/
def ProbeOK (lam Δ : ℝ) (b a h : ℕ) : Prop :=
  max ((mOf lam b a : ℝ) * (b : ℝ) ^ (-(lam / 40))) ((Real.sqrt 2 + Δ) * Real.sqrt (2 ^ b)) ≤
    pStar lam b a h

/-! ### The shape of the circuit -/

variable {b B : ℕ}

/-- Literals, two XOR layers, three-input ANDs, an output XOR; no skips. -/
structure Shape (C : Circuit b B 5) : Prop where
  wf : C.WF
  literal : ∀ i < C.width 0, (C.bottom i).lits.length = 1
  xor : ∀ j, 1 ≤ j → j ≤ 2 → ∀ i < C.width j, Thm6.IsXor (C.upper j i)
  and : ∀ i < C.width 3, Thm6.IsAnd (C.upper 3 i) ∧ (C.upper 3 i).pins.length = 3
  out : Thm6.IsXor (C.upper 4 0)
  noSkip : ∀ j, 1 ≤ j → j < 5 → ∀ i < C.width j, ∀ l i' neg,
    Pin.wire l i' neg ∈ (C.upper j i).pins → l + 1 = j

/-- All wires: the literal pins of layer 0 and every pin of every higher gate,
the output included. -/
def totalWires (C : Circuit b B 5) : ℕ :=
  (∑ i ∈ range (C.width 0), (C.bottom i).lits.length) +
    ∑ j ∈ Icc 1 4, ∑ i ∈ range (C.width j), (C.upper j i).pins.length

/-- Bitwise sum of two tables. -/
def addTable (Y Y' : Word b → Bool) : Word b → Bool := fun u => xor (Y u) (Y' u)

/-- The bit is linear in the table. -/
def LinearInTable (C : Circuit b B 5) : Prop :=
  ∀ (Y Y' : Word b → Bool) (x : Fin B → Word b),
    C.eval (addTable Y Y', x) = xor (C.eval (Y, x)) (C.eval (Y', x))

/-- A bit as an element of `F₂`. -/
def bitZ (c : Bool) : ZMod 2 := if c then 1 else 0

/-- For every table the bit is a polynomial of degree at most two over `F₂`
in the address bits. -/
def QuadraticInAddr (C : Circuit b B 5) : Prop :=
  ∀ Y : Word b → Bool, ∃ (c₀ : ZMod 2) (c₁ : Fin B × Fin b → ZMod 2)
    (c₂ : Fin B × Fin b → Fin B × Fin b → ZMod 2), ∀ x : Fin B → Word b,
      bitZ (C.eval (Y, x)) = c₀ + (∑ p, c₁ p * bitZ (x p.1 p.2)) +
        ∑ p, ∑ q, c₂ p q * bitZ (x p.1 p.2) * bitZ (x q.1 q.2)

/-- Every gate below the output induces at most two functions of the addresses
as the table varies. -/
def TwoFunctions (C : Circuit b B 5) : Prop :=
  ∀ l < 4, ∀ i < C.width l, ∃ f g : (Fin B → Word b) → Bool,
    ∀ Y : Word b → Bool, (fun x => C.vals (Y, x) 5 l i) = f ∨ (fun x => C.vals (Y, x) 5 l i) = g

/-! ### Probes, path domains and separation -/

/-- The probes read actual gates below the output (layers `0..3`). -/
def ProbesValid (C : Circuit b B 5) (ps : List Probe) : Prop :=
  ∀ p ∈ ps, p.1 < 4 ∧ p.2.1 < C.width p.1

/-- The address strings of the free cube that take the branch sequence `ps`
when the table is `Y₀`. -/
def pathDomain (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (Y₀ : Word b → Bool) (ps : List Probe) : Finset (Fin B → Word b) :=
  (cube free pin).filter fun x => ∀ p ∈ ps, C.vals (Y₀, x) 5 p.1 p.2.1 = p.2.2

/-- `|E_{x ∈ D} (-1)^(Q(x,Y) + Q(x,Y'))|`, the average uniform on `D`. -/
def pairBias (C : Circuit b B 5) (D : Finset (Fin B → Word b)) (Y Y' : Word b → Bool) : ℝ :=
  |D.expect fun x => tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x))|

/-- Hamming distance of two tables. -/
def hd (Y Y' : Word b → Bool) : ℕ := (univ.filter fun u => Y u ≠ Y' u).card

/-- The separation property with these pins: on every path domain of at most
`h` probes (any table `Y₀`, any branch sequence), every pair of tables at
distance at least `t₀` has bias at most `τ`. -/
def Separated (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h t₀ : ℕ) (τ : ℝ) : Prop :=
  ∀ (Y₀ : Word b → Bool) (ps : List Probe), ProbesValid C ps → ps.length ≤ h →
    ∀ Y Y' : Word b → Bool, t₀ ≤ hd Y Y' → pairBias C (pathDomain C free pin Y₀ ps) Y Y' ≤ τ

/-! ### Probe trees and lists -/

/-- Every probe of the tree reads an actual gate below the output of a
depth-five circuit; `w` is the width function. -/
def TValid {X : Type} (w : ℕ → ℕ) : PTree X → Prop
  | .leaf _ => True
  | .node l i t0 t1 => l < 4 ∧ i < w l ∧ TValid w t0 ∧ TValid w t1

/-- Table `Y` selects a tree of at most `h` probes per path, all of whose
nonempty leaves (path domain, prediction) are in the list `𝓛`, and which
predicts the circuit bit with agreement at least `1/2 + δ` on the free cube. -/
def Selects (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ)
    (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (δ : ℝ)
    (Y : Word b → Bool) : Prop :=
  ∃ T : PTree (Fin B → Word b), TValid C.width T ∧ T.depth ≤ h ∧
    (∀ p ∈ T.leaves, (pathDomain C free pin Y p.1).Nonempty →
      (pathDomain C free pin Y p.1, p.2) ∈ 𝓛) ∧
    (1 / 2 + δ) * (cube free pin).card ≤
      (((cube free pin).filter fun x =>
        T.pred (fun l i x => C.vals (Y, x) 5 l i) x = C.eval (Y, x)).card : ℝ)

/-- The size of a Hamming ball of radius `t₀ - 1` in the tables:
`∑_{i<t₀} binom(M, i)`. -/
def ballSize (b t₀ : ℕ) : ℕ := ∑ i ∈ range t₀, (2 ^ b).choose i

end Thm12

open Thm12

/-- **Theorem 12, the circuit and the separation bound.** For fixed `λ, Δ > 0`,
`P₀ > λ/2` (and balance constant `C₀`) there are `c > 0` and a wire constant
`C_w` such that for all large `b`, every `A` with `λ ≤ A ≤ b/(2 log b)` and
every `B ≤ C₀ M / b` there is one depth-five circuit of the stated shape with at
most `C_w M J` wires, linear in the table and quadratic in the addresses, such
that for all pins with `a ≥ M / b^A` free bits and every probe allowance `h`
with `p_* = m - 2h ≥ max(m b^(-λ/40), (√2+Δ)√M)`, on every path domain of at
most `h` probes all pairs of tables at distance at least `t₀ = ⌈M/b^(P₀)⌉` have
bias at most `τ = 2^(-c p_*)`. -/
def Theorem12Main : Prop :=
  ∀ lam Δ P0 C₀ : ℝ, 0 < lam → 0 < Δ → lam / 2 < P0 → 0 < C₀ →
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A →
      A ≤ b / (2 * Real.logb 2 b) → ∀ B : ℕ, (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∃ C : Circuit b B 5, Shape C ∧
        (totalWires C : ℝ) ≤ Cw * 2 ^ b * numScales lam A ∧
        LinearInTable C ∧ QuadraticInAddr C ∧ TwoFunctions C ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ free.card →
          ProbeOK lam Δ b free.card h →
          Separated C free pin h (tZero P0 b) ((2 : ℝ) ^ (-(c * pStar lam b free.card h)))

/-- **The list-size consequence.** Fix the pins and suppose the separation
property holds for pairs at distance at least `t₀` with `0 ≤ τ < 1`. If at
least `α 2^M` tables select trees with agreement at least `1/2 + δ`,
`0 < δ ≤ 1/2`, and `4δ² > τ`, then the list has at least
`α 2^M / (∑_{i<t₀} binom(M,i)) · (4δ² - τ)/(1 - τ)` members. -/
def Theorem12Cost : Prop :=
  ∀ (b B : ℕ) (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h t₀ : ℕ) (τ : ℝ), 0 ≤ τ → τ < 1 → Separated C free pin h t₀ τ →
    ∀ (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (α δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → τ < 4 * δ ^ 2 →
      α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) →
      α * 2 ^ 2 ^ b / ballSize b t₀ * ((4 * δ ^ 2 - τ) / (1 - τ)) ≤ 𝓛.card

/-- **"For fixed `α, δ > 0` this is `2^(M-o(M))`."** For fixed `α, δ > 0`,
`P₀ > 0` and every `ε > 0`, for all large `b`: whenever the separation property
holds at distance `t₀ = ⌈M/b^(P₀)⌉` with `τ ≤ 2δ²` and at least `α 2^M` tables
select trees of agreement `1/2 + δ`, the list has at least `2^((1-ε)M)`
members. -/
def Theorem12Budget : Prop :=
  ∀ α δ P0 ε : ℝ, 0 < α → 0 < δ → δ ≤ 1 / 2 → 0 < P0 → 0 < ε →
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (B : ℕ) (C : Circuit b B 5) (free : Finset (Fin B × Fin b))
      (pin : Fin B → Word b) (h : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 2 * δ ^ 2 →
      Separated C free pin h (tZero P0 b) τ →
      ∀ 𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool)),
        α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) →
        (2 : ℝ) ^ ((1 - ε) * 2 ^ b) ≤ 𝓛.card

/-- **The last sentence.** For fixed `λ, Δ > 0` and `A ≥ λ` (so that `J` is a
constant and the wire bound of `Theorem12Main` is linear), for all large `b`:
`A ≤ b/(2 log b)`, every `a ≥ M/b^A` and `h ≤ m/4` satisfy the probe hypothesis
of `Theorem12Main`, and for every fixed `c > 0` the bias `2^(-c p_*)` is below
any fixed `ε > 0`. -/
def Theorem12Regime : Prop :=
  ∀ lam Δ A : ℝ, 0 < lam → 0 < Δ → lam ≤ A → ∀ c ε : ℝ, 0 < c → 0 < ε →
    ∃ b₁ : ℕ, ∀ b ≥ b₁, A ≤ b / (2 * Real.logb 2 b) ∧
      ∀ a h : ℕ, (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ a → 4 * h ≤ mOf lam b a →
        ProbeOK lam Δ b a h ∧ (2 : ℝ) ^ (-(c * pStar lam b a h)) ≤ ε

/-- **Theorem 12** with its consequences. -/
def Theorem12 : Prop :=
  Theorem12Main ∧ Theorem12Cost ∧ Theorem12Budget ∧ Theorem12Regime

end

end SelectiveLookup
