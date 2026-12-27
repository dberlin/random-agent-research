module

public import Circuit

/-!
# Statement of Theorem 6 ("The cost of describing the circuit at depth six")

The paper's text (with `M = 2 ^ b`, `k ≥ 2` a fixed product degree):

> Put `H = ⌊M/√b⌋`, `x₀ = (k! M)^(1/k)`, `d₁ = ⌊(10⁻⁴ M b^0.95)^(1/k)⌋`, `ℓ₂ = b`,
> `ℓ_k = 1` for `k ≥ 3`. A probe reads one actual gate below the output. After
> fixing address coordinates independently of the table, each probe choice
> depends only on the pins, the table and earlier probe answers. At a leaf the
> prediction is a fixed sign function from a table-independent list. A path
> domain is the set of remaining address strings taking a specified branch
> sequence for one fixed table and tree.
>
> **Theorem 6.** For all sufficiently large `b` there is one circuit with
> `O_k(M)` wires in total, consisting of literals, three XOR layers, ANDs of
> fan-in at most `k+1` and an output XOR. Write `P(x,Y)` for its bit. Leave any
> `a` address bits free, put `m = min(a,H)` and allow at most `h` probes per
> path, where `k h ≤ m/2`, `d_* = min(m - k h, d₁) ≥ x₀ + B_k ℓ_k`. Here
> `B_k, c_k > 0` are constants. On every nonempty path domain `A` so obtained,
> simultaneously for all `Y ≠ Y'`,
> `|E_{x ∈ A} (-1)^(P(x,Y)+P(x,Y'))| ≤ τ`, `τ = 2^(-c_k (d_* - x₀))`.
> The average is uniform. Neither comparison table need follow the path. This
> includes the whole free cube. For any fixed `0 < ε ≤ 1`, choosing `1/k < ε`
> covers all `a ≥ M^ε` and `h ≤ m/(2k)`, with `τ = 2^(-Ω_k(d₁))` for
> sufficiently large `b`.

Lean statements in this file:

* `Theorem6Main`: the circuit and the bias bound (everything up to "This
  includes the whole free cube").
* `Theorem6Regime`: the last sentence (a statement about the parameters only,
  so it applies to the one circuit of `Theorem6Main`).
* `Theorem6Cost`: the paragraph "Cost per path" (list size at least
  `α 2^M (4δ²-τ)/(1-τ)`, and at least `α 2^M` for error below `(1-τ)/4`).
* `Theorem6Budget`, `Theorem6Scope`: the quantitative claims of the paragraph
  "Scope of the obstruction" (the pruning scales of Theorem 1 at depth five lie
  in the range of Theorem 6 with `k = 2`, the bias there is
  `2^(-Ω(√M b^0.475))`, and the path budget in nats is at least `M ln 2 - O(1)`).
* `Theorem6`: the conjunction.

Modelling choices, all recorded here.

* The circuit is a `Circuit b B 6` of `Circuit.lean`. No extension of the model
  is needed: a literal is a unary layer-1 gate, an XOR is the symmetric rule
  "the number of ones is odd", an AND of fan-in `n` is the symmetric rule "the
  number of ones is `n`". `Thm6.Shape` also demands that there are no skips
  (every wire goes to the next layer), which is stronger than the paper asks.
* "Wires in total" counts every pin of every gate, including the literal pins
  of layer 1 and the wires into the output (`Thm6.totalWires`).
* The constants `B_k, c_k` and the wire constant may depend on `k` and on the
  upper balance constant `C₀` of the model (`B ≤ C₀ M / b`); the paper fixes
  `c₀, C₀` once and for all. No lower bound on `B` is assumed.
* Pins: a set `free` of address bits (`a = free.card`) and an arbitrary
  assignment `pin` of the others. `Thm6.cube free pin` is the free cube.
* Path domains. For one fixed table `Y₀` a tree is an adaptive decision tree
  whose nodes read gates below the output. The set of address strings taking
  one branch sequence is the set of `x` in the cube at which the gates
  `(l₁,i₁),…,(l_t,i_t)` read along that branch take the prescribed values,
  `t ≤ h`; conversely every such list of gates and values is a branch of the
  tree that reads these gates in this order. So a path domain is
  `Thm6.pathDomain C free pin Y₀ ps` for a list `ps` of at most `h` probes with
  answers, and "every path domain" is the quantification over `Y₀` and `ps`.
  The empty list gives the whole free cube. The bound for an empty domain is
  trivial (`Finset.expect` over the empty set is `0`), so nonemptiness is not
  assumed.
* `Thm6.TwoFunctions` is the structural remark of "Scope of the obstruction"
  that every gate below the output induces at most two address functions as
  the table varies; it is asserted of the circuit in `Theorem6Main`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

/-! ### Parameters -/

/-- `H = ⌊M / √b⌋`. -/
def capH (b : ℕ) : ℕ := ⌊(2 : ℝ) ^ b / Real.sqrt b⌋₊

/-- `x₀ = (k! M)^(1/k)`. -/
def x0 (k b : ℕ) : ℝ := ((k.factorial : ℝ) * 2 ^ b) ^ ((1 : ℝ) / k)

/-- `d₁ = ⌊(10⁻⁴ M b^0.95)^(1/k)⌋`. -/
def d1 (k b : ℕ) : ℕ :=
  ⌊((1 / 10000 : ℝ) * 2 ^ b * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k)⌋₊

/-- `ℓ₂ = b` and `ℓ_k = 1` for `k ≥ 3`. -/
def ell (k b : ℕ) : ℝ := if k = 2 then (b : ℝ) else 1

/-- `m = min(a, H)`. -/
def mOf (b a : ℕ) : ℕ := min a (capH b)

/-- `d_* = min(m - k h, d₁)` for `a` free bits and `h` probes. -/
def dStar (k b a h : ℕ) : ℝ := min ((mOf b a : ℝ) - (k : ℝ) * h) (d1 k b)

/-- `τ = 2^(-c (d_* - x₀))`. -/
def tau (k b a h : ℕ) (c : ℝ) : ℝ := (2 : ℝ) ^ (-(c * (dStar k b a h - x0 k b)))

/-! ### The shape of the circuit -/

variable {b B : ℕ}

/-- The gate is an XOR of its pins: the symmetric rule "the number of ones is odd". -/
def IsXor (G : UpperGate) : Prop := G.rule = Rule.symmetric fun n => decide (n % 2 = 1)

/-- The gate is the AND of its pins: the symmetric rule "all pins are one". -/
def IsAnd (G : UpperGate) : Prop := G.rule = Rule.symmetric fun n => decide (n = G.pins.length)

/-- Literals, three XOR layers, ANDs of fan-in at most `k + 1`, an output XOR;
no skips. Layers are numbered from `0` as in `Circuit`. -/
structure Shape (k : ℕ) (C : Circuit b B 6) : Prop where
  wf : C.WF
  literal : ∀ i < C.width 0, (C.bottom i).lits.length = 1
  xor : ∀ j, 1 ≤ j → j ≤ 3 → ∀ i < C.width j, IsXor (C.upper j i)
  and : ∀ i < C.width 4, IsAnd (C.upper 4 i) ∧ (C.upper 4 i).pins.length ≤ k + 1
  out : IsXor (C.upper 5 0)
  noSkip : ∀ j, 1 ≤ j → j < 6 → ∀ i < C.width j, ∀ l i' neg,
    Pin.wire l i' neg ∈ (C.upper j i).pins → l + 1 = j

/-- All wires: the literal pins of layer 1 and every pin of every higher gate,
the output included. -/
def totalWires (C : Circuit b B 6) : ℕ :=
  (∑ i ∈ range (C.width 0), (C.bottom i).lits.length) +
    ∑ j ∈ Icc 1 5, ∑ i ∈ range (C.width j), (C.upper j i).pins.length

/-- Every gate below the output induces at most two functions of the addresses
as the table varies. -/
def TwoFunctions (C : Circuit b B 6) : Prop :=
  ∀ l < 5, ∀ i < C.width l, ∃ f g : (Fin B → Word b) → Bool,
    ∀ Y : Word b → Bool, (fun x => C.vals (Y, x) 6 l i) = f ∨ (fun x => C.vals (Y, x) 6 l i) = g

/-! ### Pins, probes and path domains -/

/-- The free cube: address strings that agree with `pin` at every address bit
outside `free`. -/
def cube (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) : Finset (Fin B → Word b) :=
  univ.filter fun x => ∀ p, p ∉ free → x p.1 p.2 = pin p.1 p.2

/-- A probe with its answer: gate `idx` of layer `layer` (numbered from `0`)
has value `ans`. -/
abbrev Probe := ℕ × ℕ × Bool

/-- The probes read actual gates below the output. -/
def ProbesValid (C : Circuit b B 6) (ps : List Probe) : Prop :=
  ∀ p ∈ ps, p.1 < 5 ∧ p.2.1 < C.width p.1

/-- The address strings of the free cube that take the branch sequence `ps`
when the table is `Y₀`. -/
def pathDomain (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (Y₀ : Word b → Bool) (ps : List Probe) : Finset (Fin B → Word b) :=
  (cube free pin).filter fun x => ∀ p ∈ ps, C.vals (Y₀, x) 6 p.1 p.2.1 = p.2.2

/-- `|E_{x ∈ A} (-1)^(P(x,Y) + P(x,Y'))|`, the average uniform on `A`. -/
def pairBias (C : Circuit b B 6) (A : Finset (Fin B → Word b)) (Y Y' : Word b → Bool) : ℝ :=
  |A.expect fun x => tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x))|

/-- The separation property with these pins: on every path domain of at most
`h` probes (for any table `Y₀` and any branch sequence), all pairs of distinct
tables have bias at most `τ`. -/
def Separated (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h : ℕ) (τ : ℝ) : Prop :=
  ∀ (Y₀ : Word b → Bool) (ps : List Probe), ProbesValid C ps → ps.length ≤ h →
    ∀ Y Y' : Word b → Bool, Y ≠ Y' → pairBias C (pathDomain C free pin Y₀ ps) Y Y' ≤ τ

/-! ### Probe trees and lists (for "Cost per path") -/

/-- An adaptive probe tree: a node reads a gate and branches on its value; a
leaf carries a prediction. -/
inductive PTree (X : Type) : Type
  | leaf (f : X → Bool)
  | node (l i : ℕ) (t0 t1 : PTree X)

namespace PTree

variable {X : Type}

/-- The largest number of probes on a path. -/
def depth : PTree X → ℕ
  | leaf _ => 0
  | node _ _ t0 t1 => max t0.depth t1.depth + 1

/-- Every probe reads an actual gate below the output; `w` is the width function. -/
def Valid (w : ℕ → ℕ) : PTree X → Prop
  | leaf _ => True
  | node l i t0 t1 => l < 5 ∧ i < w l ∧ t0.Valid w ∧ t1.Valid w

/-- The prediction of the tree at `x` when gate `(l, i)` has value `g l i x`. -/
def pred (g : ℕ → ℕ → X → Bool) : PTree X → X → Bool
  | leaf f, x => f x
  | node l i t0 t1, x => if g l i x then t1.pred g x else t0.pred g x

/-- The leaves with their branch sequences and predictions. -/
def leaves : PTree X → List (List Probe × (X → Bool))
  | leaf f => [([], f)]
  | node l i t0 t1 =>
    (t0.leaves.map fun p => ((l, i, false) :: p.1, p.2)) ++
      (t1.leaves.map fun p => ((l, i, true) :: p.1, p.2))

end PTree

/-- Table `Y` selects a tree of at most `h` probes per path, all of whose
nonempty leaves (path domain, prediction) are in the list `𝓛`, and which
predicts the circuit bit with agreement at least `1/2 + δ` on the free cube. -/
def Selects (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ)
    (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (δ : ℝ)
    (Y : Word b → Bool) : Prop :=
  ∃ T : PTree (Fin B → Word b), T.Valid C.width ∧ T.depth ≤ h ∧
    (∀ p ∈ T.leaves, (pathDomain C free pin Y p.1).Nonempty →
      (pathDomain C free pin Y p.1, p.2) ∈ 𝓛) ∧
    (1 / 2 + δ) * (cube free pin).card ≤
      (((cube free pin).filter fun x =>
        T.pred (fun l i x => C.vals (Y, x) 6 l i) x = C.eval (Y, x)).card : ℝ)

end Thm6

open Thm6

/-- **Theorem 6, the circuit and the bias bound.** For every product degree
`k ≥ 2` (and balance constant `C₀`) there are constants `B_k, c_k > 0` and a
wire constant `C_w` such that for all sufficiently large `b` and every number
`B ≤ C₀ M / b` of addresses there is one depth-six circuit of the stated shape
with at most `C_w M` wires in total, such that: for every set of free address
bits (`a` of them), every assignment of the others, and every `h` with
`k h ≤ m/2` and `d_* ≥ x₀ + B_k ℓ_k`, on every path domain of at most `h`
probes, all pairs of distinct tables have bias at most `τ = 2^(-c_k (d_* - x₀))`. -/
def Theorem6Main : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∃ C : Circuit b B 6, Shape k C ∧ (totalWires C : ℝ) ≤ Cw * 2 ^ b ∧ TwoFunctions C ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          2 * ((k : ℝ) * h) ≤ mOf b free.card →
          x0 k b + Bk * ell k b ≤ dStar k b free.card h →
          Separated C free pin h (tau k b free.card h ck)

/-- **Theorem 6, last sentence.** For fixed `0 < ε ≤ 1` and `1/k < ε`, for all
large `b`, every `a ≥ M^ε` and `h ≤ m/(2k)` satisfy the hypotheses of
`Theorem6Main` (whatever the constants `B_k, c_k`), and `τ ≤ 2^(-c' d₁)`. -/
def Theorem6Regime : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ Bk > (0 : ℝ), ∀ ck > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1 / (k : ℝ) < ε →
    ∃ c' > (0 : ℝ), ∃ b₁ : ℕ, ∀ b ≥ b₁, ∀ a h : ℕ,
      ((2 : ℝ) ^ b) ^ ε ≤ a → 2 * ((k : ℝ) * h) ≤ mOf b a →
      x0 k b + Bk * ell k b ≤ dStar k b a h ∧
        tau k b a h ck ≤ (2 : ℝ) ^ (-(c' * d1 k b))

/-- **Cost per path.** Fix the pins and suppose the separation property holds
with `0 ≤ τ < 1` for at most `h` probes. Let `𝓛` be a table-independent list
of domain and prediction pairs.

1. If at least `α 2^M` tables select trees with agreement at least `1/2 + δ`,
   `0 < δ ≤ 1/2`, and `4δ² > τ`, then `|𝓛| ≥ α 2^M (4δ² - τ)/(1 - τ)`.
2. If at least `α 2^M` tables select trees with error strictly below
   `(1 - τ)/4` (agreement `1/2 + δ` with `1/2 - δ < (1-τ)/4`), then
   `|𝓛| ≥ α 2^M`. -/
def Theorem6Cost : Prop :=
  ∀ (b B : ℕ) (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h : ℕ) (τ : ℝ), 0 ≤ τ → τ < 1 → Separated C free pin h τ →
    ∀ (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (α δ : ℝ),
      0 < δ → δ ≤ 1 / 2 →
      α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) →
      (τ < 4 * δ ^ 2 → α * 2 ^ 2 ^ b * (4 * δ ^ 2 - τ) / (1 - τ) ≤ 𝓛.card) ∧
      (1 / 2 - δ < (1 - τ) / 4 → α * 2 ^ 2 ^ b ≤ 𝓛.card)

/-- **Path budget in nats** ("Scope of the obstruction"). At constant positive
agreement advantage `δ` on a constant fraction `α` of tables, once
`τ ≤ 2δ²` the log of the list size is at least `M ln 2 - K`, with `K`
depending only on `α, δ`. -/
def Theorem6Budget : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → δ ≤ 1 / 2 → ∃ K : ℝ,
    ∀ (b B : ℕ) (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
      (h : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 2 * δ ^ 2 → Separated C free pin h τ →
      ∀ 𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool)),
        α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) →
        2 ^ b * Real.log 2 - K ≤ Real.log 𝓛.card

/-- **The pruning scales** ("Scope of the obstruction"). With `K = M / 2^r`
sampled blocks, `20 log b ≤ r ≤ b/32`, `a = ⌊(1-2β)K⌋ ⌊b/8⌋` free bits and
`h ≤ C_h K log b / b⁴` probes: for all large `b`, `a < H`, `a - 2h ≥ d₁`
(for `k = 2`), the hypotheses of `Theorem6Main` hold with `k = 2`, and
`τ ≤ 2^(-c' √M b^0.475)`. -/
def Theorem6Scope : Prop :=
  ∀ Bk > (0 : ℝ), ∀ ck > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → β < 1 / 2 → ∀ Ch : ℝ, 0 < Ch →
    ∃ c' > (0 : ℝ), ∃ b₁ : ℕ, ∀ b ≥ b₁, ∀ r : ℕ, 20 * Real.logb 2 b ≤ r → (r : ℝ) ≤ b / 32 →
      ∀ a h : ℕ, a = ⌊(1 - 2 * β) * 2 ^ (b - r)⌋₊ * (b / 8) →
        (h : ℝ) ≤ Ch * 2 ^ (b - r) * Real.logb 2 b / (b : ℝ) ^ 4 →
        a < capH b ∧ (d1 2 b : ℝ) ≤ (a : ℝ) - 2 * h ∧
          2 * ((2 : ℝ) * h) ≤ mOf b a ∧
          x0 2 b + Bk * ell 2 b ≤ dStar 2 b a h ∧
          tau 2 b a h ck ≤
            (2 : ℝ) ^ (-(c' * (Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ))))

/-- **Theorem 6** with its accompanying quantitative paragraphs. -/
def Theorem6 : Prop :=
  Theorem6Main ∧ Theorem6Regime ∧ Theorem6Cost ∧ Theorem6Budget ∧ Theorem6Scope

end

end SelectiveLookup
