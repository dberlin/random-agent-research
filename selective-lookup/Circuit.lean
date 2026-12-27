module

public import PathMoment

/-!
# The circuit model of "Model and results"

There are `M = 2 ^ b` table bits, indexed by the binary words of length `b`,
and `B` addresses of `b` bits each. A circuit has `d` layers and one output in
the last layer, with arbitrary fan-in, fan-out and sharing.

* Layer 1 consists of AND and OR gates on literals.
* Each higher gate is a real threshold of an affine form, an arbitrary Boolean
  function of the number of ones on its input wires, or a membership test
  `c + ∑ a_j v_j ∈ S` in a finite abelian group.

Input pins of higher gates are constants or wires from gates of earlier layers,
possibly complemented, with repetition and skips allowed. A direct literal
entering a higher layer is a wire from a unary layer-1 gate, as in the paper.

`W_j` counts all outgoing wire occurrences from layer `j`, and
`W = W_1 + ... + W_{d-2}`. Literal pins entering layer 1 and wires from the
penultimate layer to the output are not counted.

This file gives the definitions and the statement of Theorem 1. The proofs are
`theorem1_depth4` in `Depth4.lean` and `theorem1_depth5` in `Depth5.lean`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

/-- A binary word of length `b`: a table index, or one address. -/
abbrev Word (b : ℕ) := Fin b → Bool

/-- An input: the table and the `B` addresses. All `2 ^ b + B * b` bits are
independent and fair under the uniform distribution on this type. -/
abbrev LookupInput (b B : ℕ) := (Word b → Bool) × (Fin B → Word b)

/-- An input variable. -/
inductive Var (b B : ℕ) : Type
  | table (u : Word b)
  | addr (i : Fin B) (j : Fin b)

/-- The value of a variable. -/
def Var.val {b B : ℕ} : Var b B → LookupInput b B → Bool
  | .table u, x => x.1 u
  | .addr i j, x => x.2 i j

/-- A layer-1 gate: an AND or an OR of literals. A literal is a variable with a
flag for complementation. -/
structure BottomGate (b B : ℕ) : Type where
  isAnd : Bool
  lits : List (Var b B × Bool)

/-- The value of a layer-1 gate. -/
def BottomGate.val {b B : ℕ} (G : BottomGate b B) (x : LookupInput b B) : Bool :=
  if G.isAnd then G.lits.all fun l => l.1.val x != l.2
  else G.lits.any fun l => l.1.val x != l.2

/-- An input pin of a higher gate: a constant, or a wire from gate `idx` of an
earlier layer `layer` (layers are numbered from `0` here), complemented when
`neg` is set. -/
inductive Pin : Type
  | const (v : Bool)
  | wire (layer idx : ℕ) (neg : Bool)

/-- The rule of a higher gate with `n` input pins. -/
inductive Rule (n : ℕ) : Type 1
  /-- `∑ w_j v_j ≥ θ` with arbitrary real coefficients. -/
  | threshold (w : Fin n → ℝ) (θ : ℝ)
  /-- An arbitrary Boolean function of the number of ones. -/
  | symmetric (f : ℕ → Bool)
  /-- `c + ∑ a_j v_j ∈ S` in a finite abelian group. -/
  | group (G : Type) (inst : AddCommGroup G) (fin : Fintype G) (c : G) (a : Fin n → G) (S : Set G)

open scoped Classical in
/-- The value of a rule on its pin values. -/
def Rule.val {n : ℕ} : Rule n → (Fin n → Bool) → Bool
  | .threshold w θ, v => decide (θ ≤ ∑ j, if v j then w j else 0)
  | .symmetric f, v => f (univ.filter fun j => v j = true).card
  | .group _ _ _ c a S, v => decide (c + ∑ j, (if v j then a j else 0) ∈ S)

/-- The order of the group of a group test is at most `q`. No condition on the
other rules. -/
def Rule.OrderLe {n : ℕ} (q : ℕ) : Rule n → Prop
  | .group G _ _ _ _ _ => Fintype.card G ≤ q
  | _ => True

/-- A higher gate. -/
structure UpperGate : Type 1 where
  pins : List Pin
  rule : Rule pins.length

/-- The value of a pin, given the values of the gates of the earlier layers. -/
def Pin.val (prev : ℕ → ℕ → Bool) : Pin → Bool
  | .const v => v
  | .wire l i neg => prev l i != neg

/-- The value of a higher gate, given the values of the gates of the earlier layers. -/
def UpperGate.val (G : UpperGate) (prev : ℕ → ℕ → Bool) : Bool :=
  G.rule.val fun j => (G.pins.get j).val prev

/-- A circuit with `d` layers. Layer `j` (numbered from `0`) has `width j`
gates. `bottom i` is gate `i` of layer `0` and `upper j i` is gate `i` of layer
`j` for `1 ≤ j < d`. -/
structure Circuit (b B d : ℕ) : Type 1 where
  width : ℕ → ℕ
  bottom : ℕ → BottomGate b B
  upper : ℕ → ℕ → UpperGate

namespace Circuit

variable {b B d : ℕ}

/-- The layered structure: at least two layers, a single output gate in the
last layer, and every wire comes from an existing gate of an earlier layer. -/
structure WF (C : Circuit b B d) : Prop where
  two_le : 2 ≤ d
  output : C.width (d - 1) = 1
  wires : ∀ j, 1 ≤ j → j < d → ∀ i < C.width j, ∀ l i' neg,
    Pin.wire l i' neg ∈ (C.upper j i).pins → l < j ∧ i' < C.width l

/-- The group of every group test has order at most `q`. -/
def GroupOrderLe (C : Circuit b B d) (q : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < d → ∀ i < C.width j, (C.upper j i).rule.OrderLe q

/-- `vals C x j l i` is the value of gate `i` of layer `l` when `l < j`. -/
def vals (C : Circuit b B d) (x : LookupInput b B) : ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ => false
  | j + 1 => fun l i =>
    if l < j then C.vals x j l i
    else if l = j then
      (if j = 0 then (C.bottom i).val x else (C.upper j i).val (C.vals x j))
    else false

/-- The output bit. -/
def eval (C : Circuit b B d) (x : LookupInput b B) : Bool := C.vals x d (d - 1) 0

/-- `W_j`: the number of wire occurrences leaving layer `l`, skips included. -/
def outWires (C : Circuit b B d) (l : ℕ) : ℕ :=
  ∑ j ∈ (range d).filter (1 ≤ ·), ∑ i ∈ range (C.width j),
    ((C.upper j i).pins.filter fun p =>
      match p with
      | .wire l' _ _ => l' == l
      | .const _ => false).length

/-- `W = W_1 + ... + W_{d-2}`: wires leaving any layer below the penultimate one. -/
def wires (C : Circuit b B d) : ℕ := ∑ l ∈ range (d - 2), C.outWires l

/-- The fan-in of the output gate, counted with multiplicity. -/
def outputFanIn (C : Circuit b B d) : ℕ :=
  ((C.upper (d - 1) 0).pins.filter fun p =>
    match p with
    | .wire _ _ _ => true
    | .const _ => false).length

/-- `L = ln (1 + F_*)` for a symmetric output of fan-in `F_*`, and `0` for a
threshold or group output. -/
def outputCost (C : Circuit b B d) : ℝ :=
  match (C.upper (d - 1) 0).rule with
  | .symmetric _ => Real.log (1 + C.outputFanIn)
  | _ => 0

/-- The absolute correlation with the parity of the lookups,
`|E [(-1)^{C(Y,X)} ∏ᵢ (-1)^{Y_{Xᵢ}}]|` under the uniform distribution. -/
def corr (C : Circuit b B d) : ℝ :=
  |Finset.expect (univ : Finset (LookupInput b B)) fun x =>
    tableSign (C.eval x) * ∏ i, tableSign (x.1 (x.2 i))|

theorem corr_le_one (C : Circuit b B d) : C.corr ≤ 1 := by
  unfold corr
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
  have h (c : Bool) : |tableSign c| = 1 := by cases c <;> simp [tableSign]
  rw [abs_mul, abs_prod]
  simp [h]

end Circuit

/-- **Statement of Theorem 1, depth four** (proved as `theorem1_depth4`). Fix
`0 < ε, η < 1`, the balance constants `c₀, C₀` and the group order bound `q`.
There are `ζ > 0` and `κ > 0` such that for all large `b`, every depth-4
circuit with `L ≤ (1 - η) M ln 2` and `W ≤ ζ M b / log b` has correlation at
most `exp (-κ M ^ (1 - ε))`. Here `M = 2 ^ b` and `c₀ M / b ≤ B ≤ C₀ M / b`. -/
def Theorem1Depth4 : Prop :=
  ∀ ε η c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 4, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.wires : ℝ) ≤ ζ * 2 ^ b * b / Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * ((2 : ℝ) ^ b) ^ (1 - ε))

/-- **Statement of Theorem 1, depth five** (proved as `theorem1_depth5`): the same with
`W ≤ ζ M log b` and correlation at most `exp (-κ M / 2 ^ (b ^ ε))`. -/
def Theorem1Depth5 : Prop :=
  ∀ ε η c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.wires : ℝ) ≤ ζ * 2 ^ b * Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε))

end

end SelectiveLookup
