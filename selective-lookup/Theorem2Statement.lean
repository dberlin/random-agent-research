module

public import Wires

/-!
# Statement of Theorem 2

Paper, "Model and results": write `P` for the penultimate layer and `U` for
layer 2; at depth five write `V` for layer 3. Put

`R = ∑_{u ∈ U} deg_P(u)`, `S₂ = ∑_{u ∈ U} (deg_V(u) + deg_P(u))`,
`S₃ = ∑_{v ∈ V} deg_P(v)`,

using `R` at depth four and `S₂, S₃` at depth five. Degrees to a layer count
wires, not distinct neighbors, and none of them charges a wire to the output.

**Theorem 2.** Fix `0 < a < c < 1`. Suppose `L ≤ τ M` for a sufficiently small
absolute `τ > 0`. If `Corr(C) ≥ exp(-M^a)`, then at depth four
`W₁ (b M^(c-1) + ln(1 + R/M)) = Ω(M b)`, and at depth five, putting
`s = log b + log(1 + S₂/M)`, `W₁ + S₃ = Ω(M (1 + log(1 + b/s)))`. In fact
`W₁ = Ω(M)` at either depth, independently of the upper wires.

Layers are numbered from `0` in Lean: the paper's layer 1 is layer `0`, `U` is
layer `1`, `V` is layer `2` at depth five, and `P` is layer `d - 2`. The model
(`Circuit`, `WF`, `GroupOrderLe`, `outWires`, `outputCost`, `corr`) is that of
`Circuit.lean`, exactly as for Theorem 1; `M = 2 ^ b`, `c₀ M / b ≤ B ≤ C₀ M / b`,
and `q` bounds the orders of the groups of the group tests.

Translation of the asymptotic notation. The constant `τ` is absolute: it is
quantified before everything else. For every choice of the fixed parameters
`a, c, c₀, C₀, q` there are a constant `κ > 0` (the constant in `Ω`) and a
threshold `b₀` such that the inequality holds with `κ` for every `b ≥ b₀`,
every admissible `B` and every circuit satisfying the hypotheses.

The three assertions are `Theorem2Depth4At τ`, `Theorem2Depth5At τ` and
`Theorem2LinearAt τ`; `Theorem2` says that one `τ > 0` serves all three.
The depth-five and the linear assertions do not involve `c`, so they are stated
for every `0 < a < 1`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

variable {b B d : ℕ}

/-- The number of wires, with multiplicity, from the gates of layer `l` into
later layers other than the output layer: `∑_g degTo C l g`, where `degTo C l g`
(`Wires.lean`) counts the pins `Pin.wire l g _` of the gates of the layers
`l + 1, ..., d - 2`.

* depth four, `l = 1`: `R = ∑_{u ∈ U} deg_P(u)` (wires from layer `1` to layer `2 = P`);
* depth five, `l = 1`: `S₂ = ∑_{u ∈ U} (deg_V(u) + deg_P(u))` (wires from layer
  `1` to layers `2 = V` and `3 = P`);
* depth five, `l = 2`: `S₃ = ∑_{v ∈ V} deg_P(v)` (wires from layer `2` to layer `3 = P`). -/
def reach (C : Circuit b B d) (l : ℕ) : ℕ := ∑ g ∈ range (C.width l), degTo C l g

/-- **Theorem 2, depth four**, for a given output proviso constant `τ`.

Paper: fix `0 < a < c < 1`; if `L ≤ τ M` and `Corr(C) ≥ exp(-M^a)` then
`W₁ (b M^(c-1) + ln(1 + R/M)) = Ω(M b)`.

* `W₁` is `C.outWires 0`, `R` is `reach C 1`, `L` is `C.outputCost`, `M = 2 ^ b`;
* `Ω(M b)`: there are `κ > 0` and `b₀`, depending only on `a, c, c₀, C₀, q`, with
  `κ M b ≤ W₁ (b M^(c-1) + ln(1 + R/M))` for all `b ≥ b₀`. -/
def Theorem2Depth4At (τ : ℝ) : Prop :=
  ∀ a c c₀ C₀ : ℝ, 0 < a → a < c → c < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 4, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ τ * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * b ≤
          (C.outWires 0 : ℝ) *
            (b * ((2 : ℝ) ^ b) ^ (c - 1) + Real.log (1 + (reach C 1 : ℝ) / 2 ^ b))

/-- **Theorem 2, depth five**, for a given output proviso constant `τ`.

Paper: if `L ≤ τ M` and `Corr(C) ≥ exp(-M^a)` then, putting
`s = log b + log(1 + S₂/M)`, `W₁ + S₃ = Ω(M (1 + log(1 + b/s)))`. Logs are
binary.

* `W₁` is `C.outWires 0`, `S₂` is `reach C 1`, `S₃` is `reach C 2`;
* `Ω`: there are `κ > 0` and `b₀`, depending only on `a, c₀, C₀, q`, with
  `κ M (1 + log(1 + b/s)) ≤ W₁ + S₃` for all `b ≥ b₀`. -/
def Theorem2Depth5At (τ : ℝ) : Prop :=
  ∀ a c₀ C₀ : ℝ, 0 < a → a < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ τ * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b *
            (1 + Real.logb 2 (1 + (b : ℝ) /
              (Real.logb 2 b + Real.logb 2 (1 + (reach C 1 : ℝ) / 2 ^ b)))) ≤
          (C.outWires 0 : ℝ) + (reach C 2 : ℝ)

/-- **Theorem 2, the linear bound**, for a given output proviso constant `τ`.

Paper: "In fact `W₁ = Ω(M)` at either depth, independently of the upper wires",
under the same hypotheses `L ≤ τ M` and `Corr(C) ≥ exp(-M^a)`. -/
def Theorem2LinearAt (τ : ℝ) : Prop :=
  ∀ a c₀ C₀ : ℝ, 0 < a → a < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ d : ℕ, d = 4 ∨ d = 5 → ∀ C : Circuit b B d, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ τ * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b ≤ (C.outWires 0 : ℝ)

/-- **Theorem 2, depth four**: some absolute `τ > 0` works. -/
def Theorem2Depth4 : Prop := ∃ τ > (0 : ℝ), Theorem2Depth4At τ

/-- **Theorem 2, depth five**: some absolute `τ > 0` works. -/
def Theorem2Depth5 : Prop := ∃ τ > (0 : ℝ), Theorem2Depth5At τ

/-- **Theorem 2, the linear bound**: some absolute `τ > 0` works. -/
def Theorem2Linear : Prop := ∃ τ > (0 : ℝ), Theorem2LinearAt τ

/-- **Theorem 2**: one absolute `τ > 0` serves the three assertions. -/
def Theorem2 : Prop :=
  ∃ τ > (0 : ℝ), Theorem2Depth4At τ ∧ Theorem2Depth5At τ ∧ Theorem2LinearAt τ

end

end SelectiveLookup
