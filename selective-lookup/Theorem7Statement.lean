module

public import Circuit

/-!
# Statement of Theorem 7 and of "Entropy and sharpness"

Paper, section "Shared information and linear wires". Take arbitrary functions
`u(X)` of the addresses and `v(Y)` of the table into an abelian group, and give
the circuit the total `w = u(X) + v(Y)`. For each possible total there is a
separate circuit `C_w` of the model (`Circuit.lean`); even the topology can
change. `W` and `L` are bounded separately for each circuit; the encoder and the
selection of the circuit are free. `p_w` is the probability of the total.

**Theorem 7.** Fix `C, ε > 0` and `0 < η < 1`.
(i) At depth four with `W ≤ C M` and `L = O(M / b^ε)` there is `c > 0` with
`|E[1[u(X)+v(Y)=w] C_w F]| ≤ min(p_w, K₀)`, `K₀ = exp(-c B log b)`.
(ii) The same holds at depth five if each gate in `U` has at most a fixed number
of distinct neighbors in `V` (no restriction on multiplicities beyond the wire
budget). In particular the depth-four conclusion always holds for linear
*total* wires.
(iii) At depth four with `W ≤ C M` but only `L ≤ (1 - η) M ln 2` the conclusion
holds with `K₀ = exp(-c B)`.
(iv) At unrestricted depth five under the latter hypotheses it holds with
`K₀ = exp(-c M / (b^J (log b)^(J-1)))` for some fixed power of two `J ≥ 1`.
Constants may depend on the fixed model and budget parameters.

## Translation

* Layers are numbered from `0` in Lean: `U` (the paper's layer 2) is layer `1`,
  `V` (layer 3) is layer `2`. `M = 2 ^ b`, `c₀ M / b ≤ B ≤ C₀ M / b`, and `q`
  bounds the orders of the groups of the group tests (`GroupOrderLe`).
* The group `G` is an arbitrary additive commutative group (any universe, no
  finiteness or other condition), `u : (Fin B → Word b) → G`,
  `v : (Word b → Bool) → G` are arbitrary, and `Cf : G → Circuit b B d` is an
  arbitrary family. For a total `w` the hypotheses are imposed on `Cf w` only,
  which is the strongest reading of "bound `W` and `L` separately for each
  circuit".
* `Thm7.term u v (Cf w) w = |E[1[u(X)+v(Y)=w] (-1)^{C_w(Y,X)} F(Y,X)]|` and
  `Thm7.prob u v w = p_w`, under the uniform distribution on table and
  addresses (`LookupInput`).
* "Constants may depend on the fixed model and budget parameters": for every
  choice of `C, ε, C_L, η, c₀, C₀, q` (and of the neighbor bound `d₁` in (ii))
  there are `c > 0` (and `J` in (iv)) and `b₀` such that the bound holds for all
  `b ≥ b₀`, all admissible `B`, all `G, u, v`, all circuit families and all
  totals `w`. `L = O(M / b^ε)` is the hypothesis `L ≤ C_L M / b^ε` for an
  arbitrary fixed `C_L`. `log` is the natural logarithm (a change of base is
  absorbed in `c`).
* "Distinct neighbors in `V`" of a gate `g` of `U`: the gates of layer `2` having
  at least one pin that is a wire from `g` (`Thm7.nbrCount`).
* "Linear total wires": all wire occurrences, including the literal pins
  entering layer 1 and the wires into the output, number at most `C M`
  (`Thm7.totalWires`).

**Entropy and sharpness.** Let `r` be the absolute correlation of the selected
circuit (`Thm7.selCorr`) and `H(w)` the Shannon entropy of the total in bits
(`Thm7.msgEntropy`). Constant advantage at linear total cost at depth four
needs `Ω(B log b)` bits of Shannon entropy (`Theorem7EntropyLower`). This is
sharp: sending the odd set of the addresses, a sum of single-address
contributions `u(X) = ∑ᵢ e_{Xᵢ}` in `(ZMod 2)^M` with `v = 0`, circuits with
linear total wires (unary copies and a symmetric parity output) have
correlation one, and the entropy is at most `B log(e M / B)`
(`Theorem7EntropyUpper`). `Theorem7Entropy` is the conjunction.

The fractional symmetric-output construction (covering family of `exp(O(B))`
label sets) is `Theorem7FracSharp`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

namespace Thm7

variable {b B d : ℕ}

open scoped Classical in
/-- `p_w`: the probability that `u(X) + v(Y) = w`. -/
def prob {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (w : G) : ℝ :=
  Finset.expect (univ : Finset (LookupInput b B)) fun x => if u x.2 + v x.1 = w then 1 else 0

open scoped Classical in
/-- `|E[1[u(X)+v(Y)=w] (-1)^{C(Y,X)} ∏ᵢ (-1)^{Y(Xᵢ)}]|`. -/
def term {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (C : Circuit b B d) (w : G) : ℝ :=
  |Finset.expect (univ : Finset (LookupInput b B)) fun x =>
    (if u x.2 + v x.1 = w then 1 else 0) *
      (tableSign (C.eval x) * ∏ i, tableSign (x.1 (x.2 i)))|

open scoped Classical in
/-- The number of distinct neighbors in layer `2` (the paper's `V`) of gate `g`
of layer `1` (the paper's `U`). -/
def nbrCount (C : Circuit b B d) (g : ℕ) : ℕ :=
  ((range (C.width 2)).filter fun i => ∃ neg, Pin.wire 1 g neg ∈ (C.upper 2 i).pins).card

/-- Every gate of layer `1` has at most `d₁` distinct neighbors in layer `2`. -/
def BoundedReach (C : Circuit b B d) (d₁ : ℕ) : Prop :=
  ∀ g < C.width 1, nbrCount C g ≤ d₁

/-- The literal pins entering layer 1. -/
def literalPins (C : Circuit b B d) : ℕ := ∑ i ∈ range (C.width 0), (C.bottom i).lits.length

/-- All wires: the literal pins entering layer 1 and every wire occurrence
between gates, including the wires into the output. -/
def totalWires (C : Circuit b B d) : ℕ := literalPins C + ∑ l ∈ range (d - 1), C.outWires l

/-- The absolute correlation of the selected circuit: the circuit `Cf w` for the
actual total `w = u(X) + v(Y)` predicts the parity of the lookups. -/
def selCorr {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (Cf : G → Circuit b B d) : ℝ :=
  |Finset.expect (univ : Finset (LookupInput b B)) fun x =>
    tableSign ((Cf (u x.2 + v x.1)).eval x) * ∏ i, tableSign (x.1 (x.2 i))|

open scoped Classical in
/-- The Shannon entropy in bits of the total `w = u(X) + v(Y)`. The sum is over
the finitely many values taken. -/
def msgEntropy {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G)
    (v : (Word b → Bool) → G) : ℝ :=
  ∑ w ∈ (univ : Finset (LookupInput b B)).image (fun x => u x.2 + v x.1),
    -(prob u v w) * Real.logb 2 (prob u v w)

/-- The odd-set encoder: a sum of single-address contributions, the unit vector
of each address in `(ZMod 2)^M`. -/
def oddEnc (X : Fin B → Word b) : Word b → ZMod 2 := ∑ i, Pi.single (X i) 1

end Thm7

open Thm7

universe uG

/-- **Theorem 7 (i).** Depth four, `W ≤ C M`, `L ≤ C_L M / b^ε`:
`|E[1[u+v=w] C_w F]| ≤ min(p_w, exp(-c B log b))`. -/
def Theorem7Depth4 : Prop :=
  ∀ Cw ε CL c₀ C₀ : ℝ, 0 < ε → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 4) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q →
        ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        (Cf w).outputCost ≤ CL * 2 ^ b / (b : ℝ) ^ ε →
        term u v (Cf w) w ≤ min (prob u v w) (Real.exp (-c * B * Real.log b))

/-- **Theorem 7 (ii).** The same at depth five when every gate of `U` has at most
`d₁` distinct neighbors in `V`. -/
def Theorem7Depth5Reach : Prop :=
  ∀ Cw ε CL c₀ C₀ : ℝ, 0 < ε → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q → ∀ d₁ : ℕ,
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 5) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q → BoundedReach (Cf w) d₁ →
        ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        (Cf w).outputCost ≤ CL * 2 ^ b / (b : ℝ) ^ ε →
        term u v (Cf w) w ≤ min (prob u v w) (Real.exp (-c * B * Real.log b))

/-- **Theorem 7 (iii).** Depth four, `W ≤ C M`, `L ≤ (1 - η) M ln 2`:
`min(p_w, exp(-c B))`. -/
def Theorem7Depth4Frac : Prop :=
  ∀ Cw η c₀ C₀ : ℝ, 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 4) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q →
        ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        (Cf w).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        term u v (Cf w) w ≤ min (prob u v w) (Real.exp (-c * B))

/-- **Theorem 7 (iv).** Unrestricted depth five, `W ≤ C M`,
`L ≤ (1 - η) M ln 2`: `min(p_w, exp(-c M / (b^J (log b)^(J-1))))` for a fixed
power of two `J ≥ 1`. -/
def Theorem7Depth5Frac : Prop :=
  ∀ Cw η c₀ C₀ : ℝ, 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ J : ℕ, (∃ j : ℕ, J = 2 ^ j) ∧
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 5) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q →
        ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        (Cf w).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        term u v (Cf w) w ≤ min (prob u v w)
          (Real.exp (-c * 2 ^ b / ((b : ℝ) ^ J * Real.log b ^ (J - 1))))

/-- **Theorem 7, linear total wires.** "In particular the depth-four conclusion
always holds for linear total wires": at depth four, if all wires (literal pins
and output wires included) number at most `C M`, then (i) holds. -/
def Theorem7Linear : Prop :=
  ∀ Cw c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 4) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q →
        ((totalWires (Cf w) : ℕ) : ℝ) ≤ Cw * 2 ^ b →
        term u v (Cf w) w ≤ min (prob u v w) (Real.exp (-c * B * Real.log b))

/-- **Theorem 7**: the four assertions and the remark on linear total wires. -/
def Theorem7 : Prop :=
  Theorem7Depth4.{uG} ∧ Theorem7Depth5Reach.{uG} ∧ Theorem7Depth4Frac.{uG} ∧
    Theorem7Depth5Frac.{uG} ∧ Theorem7Linear.{uG}

/-- **Entropy, lower bound.** At depth four with linear total wires, if the
selected circuit has absolute correlation at least `r₀ > 0`, the total has
Shannon entropy at least `c' B log b` bits. -/
def Theorem7EntropyLower : Prop :=
  ∀ Cw c₀ C₀ r₀ : ℝ, 0 < c₀ → 0 < C₀ → 0 < r₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c' > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 4),
        (∀ w, (Cf w).WF ∧ (Cf w).GroupOrderLe q ∧ ((totalWires (Cf w) : ℕ) : ℝ) ≤ Cw * 2 ^ b) →
        r₀ ≤ selCorr u v Cf →
        c' * B * Real.log b ≤ msgEntropy u v

/-- **Entropy, sharpness.** The odd-set encoder `u(X) = ∑ᵢ e_{Xᵢ}` into
`(ZMod 2)^M`, `v = 0`, with depth-four circuits of at most `4 M` total wires
and no group tests, has correlation one and entropy at most `B log₂(e M / B)`. -/
def Theorem7EntropyUpper : Prop :=
  ∀ b B : ℕ, 1 ≤ B → B ≤ 2 ^ b →
    ∃ Cf : (Word b → ZMod 2) → Circuit b B 4,
      (∀ w, (Cf w).WF ∧ (∀ q, 2 ≤ q → (Cf w).GroupOrderLe q) ∧
        ((totalWires (Cf w) : ℕ) : ℝ) ≤ 4 * 2 ^ b) ∧
      selCorr (oddEnc (b := b) (B := B)) (fun _ => (0 : Word b → ZMod 2)) Cf = 1 ∧
      msgEntropy (oddEnc (b := b) (B := B)) (fun _ => (0 : Word b → ZMod 2)) ≤
        B * Real.logb 2 (Real.exp 1 * 2 ^ b / B)

/-- **Entropy and sharpness**: both bounds. -/
def Theorem7Entropy : Prop := Theorem7EntropyLower.{uG} ∧ Theorem7EntropyUpper

/-- **Fractional sharpness.** If `B b / M + α ≤ 1 - η`, an address message with at
most `exp(c B)` values and depth-four circuits with `W ≤ 2 M`, no group tests and
`L ≤ (1 - η) M ln 2` predict the parity of the lookups exactly. Hence the
entropy scale `B` of (iii) is attained in this regime. -/
def Theorem7FracSharp : Prop :=
  ∀ η α c₀ : ℝ, 0 < η → η < 1 → 0 < α → 0 < c₀ →
    ∃ cs > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B →
      (B : ℝ) * b / 2 ^ b + α ≤ 1 - η →
      ∃ N : ℕ, (N : ℝ) ≤ Real.exp (cs * B) ∧
      ∃ (u : (Fin B → Word b) → ℤ) (Cf : ℤ → Circuit b B 4),
        (∀ X, 0 ≤ u X ∧ u X < N) ∧
        (∀ w, (Cf w).WF ∧ (∀ q, 2 ≤ q → (Cf w).GroupOrderLe q) ∧
          ((Cf w).wires : ℝ) ≤ 2 * 2 ^ b ∧ (Cf w).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2) ∧
        selCorr u (fun _ => (0 : ℤ)) Cf = 1

end

end SelectiveLookup
