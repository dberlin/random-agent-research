module

public import Bonami

/-!
# Statement of Theorem 8 ("The price of reading address bits")

Paper, Section "The price of reading address bits". With `M = 2 ^ b` and
`c₀ M / b ≤ B ≤ C₀ M / b`:

> A decoder sees the whole table `g` for free and may read at most `t` of the
> `B b` individual address bits. Each choice can depend on the table, the
> transcript and all previous answers. An encoder knows all addresses but not the
> table. [...] an arbitrary fixed message `u(X)` with at most `2^r` values. Let
> `C_*(t,r)` be the greatest absolute correlation over both the fixed encoder and
> the decoder. Worst-case probe budgets are used throughout.
>
> **Theorem 8.** Uniformly for `0 ≤ t ≤ B b` and `r ≥ 0`, put `a = B - t/b` and
> `l = log b`. Then `log C_*(t,r) = -1/2 max(0, a l - r) + O(B)`.
>
> (Attainment) At zero probes the exact minimal number of messages is
> `∑_{j ≤ B, j ≡ B mod 2} binom(M, j)` [...]. Conversely at zero message bits the
> single parity table `g(z) = (-1)^(∑ z_i)` forces every address bit to be read for
> exact computation.

## The model (`Word`, `Tuple`, `Table`, `ProbeTree`, `corr`, `Cstar`)

* A word is `Fin b → Bool`; the table `g : Word b → Bool` is uniform; the address
  tuple `x : Fin B → Word b` is uniform (with replacement) and independent of it.
  The target is `lookupSign g x = ∏ i, tableSign (g (x i))`; an output bit `v`
  denotes `tableSign v = (-1)^v`.
* An adaptive probe procedure is a `ProbeTree (Pos b B)`: at `probe p next` it reads
  the address bit `p = (i, j)` (bit `j` of address `i`) and continues with `next`
  of the answer; at `out s` it outputs `s`. Its worst-case number of reads, repeats
  counted, is `depth`.
* A decoder is `dec : Table b → Fin n → ProbeTree (Pos b B)`: the whole procedure,
  hence every probe choice and the output, may depend on the table, on the message
  and (through the tree) on all previous answers. Local computation is free. The
  budget is `∀ g u, (dec g u).depth ≤ t`.
* An encoder is an arbitrary function `enc : Tuple b B → Fin n` with `n ≤ 2 ^ r`
  (every message set of size at most `2^r` is, up to renaming, some `Fin n`).
  `r ≥ 0` is real; `t` is a natural number.
* `corr enc dec = |E_{g,x} tableSign(output) * lookupSign g x|` and
  `Cstar b B t r` is the supremum of `corr` over all admissible pairs (it is a
  maximum, the set of values being finite; random coins independent of the inputs
  cannot help, as in the paper, so deterministic procedures suffice).

## The assertions

* `Theorem8Bounds`: "`log C_* = -1/2 max(0, a l - r) + O(B)` uniformly" is: for all
  `c₀, C₀ > 0` there is `K` such that for every `b ≥ 1`, every `B` in the regime
  `c₀ 2^b / b ≤ B ≤ C₀ 2^b / b`, every `t ≤ B b` and every real `r ≥ 0`,
  `C_* > 0` and `|log₂ C_* + max(0, a log₂ b - r) / 2| ≤ K B` with `a = B - t/b`.
  Both directions are included. The regime is needed (it is the paper's standing
  assumption): for `B = 1`, `t = r = 0` one has `C_* = E|mean of g| ≈ M^(-1/2)`,
  far from `b^(-1/2)`.
* `Theorem8ExactMessages`: with no probes the least number of messages allowing
  exact prediction (for every table and every address tuple) is
  `oddCount (2^b) B = ∑_{j ≤ B, j ≡ B mod 2} binom(2^b, j)`.
* `Theorem8ParityTable`: any probe procedure that predicts the lookup parity
  exactly at the parity table (in particular, the decoder at that table for a
  single message) reads every one of the `B b` address bits on every input, and so
  has depth at least `B b`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- Binary words of length `b`; there are `M = 2 ^ b` of them. -/
abbrev Word (b : ℕ) := Fin b → Bool

/-- Address tuples: `B` independent addresses, sampled with replacement. -/
abbrev Tuple (b B : ℕ) := Fin B → Word b

/-- Boolean tables indexed by the words. -/
abbrev Table (b : ℕ) := Word b → Bool

/-- Positions of the individual address bits: `(i, j)` is bit `j` of address `i`. -/
abbrev Pos (b B : ℕ) := Fin B × Fin b

/-- An adaptive probe procedure: read a position and branch on the answer, or output. -/
inductive ProbeTree (P : Type) : Type
  | out (s : Bool) : ProbeTree P
  | probe (p : P) (next : Bool → ProbeTree P) : ProbeTree P

namespace ProbeTree

variable {P : Type}

/-- The output on the bit assignment `v`. -/
def eval : ProbeTree P → (P → Bool) → Bool
  | out s, _ => s
  | probe p next, v => eval (next (v p)) v

/-- Worst-case number of reads (repeats counted). -/
def depth : ProbeTree P → ℕ
  | out _ => 0
  | probe _ next => 1 + max (depth (next false)) (depth (next true))

/-- The set of positions read on the input `v`. -/
def probes : ProbeTree P → (P → Bool) → Finset P
  | out _, _ => ∅
  | probe p next, v => insert p (probes (next (v p)) v)

end ProbeTree

/-- The bit assignment of an address tuple. -/
def bits {b B : ℕ} (x : Tuple b B) : Pos b B → Bool := fun p => x p.1 p.2

/-- The target `F(Y,X) = ∏_i g_{X_i}` in sign notation. -/
def lookupSign {b B : ℕ} (g : Table b) (x : Tuple b B) : ℝ := ∏ i, tableSign (g (x i))

/-- Absolute correlation of an encoder and a decoder. -/
def corr {b B n : ℕ} (enc : Tuple b B → Fin n)
    (dec : Table b → Fin n → ProbeTree (Pos b B)) : ℝ :=
  |𝔼 g, 𝔼 x, tableSign ((dec g (enc x)).eval (bits x)) * lookupSign g x|

/-- The correlations achievable with at most `2^r` messages and at most `t` probes. -/
def achievable (b B t : ℕ) (r : ℝ) : Set ℝ :=
  {c | ∃ (n : ℕ) (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B)),
    (n : ℝ) ≤ (2 : ℝ) ^ r ∧ (∀ g u, (dec g u).depth ≤ t) ∧ corr enc dec = c}

/-- `C_*(t, r)`: the optimal absolute correlation. -/
def Cstar (b B t : ℕ) (r : ℝ) : ℝ := sSup (achievable b B t r)

/-- **Theorem 8**, main assertion: `log C_*(t,r) = -1/2 max(0, a log b - r) + O(B)`,
uniformly in `0 ≤ t ≤ B b` and `r ≥ 0`, with `a = B - t/b`, in the regime
`c₀ M/b ≤ B ≤ C₀ M/b`; the constant depends only on `c₀, C₀`. -/
def Theorem8Bounds : Prop :=
  ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ → ∃ K : ℝ, ∀ (b B t : ℕ) (r : ℝ),
    1 ≤ b → c₀ * 2 ^ b / b ≤ (B : ℝ) → (B : ℝ) ≤ C₀ * 2 ^ b / b → t ≤ B * b → 0 ≤ r →
    0 < Cstar b B t r ∧
    |Real.logb 2 (Cstar b B t r) +
        max 0 (((B : ℝ) - (t : ℝ) / b) * Real.logb 2 b - r) / 2| ≤ K * B

/-- Exact prediction: the output sign equals the lookup parity for every table and
every address tuple. -/
def Exact {b B n : ℕ} (enc : Tuple b B → Fin n)
    (dec : Table b → Fin n → ProbeTree (Pos b B)) : Prop :=
  ∀ g x, tableSign ((dec g (enc x)).eval (bits x)) = lookupSign g x

/-- The least number of messages allowing exact prediction with at most `t` probes. -/
def exactMessages (b B t : ℕ) : ℕ :=
  sInf {n | ∃ (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B)),
    (∀ g u, (dec g u).depth ≤ t) ∧ Exact enc dec}

/-- `∑_{j ≤ B, j ≡ B mod 2} binom(M, j)`: the number of possible odd sets. -/
def oddCount (M B : ℕ) : ℕ :=
  ∑ j ∈ range (B + 1), if j % 2 = B % 2 then M.choose j else 0

/-- **Theorem 8**, attainment paragraph: at zero probes the exact minimal number of
messages is `∑_{j ≤ B, j ≡ B mod 2} binom(M, j)`. -/
def Theorem8ExactMessages : Prop :=
  ∀ b B : ℕ, exactMessages b B 0 = oddCount (2 ^ b) B

/-- The parity table `g(z) = (-1)^(∑ z_i)`. -/
def parityTable (b : ℕ) : Table b := fun z => decide (Odd (univ.filter fun j => z j = true).card)

/-- **Theorem 8**, attainment paragraph: at zero message bits the parity table forces
every address bit to be read for exact computation. -/
def Theorem8ParityTable : Prop :=
  ∀ (b B : ℕ) (T : ProbeTree (Pos b B)),
    (∀ x : Tuple b B, tableSign (T.eval (bits x)) = lookupSign (parityTable b) x) →
    (∀ (x : Tuple b B) (p : Pos b B), p ∈ T.probes (bits x)) ∧ B * b ≤ T.depth

/-- **Theorem 8** (all assertions). -/
def Theorem8 : Prop := Theorem8Bounds ∧ Theorem8ExactMessages ∧ Theorem8ParityTable

end

end ReadPrice

end SelectiveLookup
