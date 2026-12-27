module

public import Theorem8Statement

/-!
# Theorem 9: charging feedback

Paper, "Charging feedback". The model: a *public* binary protocol tree, in which the
transcript so far determines whether the next bit travels forward (address encoder to
decoder), backward (decoder to encoder), or the conversation is over. At most `r` bits
travel forward and at most `q` backward, in arbitrary rounds. Only the decoder sees the
table; it makes private address probes, before, during or after the conversation, with
repeats counted, at most `t` in all. Neither the timing of the probes, their locations,
their number nor their answers provide uncharged feedback: this is exactly what the public
skeleton enforces, since the party to speak next is a function of the public transcript
alone. Local computation is free and the decoder outputs.

The three objects below are the public skeleton (`PubTree`), the decoder's process
(`DecProc`: probe, send, receive, output) and the encoder's process (`EncProc`: send,
receive, halt). `DecFollows` and `EncFollows` say that a process respects the skeleton;
two processes that follow the same skeleton never deadlock, and `runProto` plays them
against each other.

The assertions proved about this model are
* `Theorem9Bounds`: `log₂ C_*(t,r,q) = -max(0, a Λ_q - r)/2 + O(B)` for `r ≥ 1`;
* `Theorem9ExactCost`: for `t < B b` the minimum forward cost of exact prediction is at
  least one and equals `a Λ_q + O(B)`;
* `Theorem9FullProbes`: for `t = B b` no communication is needed;
* `Theorem9NoForward`: with `r = 0` feedback is useless, whatever `q` is — the optimal
  correlation is the zero-message optimum of Theorem 8.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### The public skeleton -/

/-- The public protocol tree: at each node the transcript so far says whether the next
bit goes forward (`fwd`, encoder to decoder), backward (`bwd`, decoder to encoder), or
the conversation is over (`halt`). -/
inductive PubTree where
  | halt : PubTree
  | fwd (next : Bool → PubTree) : PubTree
  | bwd (next : Bool → PubTree) : PubTree

namespace PubTree

/-- Worst-case number of forward bits. -/
def fwdCost : PubTree → ℕ
  | halt => 0
  | fwd f => 1 + max (fwdCost (f false)) (fwdCost (f true))
  | bwd f => max (fwdCost (f false)) (fwdCost (f true))

/-- Worst-case number of backward bits. -/
def bwdCost : PubTree → ℕ
  | halt => 0
  | fwd f => max (bwdCost (f false)) (bwdCost (f true))
  | bwd f => 1 + max (bwdCost (f false)) (bwdCost (f true))

end PubTree

/-! ### The two processes -/

/-- The decoder's process. It already sees the table, so its behaviour is a tree whose
branching comes from private probes (`probe`) and from forward bits (`recv`); it may send
a backward bit (`send`) at any public backward node, and finally outputs (`out`). -/
inductive DecProc (P : Type) where
  | out (v : Bool) : DecProc P
  | probe (p : P) (next : Bool → DecProc P) : DecProc P
  | send (bit : Bool) (next : DecProc P) : DecProc P
  | recv (next : Bool → DecProc P) : DecProc P

/-- The encoder's process. It sees the addresses, sends forward bits and receives
backward bits. -/
inductive EncProc where
  | halt : EncProc
  | send (bit : Bool) (next : EncProc) : EncProc
  | recv (next : Bool → EncProc) : EncProc

namespace DecProc

/-- Worst-case number of probes, repeats counted. -/
def probeDepth {P : Type} : DecProc P → ℕ
  | out _ => 0
  | probe _ k => 1 + max (probeDepth (k false)) (probeDepth (k true))
  | send _ k => probeDepth k
  | recv k => max (probeDepth (k false)) (probeDepth (k true))

end DecProc

/-- The decoder's process respects the public skeleton. Probes are invisible to the
skeleton; sending and receiving must match the public node. -/
inductive DecFollows {P : Type} : PubTree → DecProc P → Prop
  | out {v : Bool} : DecFollows PubTree.halt (DecProc.out v)
  | probe {T : PubTree} {p : P} {k : Bool → DecProc P} :
      (∀ a, DecFollows T (k a)) → DecFollows T (DecProc.probe p k)
  | send {f : Bool → PubTree} {bit : Bool} {k : DecProc P} :
      DecFollows (f bit) k → DecFollows (PubTree.bwd f) (DecProc.send bit k)
  | recv {f : Bool → PubTree} {k : Bool → DecProc P} :
      (∀ a, DecFollows (f a) (k a)) → DecFollows (PubTree.fwd f) (DecProc.recv k)

/-- The encoder's process respects the public skeleton. -/
inductive EncFollows : PubTree → EncProc → Prop
  | halt : EncFollows PubTree.halt EncProc.halt
  | send {f : Bool → PubTree} {bit : Bool} {k : EncProc} :
      EncFollows (f bit) k → EncFollows (PubTree.fwd f) (EncProc.send bit k)
  | recv {f : Bool → PubTree} {k : Bool → EncProc} :
      (∀ a, EncFollows (f a) (k a)) → EncFollows (PubTree.bwd f) (EncProc.recv k)

/-- Play the two processes against each other on the bit assignment `v`. When both
processes follow the same public skeleton the mismatched branches are never reached. -/
def runProto {P : Type} (v : P → Bool) : DecProc P → EncProc → Bool
  | DecProc.out o, _ => o
  | DecProc.probe p k, e => runProto v (k (v p)) e
  | DecProc.send bit k, EncProc.recv f => runProto v k (f bit)
  | DecProc.send _ k, EncProc.halt => runProto v k EncProc.halt
  | DecProc.send _ k, EncProc.send _ _ => runProto v k EncProc.halt
  | DecProc.recv k, EncProc.send bit e => runProto v (k bit) e
  | DecProc.recv k, EncProc.halt => runProto v (k false) EncProc.halt
  | DecProc.recv k, EncProc.recv _ => runProto v (k false) EncProc.halt

/-! ### Correlation -/

/-- Absolute correlation of an interactive protocol. -/
def corr9 {b B : ℕ} (enc : Tuple b B → EncProc)
    (dec : Table b → DecProc (Pos b B)) : ℝ :=
  |𝔼 g, 𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * lookupSign g x|

/-- A protocol is legal for the budgets `(t, r, q)`. -/
def Legal9 (b B t r q : ℕ) (T : PubTree) (enc : Tuple b B → EncProc)
    (dec : Table b → DecProc (Pos b B)) : Prop :=
  T.fwdCost ≤ r ∧ T.bwdCost ≤ q ∧
    (∀ x, EncFollows T (enc x)) ∧ (∀ g, DecFollows T (dec g)) ∧
    (∀ g, (dec g).probeDepth ≤ t)

/-- The correlations achievable with `r` forward bits, `q` backward bits and `t` probes. -/
def achievable9 (b B t r q : ℕ) : Set ℝ :=
  {c | ∃ (T : PubTree) (enc : Tuple b B → EncProc) (dec : Table b → DecProc (Pos b B)),
    Legal9 b B t r q T enc dec ∧ corr9 enc dec = c}

/-- `C_*(t, r, q)`: the optimal absolute correlation. -/
def Cstar9 (b B t r q : ℕ) : ℝ := sSup (achievable9 b B t r q)

/-- Exact prediction by an interactive protocol. -/
def Exact9 {b B : ℕ} (enc : Tuple b B → EncProc)
    (dec : Table b → DecProc (Pos b B)) : Prop :=
  ∀ g x, tableSign (runProto (bits x) (dec g) (enc x)) = lookupSign g x

/-- The minimum forward cost of exact prediction with `q` backward bits and `t` probes. -/
def exactFwd (b B t q : ℕ) : ℕ :=
  sInf {r | ∃ (T : PubTree) (enc : Tuple b B → EncProc) (dec : Table b → DecProc (Pos b B)),
    Legal9 b B t r q T enc dec ∧ Exact9 enc dec}

/-- `Λ_q = max(0, log₂(M / max(B, q)))`. -/
def Lam (b B q : ℕ) : ℝ := max 0 (Real.logb 2 ((2 : ℝ) ^ b / max (B : ℝ) (q : ℝ)))

/-! ### The assertions -/

/-- **Theorem 9**, main assertion: `log C_*(t,r,q) = -max(0, a Λ_q - r)/2 + O(B)` for
`r ≥ 1`, uniformly in `0 ≤ t ≤ B b` and `q ≥ 0`, in the regime `c₀ M/b ≤ B ≤ C₀ M/b`. -/
def Theorem9Bounds : Prop :=
  ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ → ∃ K : ℝ, ∀ (b B t r q : ℕ),
    1 ≤ b → c₀ * 2 ^ b / b ≤ (B : ℝ) → (B : ℝ) ≤ C₀ * 2 ^ b / b → t ≤ B * b → 1 ≤ r →
    0 < Cstar9 b B t r q ∧
    |Real.logb 2 (Cstar9 b B t r q)
        + max 0 (((B : ℝ) - (t : ℝ) / b) * Lam b B q - r) / 2| ≤ K * B

/-- **Theorem 9**, exact prediction: for `t < B b` the minimum forward cost is at least
one and equals `a Λ_q + O(B)`. -/
def Theorem9ExactCost : Prop :=
  ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ → ∃ K : ℝ, ∀ (b B t q : ℕ),
    1 ≤ b → c₀ * 2 ^ b / b ≤ (B : ℝ) → (B : ℝ) ≤ C₀ * 2 ^ b / b → t < B * b →
    1 ≤ exactFwd b B t q ∧
    |(exactFwd b B t q : ℝ) - ((B : ℝ) - (t : ℝ) / b) * Lam b B q| ≤ K * B

/-- **Theorem 9**, full probing: for `t = B b` no communication is needed. -/
def Theorem9FullProbes : Prop := ∀ b B q : ℕ, exactFwd b B (B * b) q = 0

/-- **Theorem 9**, no forward bits: feedback is useless, whatever `q` is, and the
zero-message optimum of Theorem 8 is attained. -/
def Theorem9NoForward : Prop := ∀ b B t q : ℕ, Cstar9 b B t 0 q = Cstar b B t 0

/-- **Theorem 9** (all assertions). -/
def Theorem9 : Prop :=
  Theorem9Bounds ∧ Theorem9ExactCost ∧ Theorem9FullProbes ∧ Theorem9NoForward

end

end ReadPrice

end SelectiveLookup
