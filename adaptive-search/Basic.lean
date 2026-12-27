module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The model of the paper

Finite laws, product laws, relative entropy, adaptive reveal systems, batched query
algorithms and their transcripts.  Everything is finite: laws are real weight functions
on finite types.  Batches are numbered `0, …, d-1` (the paper numbers them `1, …, d`). -/

namespace AdaptiveSearch

open Finset

/-- A probability law on a finite type, as a weight function. -/
def IsLaw {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Relative entropy `D(μ ∥ ν) = ∑ μ ln (μ/ν)` with zero summands at `μ x = 0`
(Lean's `0 * _ = 0`).  Only used when `μ` is absolutely continuous w.r.t. `ν`. -/
noncomputable def klDiv {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  ∑ x, μ x * Real.log (μ x / ν x)

/-- Absolute continuity of weight functions. -/
def AbsCont {Ω : Type*} (μ ν : Ω → ℝ) : Prop := ∀ x, 0 < μ x → 0 < ν x

/-- Image law under a map. -/
noncomputable def pushLaw {Ω Θ : Type*} [Fintype Ω] [DecidableEq Θ] (μ : Ω → ℝ) (f : Ω → Θ) :
    Θ → ℝ := fun t => ∑ x, if f x = t then μ x else 0

section Product

variable {ι A : Type*} [Fintype ι]

/-- The product law `∏_j P_j` on inputs `ι → A`. -/
noncomputable def prodLaw (P : ι → A → ℝ) (x : ι → A) : ℝ := ∏ j, P j (x j)

/-- A coordinate is stochastic when its reference law is not a point mass. -/
def Stochastic (P : ι → A → ℝ) (j : ι) : Prop := ∀ y, P j y < 1

/-- `y` agrees with `x` on the coordinates in `S`. -/
def AgreeOn (S : Finset ι) (x y : ι → A) : Prop := ∀ j ∈ S, y j = x j

/-- Mass of the cylinder of inputs agreeing with `x` on `S`. -/
noncomputable def cyl [DecidableEq ι] [Fintype A] [DecidableEq A] (μ : (ι → A) → ℝ) (S : Finset ι)
    (x : ι → A) : ℝ :=
  ∑ y, if ∀ j ∈ S, y j = x j then μ y else 0

end Product

/-- An adaptive reveal system: on input `x` the coordinates in `S x` are revealed one at a
time; `pre j x` is the set revealed strictly before `j`.  Which coordinate is revealed next
depends only on the values already revealed (`consistent`). -/
structure Reveal (ι A : Type*) where
  /-- coordinates revealed on input `x` -/
  S : (ι → A) → Finset ι
  /-- coordinates revealed before `j` on input `x` (meaningful for `j ∈ S x`) -/
  pre : ι → (ι → A) → Finset ι
  pre_subset : ∀ {j x}, j ∈ S x → pre j x ⊆ S x
  not_mem_pre : ∀ j x, j ∉ pre j x
  total : ∀ {j j' x}, j ∈ S x → j' ∈ S x → j ≠ j' → j ∈ pre j' x ∨ j' ∈ pre j x
  trans : ∀ {j j' x}, j ∈ S x → j' ∈ pre j x → pre j' x ⊆ pre j x
  consistent : ∀ {j x y}, j ∈ S x → (∀ i ∈ pre j x, y i = x i) → j ∈ S y ∧ pre j y = pre j x
  S_consistent : ∀ {x y}, (∀ i ∈ S x, y i = x i) → S y = S x

section Transcript

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- The transcript of a reveal set function: the revealed set with the revealed values. -/
def transcriptOf (S : (ι → A) → Finset ι) (x : ι → A) : (s : Finset ι) × (s → A) :=
  ⟨S x, fun j => x j⟩

/-- Relative entropy of the transcript, `D(μ_T ∥ ν_T)`, as the relative entropy of the two
image laws on the type of transcripts. -/
noncomputable def transcriptKL (S : (ι → A) → Finset ι) (μ ν : (ι → A) → ℝ) : ℝ :=
  klDiv (pushLaw μ (transcriptOf S)) (pushLaw ν (transcriptOf S))

/-- The same relative entropy written as an expected log likelihood ratio of cylinders.
`Reveal.div_eq_transcriptKL` (in `RevealTheory`) shows the two agree. -/
noncomputable def Reveal.div (R : Reveal ι A) (μ ν : (ι → A) → ℝ) : ℝ :=
  ∑ x, μ x * Real.log (cyl μ (R.S x) x / cyl ν (R.S x) x)

end Transcript

/-- A deterministic algorithm with `d` batches.  In batch `r < d` it requests the whole set
`query r x`; this set depends only on answers to earlier batches (`query_consistent`),
and the output only on all answers (`out_consistent`).  Empty batches are allowed, repeated
requests are cached (only the first request of a coordinate is a probe).  Values
`query r x` for `r ≥ d` are never used. -/
structure BatchAlg (ι A O : Type*) (d : ℕ) where
  query : ℕ → (ι → A) → Finset ι
  out : (ι → A) → O
  query_consistent : ∀ r x y, (∀ r' < r, ∀ j ∈ query r' x, y j = x j) → query r y = query r x
  out_consistent : ∀ x y, (∀ r' < d, ∀ j ∈ query r' x, y j = x j) → out y = out x

namespace BatchAlg

variable {ι A O : Type*} [DecidableEq ι] {d : ℕ}

/-- All coordinates requested in the batches before `r`. -/
def askedBefore (T : BatchAlg ι A O d) (r : ℕ) (x : ι → A) : Finset ι :=
  (range r).biUnion fun r' => T.query r' x

/-- All coordinates requested on input `x`. -/
def asked (T : BatchAlg ι A O d) (x : ι → A) : Finset ι := T.askedBefore d x

/-- Coordinates first requested in batch `r`. -/
def firstAt (T : BatchAlg ι A O d) (r : ℕ) (x : ι → A) : Finset ι :=
  T.query r x \ T.askedBefore r x

/-- Number of distinct probes. -/
def cost (T : BatchAlg ι A O d) (x : ι → A) : ℕ := (T.asked x).card

end BatchAlg

/-- A randomized `d`-batch algorithm: a seed in a finite type `σ` drawn with law `q`,
independent of the input, selects a deterministic algorithm.  (Any seed law pushes forward
to a law on the finite set of deterministic trees, so finitely many seeds lose nothing.) -/
structure RandAlg (σ ι A O : Type*) [Fintype σ] (d : ℕ) where
  q : σ → ℝ
  q_nonneg : ∀ s, 0 ≤ q s
  q_sum : ∑ s, q s = 1
  tree : σ → BatchAlg ι A O d

namespace RandAlg

variable {σ ι A O : Type*} [Fintype σ] [DecidableEq ι] {d : ℕ}

/-- `p_{j r}(x)`: probability over the seed of first requesting `j` in batch `r` on `x`. -/
noncomputable def firstProb (𝒜 : RandAlg σ ι A O d) (j : ι) (r : ℕ) (x : ι → A) : ℝ :=
  ∑ s, if j ∈ (𝒜.tree s).firstAt r x then 𝒜.q s else 0

/-- `p_j(x) = ∑_r p_{j r}(x)`: probability of requesting `j` at all. -/
noncomputable def load (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) : ℝ :=
  ∑ s, if j ∈ (𝒜.tree s).asked x then 𝒜.q s else 0

/-- Expected number of distinct probes on `x`. -/
noncomputable def expCost (𝒜 : RandAlg σ ι A O d) (x : ι → A) : ℝ :=
  ∑ s, 𝒜.q s * ((𝒜.tree s).cost x : ℝ)

/-- Probability of output `o` on input `x`. -/
noncomputable def outProb [DecidableEq O] (𝒜 : RandAlg σ ι A O d) (o : O) (x : ι → A) : ℝ :=
  ∑ s, if (𝒜.tree s).out x = o then 𝒜.q s else 0

/-- `𝓛 = 𝔼_I D(μ_{T_I} ∥ P_{T_I})`, the divergence of the transcript including the seed. -/
noncomputable def transcriptDiv [Fintype ι] [Fintype A] [DecidableEq A]
    (𝒜 : RandAlg σ ι A O d) (μ ν : (ι → A) → ℝ) : ℝ :=
  ∑ s, 𝒜.q s * transcriptKL (𝒜.tree s).asked μ ν

end RandAlg

section Bits

variable {W : ℕ}

/-- Bernoulli law with mean `p`. -/
def bern (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

/-- Product of Bernoulli bits with means `p`. -/
noncomputable def bernLaw (p : Fin W → ℝ) : (Fin W → Bool) → ℝ := prodLaw fun j => bern (p j)

/-- Hamming weight. -/
def wt (x : Fin W → Bool) : ℕ := (univ.filter fun j => x j = true).card

/-- Mass function of the number of ones among the coordinates in `s`, on `ℤ`. -/
noncomputable def pbin {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι) (c : ℤ) : ℝ :=
  ∑ t ∈ s.powerset, if (t.card : ℤ) = c then (∏ j ∈ t, p j) * ∏ j ∈ s \ t, (1 - p j) else 0

end Bits

end AdaptiveSearch
