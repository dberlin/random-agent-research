module

public import SelectiveLookup

/-!
# Statement of Theorem 5 and of the pooled-law bound

Paper, "An optimal rate for independent queries". The path model is that of
"Table correlation along selected paths": `k ≥ 1` independent addresses with
laws `p i` on the words, independent of the uniform table `g : A → Bool`.

* `Ient z = ((1+z) ln(1+z) + (1-z) ln(1-z))/2` is the paper's `I` (with
  `0 ln 0 = 0`, which is Lean's convention for `Real.log 0`).
* `Jcost z = ∑_u I(z_u)`, `rowMean p z i = m_i(z) = ∑_u p_i(u) z_u`.
* `feasible A D = {z ∈ [0,1]^A : J(z) ≤ D}` and
  `Urate p D = sup_{z feasible} (∏_i m_i(z))^(1/k)` is the paper's `U(D)`;
  `Theorem5Max` says the supremum is a maximum.
* A list of paths is `n` (its size), `domain : Fin n → Set (I → A)` (the sets)
  and `predict : Fin n → (I → A) → Bool` (the fixed sign functions); the list
  is fixed before the table. "At most `exp(D)` paths" is `(n : ℝ) ≤ exp D`.
* With the table `g` in hand one selects `selected g`, at most `2 ^ h` paths
  whose sets partition the address space (`IsSelection`; `owner g x` is the
  selected path whose set contains `x`), exactly the framework of
  `partitionCorrelation_le`.
* `tupleCorr p f g` is the inner average over the address tuples of the
  prediction `f` against the parity of the looked-up bits, for the table `g`.
  The expected absolute conditional correlation is `𝔼 g, |tupleCorr ..|`
  (`absValues`), the signed average correlation is `𝔼 g, tupleCorr ..`
  (`signedValues`). `singleValues` are the signed average correlations of a
  single message without splits: the table picks one path `pick g` of the
  list and its sign function is used on the whole address space.
* `optAbs`, `optSigned`, `optSingle` are the suprema (the optima).

"`D/k → ∞`, `h = o(k)`, the optimum to the power `1/k` is `(1+o(1)) U(D)`,
uniformly over the laws" is: for every `ε > 0` there is `T > 0`, depending on
`ε` only, such that for all `k ≥ 1`, all `M`, all laws, all `D ≥ T k` and all
`h ≤ k / T` the optimum to the power `1/k` lies between `(1-ε) U(D)` and
`(1+ε) U(D)`. No further lower bound on `k` or `D` is needed.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

/-- The paper's `I(z) = ((1+z) ln(1+z) + (1-z) ln(1-z))/2`. -/
def Ient (z : ℝ) : ℝ := ((1 + z) * log (1 + z) + (1 - z) * log (1 - z)) / 2

/-- The paper's `J(z) = ∑_u I(z_u)`. -/
def Jcost (z : A → ℝ) : ℝ := ∑ a, Ient (z a)

/-- The paper's `m_i(z) = ∑_u p_i(u) z_u`. -/
def rowMean (p : I → A → ℝ) (z : A → ℝ) (i : I) : ℝ := ∑ a, p i a * z a

/-- The vectors `z ∈ [0,1]^A` with `J(z) ≤ D`. -/
def feasible (A : Type*) [Fintype A] (D : ℝ) : Set (A → ℝ) :=
  {z | (∀ a, 0 ≤ z a ∧ z a ≤ 1) ∧ Jcost z ≤ D}

/-- The objective `(∏_i m_i(z))^(1/k)`. -/
def rateValue (p : I → A → ℝ) (z : A → ℝ) : ℝ :=
  (∏ i, rowMean p z i) ^ (1 / (Fintype.card I : ℝ))

/-- The paper's `U(D) = max_{z ∈ [0,1]^A, J(z) ≤ D} (∏_i m_i(z))^(1/k)`. -/
def Urate (p : I → A → ℝ) (D : ℝ) : ℝ := sSup (rateValue p '' feasible A D)

/-- Correlation, for the table `g`, of the prediction `f` with the parity of
the looked-up bits: the inner average over the address tuples. -/
def tupleCorr (p : I → A → ℝ) (f : (I → A) → Bool) (g : A → Bool) : ℝ :=
  ∑ x : I → A, (drawMass p x * tableSign (f x)) * ∏ i, tableSign (g (x i))

/-- With the table `g` in hand, `selected g` is a collection of at most `2 ^ h`
paths of the list whose sets partition the address space; `owner g x` is the
selected path whose set contains `x`. -/
structure IsSelection {P : Type*} (domain : P → Set (I → A))
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P) (h : ℕ) : Prop where
  mem : ∀ g x, owner g x ∈ selected g
  part : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j
  card : ∀ g, (selected g).card ≤ 2 ^ h

/-- Expected absolute conditional correlations of lists of at most `exp D`
paths with table-dependent partitions into at most `2 ^ h` paths. -/
def absValues (p : I → A → ℝ) (D : ℝ) (h : ℕ) : Set ℝ :=
  {c | ∃ (n : ℕ) (domain : Fin n → Set (I → A)) (predict : Fin n → (I → A) → Bool)
      (selected : (A → Bool) → Finset (Fin n)) (owner : (A → Bool) → (I → A) → Fin n),
      (n : ℝ) ≤ exp D ∧ IsSelection domain selected owner h ∧
      c = 𝔼 g, |tupleCorr p (fun x => predict (owner g x) x) g|}

/-- Signed average correlations, same lists and partitions. -/
def signedValues (p : I → A → ℝ) (D : ℝ) (h : ℕ) : Set ℝ :=
  {c | ∃ (n : ℕ) (domain : Fin n → Set (I → A)) (predict : Fin n → (I → A) → Bool)
      (selected : (A → Bool) → Finset (Fin n)) (owner : (A → Bool) → (I → A) → Fin n),
      (n : ℝ) ≤ exp D ∧ IsSelection domain selected owner h ∧
      c = 𝔼 g, tupleCorr p (fun x => predict (owner g x) x) g}

/-- Signed average correlations of a single message without splits: a list of
at most `exp D` sign functions on the whole address space, one of which is
picked by the table. -/
def singleValues (p : I → A → ℝ) (D : ℝ) : Set ℝ :=
  {c | ∃ (n : ℕ) (predict : Fin n → (I → A) → Bool) (pick : (A → Bool) → Fin n),
      (n : ℝ) ≤ exp D ∧ c = 𝔼 g, tupleCorr p (predict (pick g)) g}

/-- The optimal expected absolute conditional correlation. -/
def optAbs (p : I → A → ℝ) (D : ℝ) (h : ℕ) : ℝ := sSup (absValues p D h)

/-- The optimal signed average correlation. -/
def optSigned (p : I → A → ℝ) (D : ℝ) (h : ℕ) : ℝ := sSup (signedValues p D h)

/-- The optimal signed average correlation of a single message. -/
def optSingle (p : I → A → ℝ) (D : ℝ) : ℝ := sSup (singleValues p D)

/-- **Theorem 5.** Paper: "Suppose `D/k → ∞` and `h = o(k)`. Among lists of at
most `exp(D)` individual paths, the optimal expected absolute conditional
correlation, raised to the power `1/k`, is `(1+o(1)) U(D)`. The error is
uniform over the laws. The same holds for signed average correlation. The
lower bound uses only a single message, without any splits."

Clauses, for `D ≥ T k` and `h ≤ k / T` with `T = T(ε)`:
1. upper estimate, for every list and every selection rule:
   every `c ∈ absValues p D h` has `c^(1/k) ≤ (1+ε) U(D)`;
2. matching lower bound by a single message, for signed correlation:
   some `c ∈ singleValues p D` has `c ≥ 0` and `(1-ε) U(D) ≤ c^(1/k)`;
3. a single message is a partition (with one part), and a signed correlation
   is at most the absolute one, so the three optima are ordered;
4. the same in terms of the three optima (suprema, all of them finite):
   `(1-ε) U ≤ optSingle^(1/k)`, `optSingle ≤ optSigned ≤ optAbs`,
   `optAbs^(1/k) ≤ (1+ε) U`. -/
def Theorem5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ (k M : ℕ) (p : Fin k → Fin M → ℝ) (D : ℝ) (h : ℕ),
      1 ≤ k → (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) →
      T * k ≤ D → T * h ≤ k →
      (∀ c ∈ absValues p D h, c ^ (1 / (k : ℝ)) ≤ (1 + ε) * Urate p D) ∧
      (∃ c ∈ singleValues p D, 0 ≤ c ∧ (1 - ε) * Urate p D ≤ c ^ (1 / (k : ℝ))) ∧
      singleValues p D ⊆ signedValues p D h ∧
      (∀ c ∈ signedValues p D h, ∃ c' ∈ absValues p D h, c ≤ c') ∧
      BddAbove (absValues p D h) ∧
      (1 - ε) * Urate p D ≤ optSingle p D ^ (1 / (k : ℝ)) ∧
      optSingle p D ≤ optSigned p D h ∧ optSigned p D h ≤ optAbs p D h ∧
      optAbs p D h ^ (1 / (k : ℝ)) ≤ (1 + ε) * Urate p D

/-- The supremum defining `U(D)` is a maximum (paper: `max`), for laws and
`D ≥ 0`. -/
def Theorem5Max : Prop :=
  ∀ (k M : ℕ) (p : Fin k → Fin M → ℝ) (D : ℝ),
    1 ≤ k → (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) → 0 ≤ D →
    ∃ z ∈ feasible (Fin M) D, rateValue p z = Urate p D ∧
      ∀ z' ∈ feasible (Fin M) D, rateValue p z' ≤ rateValue p z

/-- The pooled law `p̄ = k⁻¹ ∑_i p_i`. -/
def pooled (p : I → A → ℝ) (a : A) : ℝ := (∑ i, p i a) / Fintype.card I

/-- `Δ = ‖p̄ - 1/M‖₁ / 2`. -/
def poolDelta (p : I → A → ℝ) : ℝ := (∑ a, |pooled p a - 1 / (Fintype.card A : ℝ)|) / 2

/-- The inverse of `I` on `[0,1]`, as the largest `z ∈ [0,1]` with `I(z) ≤ y`
(see the first clauses of `Theorem5Pooled`). -/
def Iinv (y : ℝ) : ℝ := sSup {z | 0 ≤ z ∧ z ≤ 1 ∧ Ient z ≤ y}

/-- **Pooled laws** (paper, after the proof of Theorem 5):
`U(D) ≤ Δ + (1-Δ) I⁻¹(min(ln 2, D/((1-Δ) M)))`.
The first two clauses say that `Iinv` is the inverse of the increasing
bijection `I : [0,1] → [0, ln 2]`. -/
def Theorem5Pooled : Prop :=
  StrictMonoOn Ient (Set.Icc 0 1) ∧
  (∀ y, 0 ≤ y → y ≤ log 2 → 0 ≤ Iinv y ∧ Iinv y ≤ 1 ∧ Ient (Iinv y) = y) ∧
  ∀ (k M : ℕ) (p : Fin k → Fin M → ℝ) (D : ℝ),
    1 ≤ k → (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) → 0 ≤ D →
    poolDelta p < 1 ∧
    Urate p D ≤ poolDelta p +
      (1 - poolDelta p) * Iinv (min (log 2) (D / ((1 - poolDelta p) * M)))

end

end SelectiveLookup
