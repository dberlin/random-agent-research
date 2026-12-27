module

public import Basic

@[expose] public section

/-! Closed forms for the pruned search algorithm (paper, "Pruning").  Before batch `r` of
the original tree the run continues with probability `min 1 (λ Z)`, where `Z` is the
conditional probability of weight `K` given the answers so far divided by its prior
probability.  Batches are numbered from `0`. -/

namespace AdaptiveSearch

open Finset

variable {W : ℕ}

/-- Number of ones of `x` among the coordinates in `S`. -/
def onesIn (S : Finset (Fin W)) (x : Fin W → Bool) : ℕ := (S.filter fun j => x j = true).card

/-- `Z`: probability that the unseen sum equals `K` minus the observed count, divided by
the prior probability of weight `K`. -/
noncomputable def Zratio (p : Fin W → ℝ) (K : ℕ) (S : Finset (Fin W)) (x : Fin W → Bool) : ℝ :=
  pbin p Sᶜ ((K : ℤ) - (onesIn S x : ℤ)) / pbin p univ (K : ℤ)

/-- The product law conditioned on the slice `|x| = K`. -/
noncomputable def sliceLaw (p : Fin W → ℝ) (K : ℕ) (x : Fin W → Bool) : ℝ :=
  if wt x = K then bernLaw p x / pbin p univ (K : ℤ) else 0

variable {σ O : Type*} [Fintype σ] {d : ℕ}

/-- Probability of continuing before batch `r`. -/
noncomputable def contProb (lam : ℝ) (p : Fin W → ℝ) (K : ℕ) (T : BatchAlg (Fin W) Bool O d)
    (r : ℕ) (x : Fin W → Bool) : ℝ :=
  min 1 (lam * Zratio p K (T.askedBefore r x) x)

/-- Probability that the first `k` continuation coins succeed (batches `0..k-1` are run). -/
noncomputable def survTo (lam : ℝ) (p : Fin W → ℝ) (K : ℕ) (T : BatchAlg (Fin W) Bool O d)
    (k : ℕ) (x : Fin W → Bool) : ℝ :=
  ∏ r ∈ range k, contProb lam p K T r x

/-- Pruned probability of first requesting `j` in batch `r`. -/
noncomputable def prunedFirst (𝒜 : RandAlg σ (Fin W) Bool O d) (lam : ℝ) (p : Fin W → ℝ)
    (K : ℕ) (j : Fin W) (r : ℕ) (x : Fin W → Bool) : ℝ :=
  ∑ s, 𝒜.q s * if j ∈ (𝒜.tree s).firstAt r x then survTo lam p K (𝒜.tree s) (r + 1) x else 0

/-- `D_{j k}(x)`: pruned probability of querying `j` within the first `k` batches. -/
noncomputable def prunedLoad (𝒜 : RandAlg σ (Fin W) Bool O d) (lam : ℝ) (p : Fin W → ℝ)
    (K : ℕ) (j : Fin W) (k : ℕ) (x : Fin W → Bool) : ℝ :=
  ∑ r ∈ range k, prunedFirst 𝒜 lam p K j r x

/-- `A_j(x)`: pruned probability of outputting `j`. -/
noncomputable def prunedOut (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (lam : ℝ)
    (p : Fin W → ℝ) (K : ℕ) (j : Fin W) (x : Fin W → Bool) : ℝ :=
  ∑ s, 𝒜.q s * if (𝒜.tree s).out x = some j then survTo lam p K (𝒜.tree s) d x else 0

/-- Probability that the run on `x` is pruned. -/
noncomputable def prunedMiss (𝒜 : RandAlg σ (Fin W) Bool O d) (lam : ℝ) (p : Fin W → ℝ)
    (K : ℕ) (x : Fin W → Bool) : ℝ :=
  ∑ s, 𝒜.q s * (1 - survTo lam p K (𝒜.tree s) d x)

/-- `f_j = 𝔼_P D_{j d}`. -/
noncomputable def meanLoad (𝒜 : RandAlg σ (Fin W) Bool O d) (lam : ℝ) (p : Fin W → ℝ)
    (K : ℕ) (j : Fin W) : ℝ :=
  ∑ x, bernLaw p x * prunedLoad 𝒜 lam p K j d x

/-- `f'_j = 𝔼_{P_K} D_{j d}`. -/
noncomputable def sliceLoad (𝒜 : RandAlg σ (Fin W) Bool O d) (lam : ℝ) (p : Fin W → ℝ)
    (K : ℕ) (j : Fin W) : ℝ :=
  ∑ x, sliceLaw p K x * prunedLoad 𝒜 lam p K j d x

/-- `u_j = 𝔼_P A_j`. -/
noncomputable def meanOut (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (lam : ℝ)
    (p : Fin W → ℝ) (K : ℕ) (j : Fin W) : ℝ :=
  ∑ x, bernLaw p x * prunedOut 𝒜 lam p K j x

end AdaptiveSearch
