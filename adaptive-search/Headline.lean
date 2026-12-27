module

public import AdaptiveSearch
public import Theorem4
public import Unrestricted
public import ConstantLoad
public import SearchExpansion
public import ThreeTrees
public import FiniteSearch
public import ReadK

@[expose] public section

/-!
# Headline results of "Relative entropy of adaptive transcripts and batched search on a slice"

One theorem per numbered result of the paper, with the model of `Basic.lean`:

* `IsLaw`, `klDiv`, `prodLaw`, `Stochastic`: finite laws, relative entropy, product laws,
  non-point-mass coordinates;
* `BatchAlg ι A O d`: a deterministic `d`-batch algorithm (requests of batch `r` depend only
  on answers to earlier batches, the output on all answers);
* `RandAlg σ ι A O d`: a seed with law `q` on a finite type `σ` selects a `BatchAlg`;
  `firstProb j r x = p_{jr}(x)`, `load j x = p_j(x)`, `expCost`, `outProb`;
  `transcriptDiv μ ν` is `𝓛`, the divergence of the transcript including the seed.
* `wt x` is the Hamming weight; `R = W - K + 1`.

The single result cited rather than proved is Brouwer's fixed-point theorem, entering as the
explicit hypothesis `SearchBalance.Brouwer W` (used to balance the product law).
-/

namespace AdaptiveSearch

open Finset

/-! ## Theorem 1 -/

/-- **Theorem 1 (finite bound).**  If `αR ≥ 16` and `n = d - 1 ≤ L = ln(20 d R^{3/2})`, then
`T ≥ min(αR/8192, αR ln(αR/(4e)) / (25.6 L G))`, `G = ∏_{k=1}^n 6L/(k ln(eL/k))`. -/
theorem theorem1_finite {W K d : ℕ} (hfp : SearchBalance.Brouwer W) (hK1 : 1 ≤ K)
    (hKW : K < W) (hd : 1 ≤ d) {σ : Type*} [Fintype σ]
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T)
    (h16 : 16 ≤ α * ((W : ℝ) - K + 1)) (hn : (d : ℝ) - 1 ≤ Lpar d ((W : ℝ) - K + 1)) :
    min (α * ((W : ℝ) - K + 1) / 8192)
      (α * ((W : ℝ) - K + 1) * Real.log (α * ((W : ℝ) - K + 1) / (4 * Real.exp 1)) /
        (25.6 * Lpar d ((W : ℝ) - K + 1) *
          Gpar (Lpar d ((W : ℝ) - K + 1)) (d - 1))) ≤ T :=
  search_lower_bound hfp hK1 hKW hd 𝒜 hα hα1 hvalid hcost h16 hn

/-- **Theorem 1, `T = Ω_α(R/G)`.** -/
theorem theorem1_omega {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ c > 0, ∃ R₀ : ℝ, ∀ {W K d : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W → 1 ≤ d →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 → (d : ℝ) - 1 ≤ Lpar d ((W : ℝ) - K + 1) →
    c * ((W : ℝ) - K + 1) / Gpar (Lpar d ((W : ℝ) - K + 1)) (d - 1) ≤ T := by
  obtain ⟨c, hc, R₀, h⟩ := finiteBound_ge_div_G α hα hα1
  refine ⟨c, hc, max R₀ (16 / α), ?_⟩
  intro W K d hfp hK1 hKW hd σ _ 𝒜 T hvalid hcost hR hn
  have h16 : 16 ≤ α * ((W : ℝ) - K + 1) := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hα] at this
    linarith
  exact (h _ ((le_max_left _ _).trans hR) d hd hn).trans
    (search_lower_bound hfp hK1 hKW hd 𝒜 hα hα1 hvalid hcost h16 hn)

/-- **Theorem 1, growing depth: `T ≥ R^{1-o(1)}` if `d = o(ln R)`.**  For every `ε > 0`
there are `η > 0` and `R₀` with `T ≥ R^{1-ε}` whenever `R ≥ R₀` and `d - 1 ≤ η ln R`. -/
theorem theorem1_growing_depth {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ R₀ : ℝ, ∀ {W K d : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W → 1 ≤ d →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 → (d : ℝ) - 1 ≤ η * Real.log ((W : ℝ) - K + 1) →
    ((W : ℝ) - K + 1) ^ (1 - ε) ≤ T := by
  obtain ⟨η, hη, R₀, h⟩ := finiteBound_ge_rpow α hα hα1 ε hε
  refine ⟨η, hη, max R₀ (16 / α), ?_⟩
  intro W K d hfp hK1 hKW hd σ _ 𝒜 T hvalid hcost hR hn
  have h16 : 16 ≤ α * ((W : ℝ) - K + 1) := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hα] at this
    linarith
  obtain ⟨hL, hb⟩ := h _ ((le_max_left _ _).trans hR) d hd hn
  exact hb.trans (search_lower_bound hfp hK1 hKW hd 𝒜 hα hα1 hvalid hcost h16 hL)

/-- **Theorem 1, fixed depth (the stronger estimate).**  For fixed `d ≥ 2`, `α ∈ (0,1]` and
every `ε > 0`, for `R` large, `T ≥ (α - ε)(d-1)! R (ln ln R / ln R)^{d-1}`.  Proved through
Theorem 4. -/
theorem theorem1_fixed_depth {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {W K : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 →
    (α - ε) * ((d - 1).factorial : ℝ) * ((W : ℝ) - K + 1) *
      (Real.log (Real.log ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) ^ (d - 1) ≤ T :=
  theorem4_sharp hd hα hα1 hε

/-! ## Theorem 2 (batch profile) -/

section Info

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

/-- **Theorem 2.**  For `δ_ℓ > 0` (`ℓ < d - 1`, batches indexed from `0`), `δ_{d-1} = 0`,
and `C` bounding `exp(∑_{ℓ<r} p_{jℓ}(x)/δ_ℓ) (∑_{ℓ≤r} δ_ℓ + p_{jr}(x))` over the support of
`μ`, stochastic `j` and `r < d`: `𝓛 ≤ C D(μ ∥ P)`. -/
theorem theorem2 (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 1 ≤ d) (δ : ℕ → ℝ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ)
    (hδd : δ (d - 1) = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, 0 < μ x → ∀ j, Stochastic P j → ∀ r < d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
        (∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) ≤ C) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ C * klDiv μ (prodLaw P) :=
  batchProfile 𝒜 hP hμ hac hd δ hδ hδd hC0 hC

/-- **Theorem 2, one batch:** `𝓛 ≤ b D`. -/
theorem theorem2_one (𝒜 : RandAlg σ ι A O 1) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ b * klDiv μ (prodLaw P) :=
  batchProfile_one 𝒜 hP hμ hac hb0 hb

/-- **Theorem 2, `d ≥ 2` batches:** `𝓛 ≤ e (d-1) b D`. -/
theorem theorem2_load (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ Real.exp 1 * ((d : ℝ) - 1) * b * klDiv μ (prodLaw P) :=
  batchProfile_load 𝒜 hP hμ hac hd hb0 hb

/-! ## Theorem 3 (unrestricted trees; `d` arbitrary) -/

/-- **Theorem 3,** `D_⋆ ≤ W D`. -/
theorem theorem3_Dstar (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) :
    Dstar μ P ≤ (Fintype.card ι : ℝ) * klDiv μ (prodLaw P) :=
  Dstar_le hP hμ hac

/-- **Theorem 3,** `√𝓛 ≤ √(k b D) + 2^{-k} √(b D_⋆)` for every integer `k ≥ 1`. -/
theorem theorem3_sqrt (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (k * b * klDiv μ (prodLaw P)) + (1 / 2) ^ k * Real.sqrt (b * Dstar μ P) :=
  unrestricted_sqrt 𝒜 hP hμ hac hb0 hb k hk

/-- **Theorem 3,** `𝓛 = O(b ln(W+1)) D`, with constant `8`. -/
theorem theorem3_log (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤
      8 * b * Real.log ((Fintype.card ι : ℝ) + 1) * klDiv μ (prodLaw P) :=
  unrestricted_log 𝒜 hP hμ hac hb0 hb

/-- **Theorem 3,** `𝓛 ≤ 2 M b D` if every `p_j` takes at most `M` positive values on the
support of `μ`. -/
theorem theorem3_values (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) (M : ℕ)
    (hM : ∀ j, Stochastic P j →
      (((Finset.univ.filter fun x => 0 < μ x).image (𝒜.load j)).filter fun v => 0 < v).card ≤ M) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ 2 * M * b * klDiv μ (prodLaw P) :=
  unrestricted_values 𝒜 hP hμ hac hb0 hb M hM

end Info

/-! ## Theorem 4 -/

/-- **Theorem 4** (explicit form): absolute `A₀`, `η₀ > 0` such that for `A = ln(αR) ≥ A₀` and
`1 ≤ n = d - 1 ≤ η₀ ln R`,
`T ≥ αβR/U_n · exp(-65536 (θ + ln(eA)/A + n √(n ln(eM/n)/M)))`. -/
theorem theorem4_explicit : ∃ A₀ η₀ : ℝ, 0 < η₀ ∧ ∀ {W K d : ℕ}, SearchBalance.Brouwer W →
    1 ≤ K → K < W → 2 ≤ d →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {α T : ℝ},
    0 < α → α ≤ 1 →
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    A₀ ≤ Real.log (α * ((W : ℝ) - K + 1)) →
    ((d - 1 : ℕ) : ℝ) ≤ η₀ * Real.log ((W : ℝ) - K + 1) →
    α * (Real.log (α * ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) * ((W : ℝ) - K + 1) /
        Useq (Real.log ((W : ℝ) - K + 1)) (d - 1) *
      Real.exp (-(65536 * (rseq (Real.log ((W : ℝ) - K + 1)) 1 ^ (-(1 / 3 : ℝ)) +
        Real.log (Real.exp 1 * Real.log (α * ((W : ℝ) - K + 1))) /
          Real.log (α * ((W : ℝ) - K + 1)) +
        ((d - 1 : ℕ) : ℝ) * Real.sqrt (((d - 1 : ℕ) : ℝ) *
          Real.log (Real.exp 1 * Real.log ((W : ℝ) - K + 1) / ((d - 1 : ℕ) : ℝ)) /
            Real.log ((W : ℝ) - K + 1))))) ≤ T :=
  theorem4

/-- **Theorem 4, fixed depth:** `T ≥ (1 - O_d((J/M)^{1/3})) αR/U_n`. -/
theorem theorem4_fixed {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∃ R₀ : ℝ,
    ∀ {W K : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 →
    (1 - C * (Real.log (Real.log ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) ^
        (1 / 3 : ℝ)) * α * ((W : ℝ) - K + 1) / Useq (Real.log ((W : ℝ) - K + 1)) (d - 1) ≤ T :=
  theorem4_fixed_depth hd

/-- The ratios of Theorem 4: `U_0 = 1`, `U_k = r_k U_{k-1}`, `r_k (ln U_k - 1) = M`,
`ln U_k > 1`. -/
theorem theorem4_ratios {M : ℝ} (hM : 0 < M) (k : ℕ) (hk : 1 ≤ k) :
    Useq M 0 = 1 ∧ Useq M k = rseq M k * Useq M (k - 1) ∧
      rseq M k * (Real.log (Useq M k) - 1) = M ∧ 1 < Real.log (Useq M k) :=
  ⟨Useq_zero M, Useq_eq_rseq_mul hM hk, rseq_mul_log_Useq_sub_one M hk, one_lt_log_Useq M hk⟩

/-! ## Satisfiability of the hypotheses -/

/-- Read every position in batch `0` and output a position holding a one. -/
noncomputable def fullReadAlg (W d : ℕ) : RandAlg Unit (Fin W) Bool (Option (Fin W)) (d + 1) where
  q := fun _ => 1
  q_nonneg := fun _ => zero_le_one
  q_sum := by simp
  tree := fun _ =>
    { query := fun r _ => if r = 0 then univ else ∅
      out := fun x => by
        classical
        exact if h : ∃ j, x j = true then some (Classical.choose h) else none
      query_consistent := fun _ _ _ _ => rfl
      out_consistent := fun x y h => by
        have hxy : y = x := funext fun j => h 0 (Nat.succ_pos d) j (by simp)
        rw [hxy] }

theorem fullReadAlg_valid (W d K : ℕ) (hK : 1 ≤ K) (x : Fin W → Bool) (hx : wt x = K) :
    ∃ i, x i = true ∧ (1 : ℝ) ≤ (fullReadAlg W d).outProb (some i) x := by
  classical
  have hex : ∃ j, x j = true := by
    have hpos : 0 < (univ.filter fun j => x j = true).card := by
      unfold wt at hx; omega
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    exact ⟨j, (mem_filter.1 hj).2⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  unfold RandAlg.outProb fullReadAlg
  simp [hex]

theorem fullReadAlg_cost (W d : ℕ) (x : Fin W → Bool) :
    (fullReadAlg W d).expCost x = W := by
  classical
  unfold RandAlg.expCost fullReadAlg BatchAlg.cost BatchAlg.asked BatchAlg.askedBefore
  have h : ((range (d + 1)).biUnion fun r => if r = 0 then (univ : Finset (Fin W)) else ∅) =
      univ := by
    refine eq_univ_of_forall fun j => mem_biUnion.2 ⟨0, by simp, by simp⟩
  simp [h]

/-- The hypotheses of Theorems 1 and 4 are satisfiable at every size: for `1 ≤ K < W` and
any number `d + 1` of batches, reading all positions succeeds with probability `α = 1` at
cost `T = W`.  At `W = 17`, `K = 1`, one batch, also `αR ≥ 16` and `n ≤ L` hold. -/
theorem hypotheses_satisfiable (W d K : ℕ) (hK : 1 ≤ K) :
    ∃ 𝒜 : RandAlg Unit (Fin W) Bool (Option (Fin W)) (d + 1),
      (∀ x, wt x = K → ∃ i, x i = true ∧ (1 : ℝ) ≤ 𝒜.outProb (some i) x) ∧
      (∀ x, wt x = K → 𝒜.expCost x ≤ W) :=
  ⟨fullReadAlg W d, fun x hx => fullReadAlg_valid W d K hK x hx,
    fun x _ => (fullReadAlg_cost W d x).le⟩

theorem theorem1_side_conditions_satisfiable :
    16 ≤ (1 : ℝ) * (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) ∧
      (((0 + 1 : ℕ) : ℝ) - 1 ≤ Lpar (0 + 1) (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1)) := by
  refine ⟨by norm_num, ?_⟩
  unfold Lpar
  norm_num
  refine Real.log_nonneg ?_
  have : (1 : ℝ) ≤ (17 : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
  linarith

/-- The conclusion of Theorem 1 at the satisfying instance (non-vacuity check). -/
theorem theorem1_instance (hfp : SearchBalance.Brouwer 17) :
    min ((1 : ℝ) * (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) / 8192)
      ((1 : ℝ) * (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) *
        Real.log ((1 : ℝ) * (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) / (4 * Real.exp 1)) /
        (25.6 * Lpar (0 + 1) (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) *
          Gpar (Lpar (0 + 1) (((17 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1)) (0 + 1 - 1))) ≤
      ((17 : ℕ) : ℝ) :=
  theorem1_finite hfp le_rfl (by norm_num) le_rfl (fullReadAlg 17 0) one_pos le_rfl
    (fun x hx => fullReadAlg_valid 17 0 1 le_rfl x hx)
    (fun x _ => (fullReadAlg_cost 17 0 x).le)
    theorem1_side_conditions_satisfiable.1 theorem1_side_conditions_satisfiable.2

end AdaptiveSearch

#print axioms AdaptiveSearch.theorem1_finite
#print axioms AdaptiveSearch.theorem1_omega
#print axioms AdaptiveSearch.theorem1_growing_depth
#print axioms AdaptiveSearch.theorem1_fixed_depth
#print axioms AdaptiveSearch.theorem2
#print axioms AdaptiveSearch.theorem2_one
#print axioms AdaptiveSearch.theorem2_load
#print axioms AdaptiveSearch.theorem3_Dstar
#print axioms AdaptiveSearch.theorem3_sqrt
#print axioms AdaptiveSearch.theorem3_log
#print axioms AdaptiveSearch.theorem3_values
#print axioms AdaptiveSearch.theorem4_explicit
#print axioms AdaptiveSearch.theorem4_fixed
#print axioms AdaptiveSearch.theorem4_ratios
#print axioms AdaptiveSearch.hypotheses_satisfiable
#print axioms AdaptiveSearch.theorem1_instance
#print axioms AdaptiveSearch.unrestricted_constant
#print axioms AdaptiveSearch.theorem4_expansion
#print axioms AdaptiveSearch.ThreeTrees.ratio_limit
#print axioms AdaptiveSearch.ThreeTrees.counterexample
#print axioms AdaptiveSearch.zeroCost_outProb
#print axioms AdaptiveSearch.zeroCost_bound
#print axioms AdaptiveSearch.zeroCost_algorithm
#print axioms AdaptiveSearch.deterministic_search
#print axioms AdaptiveSearch.list_to_atom
#print axioms AdaptiveSearch.find1_restriction
#print axioms AdaptiveSearch.find1_lower_bound
#print axioms AdaptiveSearch.readK_tail
