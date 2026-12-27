module

public import Mathlib
public import Sharp

@[expose] public section

/-!
# The exact minimum for small `d` (Section `sec:numbers`, Proposition `pr:small`)

`μ_d` is the least `R_{Det_d}(U, V)` over pairs of `⌊d²/2⌋`-dimensional subspaces (over an
infinite field).  This file proves:

* `small_identity` (**Lemma `le:identity`**): for north-west diagrams `D₁`, `D₂`,
  `R_{Det_d}(D₁, D₂) ≤ w` iff the coefficient rank of `Det_d(I + A + B)` (unit families of `D₁`,
  `D₂`) is at most `w`.  Proof: invariance under `X ↦ P X Q` (`P` upper unitriangular, `Q` lower
  triangular invertible, which preserve north-west coordinate spaces), a UL decomposition of
  `Z + sI` for all but finitely many `s`, and degeneration `s → 0`.
* `small_card_le`, `small_le_of_pairOK`: the structure of the coefficients of `Det_d(I + A + B)`
  (each present term gives a coefficient `±1`; a nonzero entry forces the block pattern of
  Lemma `le:blocks`), and a triangular test minor gives a lower bound on the rank.
* `small_lower_of_cert`: every north-west diagram contains a member of a short list.
  The kernel checks `μ` terms in triangular position for every pair on that list. Restricting
  both coordinate spaces transfers their lower bound to all `U`, `V` of dimension `⌊d²/2⌋`
  via `exists_nw` of `Sharp.lean`.
* `small_cert_2` … `small_cert_6`: the certificates, checked by kernel evaluation.
* `small_upper`: explicit equal pairs (rows `(d/2 full rows)` for even `d`, rows
  `(d, …, d, ⌊d/2⌋, 0, …)` for odd `d`) with explicit decompositions into `μ_d` separated
  products, so `μ_d` is attained.
* `small_exact`, `small_bound`: `μ_d = 2, 4, 6, 18, 20` for `d = 2, …, 6`, and the width bound
  for ROABPs as in Theorem `th:main`.
-/

namespace DetOrbit

open MvPolynomial Finset Module

/-! ### The coefficients of `Det_d(I + A + B)` for two coordinate families -/

section Coeff

variable {K : Type*} [Field K] {d : ℕ}

/-- The identity matrix as a translation `Z = I` on the cells. -/
def smallOne (K : Type*) [Field K] (d : ℕ) (x : Fin d × Fin d) : K := if x.1 = x.2 then 1 else 0

/-- Which parts of the entry at `x` of `I + A + B` are present: label `0` the constant (a
diagonal cell), label `1` the `a`-variable (a cell of `D₁`), label `2` the `b`-variable (a cell
of `D₂`). -/
def smallOkc (D₁ D₂ : Finset (Fin d × Fin d)) (x : Fin d × Fin d) (l : Fin 3) : Prop :=
  (l = 0 ∧ x.1 = x.2) ∨ (l = 1 ∧ x ∈ D₁) ∨ (l = 2 ∧ x ∈ D₂)

instance (D₁ D₂ : Finset (Fin d × Fin d)) (x : Fin d × Fin d) (l : Fin 3) :
    Decidable (smallOkc D₁ D₂ x l) := by unfold smallOkc; infer_instance

/-- The entry at `x` of `I + A + B`, as a sum of its three possible parts. -/
noncomputable def smallEntry (K : Type*) [Field K] (D₁ D₂ : Finset (Fin d × Fin d))
    (x : Fin d × Fin d) : MvPolynomial (BVar d) K :=
  ∑ l : Fin 3, monomial (ex x l) (if smallOkc D₁ D₂ x l then (1 : K) else 0)

lemma small_sum_famA (Gc : Finset (Fin d × Fin d)) (x : Fin d × Fin d) (v : Fin (d * d) → BVar d) :
    ∑ k, C (famA (K := K) Gc k x) * X (v k) =
      C (if x ∈ Gc then 1 else 0) * X (v (cellE d x)) := by
  classical
  rw [Fintype.sum_eq_single (cellE d x)]
  · by_cases hx : x ∈ Gc <;> simp [famA, hx]
  · intro k hk
    have : famA (K := K) Gc k x = 0 := by
      unfold famA
      split_ifs
      · rw [Pi.single_apply, ite_eq_right]
        rintro rfl
        exact hk (by simp)
      · rfl
    simp [this]

lemma small_entry_eq (D₁ D₂ : Finset (Fin d × Fin d)) (x : Fin d × Fin d) :
    C (smallOne K d x) + ∑ k, C (famA D₁ k x) * X (Sum.inl k) +
      ∑ k, C (famA D₂ k x) * X (Sum.inr k) = smallEntry K D₁ D₂ x := by
  classical
  rw [small_sum_famA, small_sum_famA]
  simp only [smallEntry, Fin.sum_univ_three, ex, smallOkc, smallOne]
  by_cases h1 : x ∈ D₁ <;> by_cases h2 : x ∈ D₂ <;> by_cases h0 : x.1 = x.2 <;>
    simp [h1, h2, h0, ← C_mul_X_eq_monomial, ← C_apply]

/-- **The coefficients of `Det_d(I + A + B)`**, `A` and `B` the unit families of `D₁` and `D₂`:
a signed count of the terms `(σ, ℓ)` that are present and produce the monomial. -/
lemma small_coeff (D₁ D₂ : Finset (Fin d × Fin d)) (μ : BVar d →₀ ℕ) :
    (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)).coeff μ =
      ∑ σ : Equiv.Perm (Fin d), ∑ ℓ : Fin d → Fin 3,
        if expo σ ℓ = μ ∧ ∀ j, smallOkc D₁ D₂ (σ j, j) (ℓ j) then
          ((Equiv.Perm.sign σ : ℤ) : K) else 0 := by
  classical
  have hM : restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂) =
      (Matrix.of fun i j => smallEntry K D₁ D₂ (i, j)).det := by
    rw [restr, detPoly, AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    exact small_entry_eq D₁ D₂ (i, j)
  rw [hM, Matrix.det_apply, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  simp only [Matrix.of_apply, smallEntry]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [prod_monomial_eq, coeff_monomial, Finset.prod_boole]
  simp only [expo, Finset.mem_univ, true_implies]
  by_cases h1 : ∑ j, ex (σ j, j) (ℓ j) = μ <;>
    by_cases h2 : ∀ j, smallOkc D₁ D₂ (σ j, j) (ℓ j) <;> simp [h1, h2]

/-- A term `(σ, ℓ)` of the expansion of `Det_d(I + A + B)` is present. -/
def SmallValid (D₁ D₂ : Finset (Fin d × Fin d)) (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) :
    Prop :=
  ∀ j, smallOkc D₁ D₂ (σ j, j) (ℓ j)

lemma small_expo_inl_iff {σ σ' : Equiv.Perm (Fin d)} {ℓ ℓ' : Fin d → Fin 3}
    (he : expo σ ℓ = expo σ' ℓ') (i j : Fin d) :
    (ℓ j = 1 ∧ σ j = i) ↔ (ℓ' j = 1 ∧ σ' j = i) := by
  have := DFunLike.congr_fun he (Sum.inl (cellE d (i, j)))
  rwa [expo_inl, expo_inl, boole_eq_boole] at this

lemma small_expo_inr_iff {σ σ' : Equiv.Perm (Fin d)} {ℓ ℓ' : Fin d → Fin 3}
    (he : expo σ ℓ = expo σ' ℓ') (i j : Fin d) :
    (ℓ j = 2 ∧ σ j = i) ↔ (ℓ' j = 2 ∧ σ' j = i) := by
  have := DFunLike.congr_fun he (Sum.inr (cellE d (i, j)))
  rwa [expo_inr, expo_inr, boole_eq_boole] at this

lemma small_fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- A present term is determined by its monomial. -/
lemma small_unique {D₁ D₂ : Finset (Fin d × Fin d)} {σ σ' : Equiv.Perm (Fin d)}
    {ℓ ℓ' : Fin d → Fin 3} (h : SmallValid D₁ D₂ σ ℓ) (h' : SmallValid D₁ D₂ σ' ℓ')
    (he : expo σ ℓ = expo σ' ℓ') : σ = σ' ∧ ℓ = ℓ' := by
  have key : ∀ j, ℓ j = ℓ' j ∧ σ j = σ' j := by
    intro j
    rcases small_fin3 (ℓ j) with h0 | h1 | h2
    · have hs : σ j = j := by
        rcases h j with ⟨-, hx⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
        · exact hx
        · rw [h0] at hl; exact absurd hl (by decide)
        · rw [h0] at hl; exact absurd hl (by decide)
      rcases small_fin3 (ℓ' j) with h0' | h1' | h2'
      · have hs' : σ' j = j := by
          rcases h' j with ⟨-, hx⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
          · exact hx
          · rw [h0'] at hl; exact absurd hl (by decide)
          · rw [h0'] at hl; exact absurd hl (by decide)
        exact ⟨h0.trans h0'.symm, hs.trans hs'.symm⟩
      · have := ((small_expo_inl_iff he (σ' j) j).mpr ⟨h1', rfl⟩).1
        rw [h0] at this; exact absurd this (by decide)
      · have := ((small_expo_inr_iff he (σ' j) j).mpr ⟨h2', rfl⟩).1
        rw [h0] at this; exact absurd this (by decide)
    · obtain ⟨h1', hs⟩ := (small_expo_inl_iff he (σ j) j).mp ⟨h1, rfl⟩
      exact ⟨h1.trans h1'.symm, hs.symm⟩
    · obtain ⟨h2', hs⟩ := (small_expo_inr_iff he (σ j) j).mp ⟨h2, rfl⟩
      exact ⟨h2.trans h2'.symm, hs.symm⟩
  exact ⟨Equiv.ext fun j => (key j).2, funext fun j => (key j).1⟩

/-- The coefficient of the monomial of a present term is `± 1`. -/
lemma small_coeff_expo {D₁ D₂ : Finset (Fin d × Fin d)} {σ : Equiv.Perm (Fin d)}
    {ℓ : Fin d → Fin 3} (h : SmallValid D₁ D₂ σ ℓ) :
    (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)).coeff (expo σ ℓ) ≠ 0 := by
  classical
  rw [small_coeff, Finset.sum_eq_single σ, Finset.sum_eq_single ℓ, ite_eq_left ⟨rfl, h⟩]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · intro ℓ' _ hℓ'
    refine ite_eq_right fun hg => hℓ' ?_
    exact ((small_unique hg.2 h hg.1).2)
  · simp
  · intro σ' _ hσ'
    refine Finset.sum_eq_zero fun ℓ' _ => ite_eq_right fun hg => hσ' ?_
    exact (small_unique hg.2 h hg.1).1
  · simp

/-- A nonzero coefficient comes from a present term. -/
lemma small_exists_of_coeff_ne_zero {D₁ D₂ : Finset (Fin d × Fin d)} {μ : BVar d →₀ ℕ}
    (h : (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)).coeff μ ≠ 0) :
    ∃ σ ℓ, SmallValid D₁ D₂ σ ℓ ∧ expo σ ℓ = μ := by
  classical
  by_contra hne
  push Not at hne
  apply h
  rw [small_coeff]
  exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ℓ _ =>
    ite_eq_right fun hg => absurd hg.1 (hne σ ℓ hg.2)

/-- The `a`-part of the monomial of a term: the cells with label `1`. -/
noncomputable def smallRowMon (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) : BVar d →₀ ℕ :=
  ∑ c ∈ univ.filter (fun c : Fin d × Fin d => ℓ c.2 = 1 ∧ σ c.2 = c.1),
    Finsupp.single (Sum.inl (cellE d c)) 1

/-- The `b`-part of the monomial of a term: the cells with label `2`. -/
noncomputable def smallColMon (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) : BVar d →₀ ℕ :=
  ∑ c ∈ univ.filter (fun c : Fin d × Fin d => ℓ c.2 = 2 ∧ σ c.2 = c.1),
    Finsupp.single (Sum.inr (cellE d c)) 1

lemma small_expo_eq (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) :
    expo σ ℓ = smallRowMon σ ℓ + smallColMon σ ℓ :=
  (expo_eq_iff σ ℓ _ _).mpr ⟨fun c => by simp, fun c => by simp⟩

/-- The pattern of an entry `(a-part of t₁, b-part of t₂)` of the coefficient matrix: the rows
of the two parts are disjoint, the columns are disjoint, and the union of the rows is the union
of the columns. -/
def SmallConds (σ₁ : Equiv.Perm (Fin d)) (ℓ₁ : Fin d → Fin 3) (σ₂ : Equiv.Perm (Fin d))
    (ℓ₂ : Fin d → Fin 3) : Prop :=
  (∀ x, ¬((∃ j, ℓ₁ j = 1 ∧ σ₁ j = x) ∧ (∃ j, ℓ₂ j = 2 ∧ σ₂ j = x))) ∧
    (∀ x, ¬(ℓ₁ x = 1 ∧ ℓ₂ x = 2)) ∧
    (∀ x, ((∃ j, ℓ₁ j = 1 ∧ σ₁ j = x) ∨ (∃ j, ℓ₂ j = 2 ∧ σ₂ j = x)) ↔ (ℓ₁ x = 1 ∨ ℓ₂ x = 2))

/-- **Zero pattern** (the block structure of Lemma `le:blocks`): if the entry
`(a-part of t₁, b-part of t₂)` is nonzero, then it has the pattern `SmallConds`. -/
lemma small_conds_of_coeff_ne_zero {D₁ D₂ : Finset (Fin d × Fin d)} {σ₁ σ₂ : Equiv.Perm (Fin d)}
    {ℓ₁ ℓ₂ : Fin d → Fin 3}
    (h : (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)).coeff
      (smallRowMon σ₁ ℓ₁ + smallColMon σ₂ ℓ₂) ≠ 0) :
    SmallConds σ₁ ℓ₁ σ₂ ℓ₂ := by
  obtain ⟨σ, ℓ, hv, he⟩ := small_exists_of_coeff_ne_zero h
  obtain ⟨h1, h2⟩ := (expo_eq_iff σ ℓ _ _).mp he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  -- `h1 c : (ℓ c.2 = 1 ∧ σ c.2 = c.1) ↔ (ℓ₁ c.2 = 1 ∧ σ₁ c.2 = c.1)`, same for `h2`
  have a1 : ∀ j, ℓ₁ j = 1 → ℓ j = 1 ∧ σ j = σ₁ j := fun j hj => (h1 (σ₁ j, j)).mpr ⟨hj, rfl⟩
  have a2 : ∀ j, ℓ₂ j = 2 → ℓ j = 2 ∧ σ j = σ₂ j := fun j hj => (h2 (σ₂ j, j)).mpr ⟨hj, rfl⟩
  have b1 : ∀ j, ℓ j = 1 → ℓ₁ j = 1 := fun j hj => ((h1 (σ j, j)).mp ⟨hj, rfl⟩).1
  have b2 : ∀ j, ℓ j = 2 → ℓ₂ j = 2 := fun j hj => ((h2 (σ j, j)).mp ⟨hj, rfl⟩).1
  have hfix : ∀ j, ℓ j = 0 → σ j = j := by
    intro j hj
    rcases hv j with ⟨-, hx⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
    · exact hx
    · rw [hj] at hl; exact absurd hl (by decide)
    · rw [hj] at hl; exact absurd hl (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨j, hj, rfl⟩, ⟨j', hj', hx⟩⟩
    obtain ⟨e1, s1⟩ := a1 j hj
    obtain ⟨e2, s2⟩ := a2 j' hj'
    have : j' = j := σ.injective (by rw [s1, s2, hx])
    subst this
    rw [e1] at e2; exact absurd e2 (by decide)
  · rintro x ⟨hx1, hx2⟩
    have := (a1 x hx1).1
    rw [(a2 x hx2).1] at this; exact absurd this (by decide)
  · intro x
    have hcol : (ℓ₁ x = 1 ∨ ℓ₂ x = 2) ↔ ℓ x ≠ 0 := by
      constructor
      · rintro (hx | hx)
        · rw [(a1 x hx).1]; decide
        · rw [(a2 x hx).1]; decide
      · intro hx
        rcases small_fin3 (ℓ x) with h0 | h1' | h2'
        · exact absurd h0 hx
        · exact Or.inl (b1 x h1')
        · exact Or.inr (b2 x h2')
    have hrow : ((∃ j, ℓ₁ j = 1 ∧ σ₁ j = x) ∨ (∃ j, ℓ₂ j = 2 ∧ σ₂ j = x)) ↔
        ∃ j, ℓ j ≠ 0 ∧ σ j = x := by
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · obtain ⟨e, s⟩ := a1 j hj
          exact ⟨j, by rw [e]; decide, s⟩
        · obtain ⟨e, s⟩ := a2 j hj
          exact ⟨j, by rw [e]; decide, s⟩
      · rintro ⟨j, hj, rfl⟩
        rcases small_fin3 (ℓ j) with h0 | h1' | h2'
        · exact absurd h0 hj
        · obtain ⟨e, s⟩ := (h1 (σ j, j)).mp ⟨h1', rfl⟩
          exact Or.inl ⟨j, e, s⟩
        · obtain ⟨e, s⟩ := (h2 (σ j, j)).mp ⟨h2', rfl⟩
          exact Or.inr ⟨j, e, s⟩
    rw [hrow, hcol]
    constructor
    · rintro ⟨j, hj, rfl⟩ h0
      have := hfix _ h0
      rw [σ.injective this] at h0
      exact hj h0
    · intro hx
      refine ⟨σ.symm x, fun h0 => ?_, σ.apply_symm_apply x⟩
      have := hfix _ h0
      rw [σ.apply_symm_apply] at this
      rw [← this] at h0
      exact hx (by simpa using h0)


/-- The unit family of `D` lies in the coordinate space of `D`. -/
lemma small_famA_mem (D : Finset (Fin d × Fin d)) (k : Fin (d * d)) :
    famA (K := K) D k ∈ coordSpace D := by
  unfold famA
  split_ifs with hk
  · exact Submodule.subset_span ⟨_, hk, rfl⟩
  · exact Submodule.zero_mem _

lemma small_rowMon_support (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) :
    ↑(smallRowMon σ ℓ).support ⊆ Set.range (Sum.inl : Fin (d * d) → BVar d) := by
  intro x hx
  rcases x with k | k
  · exact ⟨k, rfl⟩
  · exfalso
    exact (Finsupp.mem_support_iff.mp hx) (sumInl_inr _ k)

lemma small_colMon_support (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) :
    ↑(smallColMon σ ℓ).support ⊆ (Set.range (Sum.inl : Fin (d * d) → BVar d))ᶜ := by
  intro x hx
  rcases x with k | k
  · exfalso
    exact (Finsupp.mem_support_iff.mp hx) (sumInr_inl _ k)
  · rintro ⟨y, hy⟩
    exact Sum.inl_ne_inr hy

/-- **Triangular test minors at `Z = I`.**  Let `(σ_k, ℓ_k)`, `k < N`, be present terms such
that the entry `(a-part of term k, b-part of term l)` does not have the pattern `SmallConds`
for `k < l`.  Then the test matrix with rows the `a`-parts and columns the `b`-parts is lower
triangular with diagonal entries `± 1`, so `Det_d(I + A + B)` is not a sum of fewer than `N`
separated products, over any field. -/
theorem small_card_le {D₁ D₂ : Finset (Fin d × Fin d)} {N w : ℕ}
    (σs : Fin N → Equiv.Perm (Fin d)) (ℓs : Fin N → Fin d → Fin 3)
    (hv : ∀ k, SmallValid D₁ D₂ (σs k) (ℓs k))
    (htri : ∀ k l, k < l → ¬SmallConds (σs k) (ℓs k) (σs l) (ℓs l))
    (h : Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)) w) :
    N ≤ w := by
  classical
  set g := restr (detPoly K d) (smallOne K d) (famA (K := K) D₁) (famA D₂) with hg
  set M : Matrix (Fin N) (Fin N) K :=
    Matrix.of fun k l => g.coeff (smallRowMon (σs k) (ℓs k) + smallColMon (σs l) (ℓs l))
  have hlow : M.BlockTriangular OrderDual.toDual := by
    intro k l hkl
    by_contra hne
    exact htri k l hkl (small_conds_of_coeff_ne_zero hne)
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular M hlow]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    simp only [M, Matrix.of_apply, ← small_expo_eq]
    exact small_coeff_expo (hv k)
  have := h.card_le_of_testMinor (fun k => smallRowMon (σs k) (ℓs k))
    (fun l => smallColMon (σs l) (ℓs l)) (fun k => small_rowMon_support _ _)
    (fun l => small_colMon_support _ _) hdet
  simpa using this

end Coeff

/-! ### Bitmasks and computational terms -/

section Compute

/-- The bitmask with the bits `f j` for the `j < n` with `p j`. -/
def smallMask (p : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => smallMask p f n ||| (if p n then 2 ^ f n else 0)

lemma small_testBit_mask (p : ℕ → Bool) (f : ℕ → ℕ) (n x : ℕ) :
    (smallMask p f n).testBit x = true ↔ ∃ j < n, p j = true ∧ f j = x := by
  induction n with
  | zero => simp [smallMask]
  | succ n ih =>
    rw [smallMask, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | h)
      · exact ⟨j, by omega, h1, h2⟩
      · split_ifs at h with hp
        · rw [Nat.testBit_two_pow] at h
          exact ⟨n, by omega, hp, by simpa using h⟩
        · simp at h
    · rintro ⟨j, hj, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, hj, h1, h2⟩
      · right
        rw [ite_eq_left h1, Nat.testBit_two_pow]
        simpa using h2

/-- `smallAll p n` checks `p j` for all `j < n`. -/
def smallAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => smallAll p n && p n

lemma small_all_iff (p : ℕ → Bool) (n : ℕ) : smallAll p n = true ↔ ∀ j < n, p j = true := by
  induction n with
  | zero => simp [smallAll]
  | succ n ih =>
    rw [smallAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

/-- A computational term: entry `j` is the pair `(σ j, ℓ j)`. -/
abbrev CTerm := List (ℕ × ℕ)

/-- The row `σ j` of the term at column `j`. -/
def ctS (t : CTerm) (j : ℕ) : ℕ := (t.getD j (0, 0)).1

/-- The label `ℓ j` of the term at column `j`. -/
def ctL (t : CTerm) (j : ℕ) : ℕ := (t.getD j (0, 0)).2

/-- The diagram with row lengths `rl` (row `i` has the cells `(i, j)`, `j < rl[i]`). -/
def smallDof (d : ℕ) (rl : List ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun c => c.2.val < rl.getD c.1.val 0

/-- The entry at column `j` of the term is present (in the diagrams with row lengths `rl₁`,
`rl₂`). -/
def smallOkB (rl₁ rl₂ : List ℕ) (t : CTerm) (j : ℕ) : Bool :=
  (ctL t j == 0 && ctS t j == j) || (ctL t j == 1 && decide (j < rl₁.getD (ctS t j) 0)) ||
    (ctL t j == 2 && decide (j < rl₂.getD (ctS t j) 0))

/-- The term is present: all entries are present and `σ` hits every row. -/
def smallValidB (d : ℕ) (rl₁ rl₂ : List ℕ) (t : CTerm) : Bool :=
  smallAll (fun j => decide (ctS t j < d) && smallOkB rl₁ rl₂ t j) d &&
    (smallMask (fun _ => true) (ctS t) d == 2 ^ d - 1)

/-- The row map of a term as a map on `Fin d`. -/
def ctSF {d : ℕ} (t : CTerm) (j : Fin d) : Fin d := ⟨ctS t j % d, Nat.mod_lt _ j.pos⟩

/-- The labels of a term. -/
def ctLF {d : ℕ} (t : CTerm) (j : Fin d) : Fin 3 := ⟨ctL t j % 3, Nat.mod_lt _ (by norm_num)⟩

open Classical in
/-- The permutation of a term (the identity if the row map is not onto). -/
noncomputable def ctSig {d : ℕ} (t : CTerm) : Equiv.Perm (Fin d) :=
  if h : Function.Surjective (ctSF (d := d) t) then
    Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr h, h⟩
  else 1

variable {d : ℕ} {rl₁ rl₂ : List ℕ} {t : CTerm}

lemma small_valid_lt (hv : smallValidB d rl₁ rl₂ t = true) {j : ℕ} (hj : j < d) :
    ctS t j < d ∧ smallOkB rl₁ rl₂ t j = true := by
  unfold smallValidB at hv
  rw [Bool.and_eq_true, small_all_iff] at hv
  have := hv.1 j hj
  rw [Bool.and_eq_true, decide_eq_true_iff] at this
  exact this

lemma small_ctSF_val (hv : smallValidB d rl₁ rl₂ t = true) (j : Fin d) :
    (ctSF t j : ℕ) = ctS t j :=
  Nat.mod_eq_of_lt (small_valid_lt hv j.2).1

lemma small_ctL_lt (hv : smallValidB d rl₁ rl₂ t = true) {j : ℕ} (hj : j < d) : ctL t j < 3 := by
  have := (small_valid_lt hv hj).2
  unfold smallOkB at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff] at this
  omega

lemma small_ctLF_val (hv : smallValidB d rl₁ rl₂ t = true) (j : Fin d) :
    (ctLF t j : ℕ) = ctL t j :=
  Nat.mod_eq_of_lt (small_ctL_lt hv j.2)

lemma small_ctSF_surj (hv : smallValidB d rl₁ rl₂ t = true) :
    Function.Surjective (ctSF (d := d) t) := by
  intro x
  unfold smallValidB at hv
  rw [Bool.and_eq_true, beq_iff_eq] at hv
  have hb : (smallMask (fun _ => true) (ctS t) d).testBit x = true := by
    rw [hv.2, Nat.testBit_two_pow_sub_one]
    simp
  obtain ⟨j, hj, -, hjx⟩ := (small_testBit_mask _ _ _ _).mp hb
  refine ⟨⟨j, hj⟩, Fin.ext ?_⟩
  show ctS t j % d = x
  rw [hjx, Nat.mod_eq_of_lt x.2]

lemma small_ctSig_apply (hv : smallValidB d rl₁ rl₂ t = true) (j : Fin d) :
    ctSig t j = ctSF t j := by
  unfold ctSig
  rw [dite_eq_left (small_ctSF_surj hv)]
  rfl

lemma small_ctSig_val (hv : smallValidB d rl₁ rl₂ t = true) (j : Fin d) :
    (ctSig t j : ℕ) = ctS t j := by
  rw [small_ctSig_apply hv, small_ctSF_val hv]

/-- A valid computational term gives a present term. -/
lemma small_valid (hv : smallValidB d rl₁ rl₂ t = true) :
    SmallValid (smallDof d rl₁) (smallDof d rl₂) (ctSig t) (ctLF t) := by
  intro j
  have h := (small_valid_lt hv j.2).2
  have hs := small_ctSig_val hv j
  have hl := small_ctLF_val hv j
  unfold smallOkB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff] at h
  unfold smallOkc smallDof
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext (by rw [hl, h1]; rfl), Fin.ext (by rw [hs, h2])⟩
  · exact Or.inr (Or.inl ⟨Fin.ext (by rw [hl, h1]; rfl), by rw [hs]; exact h2⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext (by rw [hl, h1]; rfl), by rw [hs]; exact h2⟩)

/-- The row mask of the `a`-part of a term. -/
def cR1 (d : ℕ) (t : CTerm) : ℕ := smallMask (fun j => ctL t j == 1) (ctS t) d
/-- The column mask of the `a`-part of a term. -/
def cC1 (d : ℕ) (t : CTerm) : ℕ := smallMask (fun j => ctL t j == 1) id d
/-- The row mask of the `b`-part of a term. -/
def cR2 (d : ℕ) (t : CTerm) : ℕ := smallMask (fun j => ctL t j == 2) (ctS t) d
/-- The column mask of the `b`-part of a term. -/
def cC2 (d : ℕ) (t : CTerm) : ℕ := smallMask (fun j => ctL t j == 2) id d

lemma small_label_iff (hv : smallValidB d rl₁ rl₂ t = true) (j : Fin d) (a : Fin 3) :
    (ctL t j == (a : ℕ)) = true ↔ ctLF t j = a := by
  rw [beq_iff_eq, Fin.ext_iff, small_ctLF_val hv]

lemma small_testBit_R (hv : smallValidB d rl₁ rl₂ t = true) (a : Fin 3) (x : ℕ) :
    (smallMask (fun j => ctL t j == (a : ℕ)) (ctS t) d).testBit x = true ↔
      ∃ j : Fin d, ctLF t j = a ∧ (ctSig t j : ℕ) = x := by
  rw [small_testBit_mask]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨⟨j, hj⟩, (small_label_iff hv ⟨j, hj⟩ a).mp h1, by rw [small_ctSig_val hv]; exact h2⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, j.2, (small_label_iff hv j a).mpr h1, by rw [← small_ctSig_val hv]; exact h2⟩

lemma small_testBit_C (hv : smallValidB d rl₁ rl₂ t = true) (a : Fin 3) (x : ℕ) :
    (smallMask (fun j => ctL t j == (a : ℕ)) id d).testBit x = true ↔
      ∃ j : Fin d, ctLF t j = a ∧ (j : ℕ) = x := by
  rw [small_testBit_mask]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨⟨j, hj⟩, (small_label_iff hv ⟨j, hj⟩ a).mp h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, j.2, (small_label_iff hv j a).mpr h1, h2⟩

/-- The computational test for the pattern `SmallConds` of the entry with row part `r` and
column part `c` (row and column masks). -/
def smallNz (r c : ℕ × ℕ) : Bool :=
  (r.1 &&& c.1 == 0) && (r.2 &&& c.2 == 0) && (r.1 ||| c.1 == r.2 ||| c.2)

lemma small_nz_of_conds {t₁ t₂ : CTerm} (hv₁ : smallValidB d rl₁ rl₂ t₁ = true)
    (hv₂ : smallValidB d rl₁ rl₂ t₂ = true)
    (hc : SmallConds (ctSig (d := d) t₁) (ctLF t₁) (ctSig t₂) (ctLF t₂)) :
    smallNz (cR1 d t₁, cC1 d t₁) (cR2 d t₂, cC2 d t₂) = true := by
  obtain ⟨c1, c2, c3⟩ := hc
  have R1 := small_testBit_R hv₁ 1
  have C1 := small_testBit_C hv₁ 1
  have R2 := small_testBit_R hv₂ 2
  have C2 := small_testBit_C hv₂ 2
  simp only [Fin.val_one, Fin.val_two] at R1 C1 R2 C2
  unfold smallNz cR1 cC1 cR2 cC2
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨Nat.eq_of_testBit_eq fun x => ?_, Nat.eq_of_testBit_eq fun x => ?_⟩,
    Nat.eq_of_testBit_eq fun x => ?_⟩
  · rw [Nat.testBit_land, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_contra hx
    push Not at hx
    simp only [ne_eq, Bool.not_eq_false] at hx
    obtain ⟨j, hj1, hjx⟩ := (R1 x).mp hx.1
    obtain ⟨j', hj2, hjx'⟩ := (R2 x).mp hx.2
    exact c1 (ctSig t₁ j) ⟨⟨j, hj1, rfl⟩, ⟨j', hj2, Fin.ext (by rw [hjx, hjx'])⟩⟩
  · rw [Nat.testBit_land, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_contra hx
    push Not at hx
    simp only [ne_eq, Bool.not_eq_false] at hx
    obtain ⟨j, hj1, rfl⟩ := (C1 x).mp hx.1
    obtain ⟨j', hj2, hjx'⟩ := (C2 j).mp hx.2
    exact c2 j ⟨hj1, by rw [← Fin.ext hjx']; exact hj2⟩
  · rw [Nat.testBit_lor, Nat.testBit_lor, Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true,
      R1, R2, C1, C2]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · rcases (c3 (ctSig t₁ j)).mp (Or.inl ⟨j, hj, rfl⟩) with h | h
        · exact Or.inl ⟨_, h, rfl⟩
        · exact Or.inr ⟨_, h, rfl⟩
      · rcases (c3 (ctSig t₂ j)).mp (Or.inr ⟨j, hj, rfl⟩) with h | h
        · exact Or.inl ⟨_, h, rfl⟩
        · exact Or.inr ⟨_, h, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · rcases (c3 j).mpr (Or.inl hj) with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩
        · exact Or.inl ⟨j', h1, by rw [h2]⟩
        · exact Or.inr ⟨j', h1, by rw [h2]⟩
      · rcases (c3 j).mpr (Or.inr hj) with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩
        · exact Or.inl ⟨j', h1, by rw [h2]⟩
        · exact Or.inr ⟨j', h1, by rw [h2]⟩


/-! ### From a certificate list to a test minor -/

/-- The bits below `d` of `m`, increasing. -/
def smallBits (d m : ℕ) : List ℕ := (List.range d).filter fun i => m.testBit i

/-- The term of an entry `((R₁, C₁), (R₂, C₂))`: the `a`-part matches the rows `R₁` to the
columns `C₁` (the lowest selected row to the leftmost selected column), the `b`-part matches
`R₂` to `C₂` in the same way, the other columns are fixed points.  This construction is not
trusted: the checker `smallTripleOK` validates its output. -/
def smallBuild (d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : CTerm :=
  let base : CTerm := (List.range d).map fun j => (j, 0)
  let t1 := (List.zip (smallBits d p.1.1).reverse (smallBits d p.1.2)).foldl
    (fun t rc => t.set rc.2 (rc.1, 1)) base
  (List.zip (smallBits d p.2.1).reverse (smallBits d p.2.2)).foldl
    (fun t rc => t.set rc.2 (rc.1, 2)) t1

/-- The term `t` is present and its two parts have the row and column masks of `p`. -/
def smallTermOK (d : ℕ) (rl₁ rl₂ : List ℕ) (t : CTerm) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  smallValidB d rl₁ rl₂ t && (cR1 d t == p.1.1) && (cC1 d t == p.1.2) && (cR2 d t == p.2.1) &&
    (cC2 d t == p.2.2)

/-- The certificate check of one diagonal entry. -/
def smallTripleOK (d : ℕ) (rl₁ rl₂ : List ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  smallTermOK d rl₁ rl₂ (smallBuild d p) p

lemma small_tripleOK_spec {d : ℕ} {rl₁ rl₂ : List ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : smallTripleOK d rl₁ rl₂ p = true) :
    smallValidB d rl₁ rl₂ (smallBuild d p) = true ∧
      (cR1 d (smallBuild d p), cC1 d (smallBuild d p)) = p.1 ∧
      (cR2 d (smallBuild d p), cC2 d (smallBuild d p)) = p.2 := by
  unfold smallTripleOK smallTermOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, Prod.ext h2 h3, Prod.ext h4 h5⟩

/-- **A certificate list gives a lower bound.**  If every entry of `out` passes
`smallTripleOK` and the list is triangular for `smallNz`, then `Det_d(I + A + B)` (unit
families of the diagrams with row lengths `rl₁`, `rl₂`) is not a sum of fewer than
`out.length` separated products, over any field. -/
theorem small_card_le_of_list {K : Type*} [Field K] {d w : ℕ} {rl₁ rl₂ : List ℕ}
    (out : List ((ℕ × ℕ) × (ℕ × ℕ))) (hok : ∀ p ∈ out, smallTripleOK d rl₁ rl₂ p = true)
    (htri : out.Pairwise fun p q => smallNz p.1 q.2 = false)
    (h : Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d)
      (famA (smallDof d rl₁)) (famA (smallDof d rl₂))) w) :
    out.length ≤ w := by
  have hspec : ∀ k : Fin out.length, _ := fun k => small_tripleOK_spec (hok _ (List.get_mem out k))
  refine small_card_le (fun k => ctSig (smallBuild d (out.get k)))
    (fun k => ctLF (smallBuild d (out.get k))) (fun k => small_valid (hspec k).1) ?_ h
  intro k l hkl hc
  have h1 := small_nz_of_conds (hspec k).1 (hspec l).1 hc
  rw [(hspec k).2.1, (hspec l).2.2] at h1
  have h2 := List.pairwise_iff_get.mp htri k l hkl
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ### First fit -/

/-- **First fit.**  Go through the rows; pair each row with the first remaining column with a
nonzero entry, then discard all remaining columns with a nonzero entry in that row.  The output
is triangular: an earlier row has zero entries in all later columns. -/
def smallFF {α β : Type*} (nz : α → β → Bool) : List α → List β → List (α × β)
  | [], _ => []
  | r :: rs, cs =>
    match cs.find? (nz r) with
    | some c => (r, c) :: smallFF nz rs (cs.filter fun c' => !nz r c')
    | none => smallFF nz rs cs

lemma small_ff_spec {α β : Type*} (nz : α → β → Bool) (rs : List α) (cs : List β) :
    (∀ p ∈ smallFF nz rs cs, nz p.1 p.2 = true ∧ p.1 ∈ rs ∧ p.2 ∈ cs) ∧
      (smallFF nz rs cs).Pairwise fun p q => nz p.1 q.2 = false := by
  induction rs generalizing cs with
  | nil => simp [smallFF]
  | cons r rs ih =>
    cases hf : cs.find? (nz r) with
    | none =>
      simp only [smallFF, hf]
      obtain ⟨h1, h2⟩ := ih cs
      exact ⟨fun p hp => ⟨(h1 p hp).1, List.mem_cons_of_mem _ (h1 p hp).2.1, (h1 p hp).2.2⟩, h2⟩
    | some c =>
      simp only [smallFF, hf]
      obtain ⟨h1, h2⟩ := ih (cs.filter fun c' => !nz r c')
      refine ⟨fun p hp => ?_, List.Pairwise.cons (fun q hq => ?_) h2⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨List.find?_some hf, List.mem_cons_self .., List.mem_of_find?_eq_some hf⟩
        · obtain ⟨a, b, c'⟩ := h1 p hp
          exact ⟨a, List.mem_cons_of_mem _ b, (List.mem_filter.mp c').1⟩
      · have := (List.mem_filter.mp (h1 q hq).2.2).2
        simpa using this

/-- First fit block by block, stopping once `n` pairs are found. -/
def smallBFF {α β : Type*} (nz : α → β → Bool) : ℕ → List (List α × List β) → List (α × β)
  | _, [] => []
  | n, b :: bs =>
    if n = 0 then [] else smallFF nz b.1 b.2 ++ smallBFF nz (n - (smallFF nz b.1 b.2).length) bs

lemma small_bff_spec {α β : Type*} (nz : α → β → Bool) (n : ℕ) (bs : List (List α × List β))
    (hsep : bs.Pairwise fun b b' => ∀ r ∈ b.1, ∀ c ∈ b'.2, nz r c = false) :
    (∀ p ∈ smallBFF nz n bs, nz p.1 p.2 = true ∧ ∃ b ∈ bs, p.1 ∈ b.1 ∧ p.2 ∈ b.2) ∧
      (smallBFF nz n bs).Pairwise fun p q => nz p.1 q.2 = false := by
  induction bs generalizing n with
  | nil => simp [smallBFF]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hsep
    unfold smallBFF
    split_ifs with hn
    · simp
    obtain ⟨f1, f2⟩ := small_ff_spec nz b.1 b.2
    obtain ⟨i1, i2⟩ := ih (n - (smallFF nz b.1 b.2).length) hsep.2
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨f2, i2, fun p hp q hq => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact ⟨(f1 p hp).1, b, List.mem_cons_self .., (f1 p hp).2.1, (f1 p hp).2.2⟩
      · obtain ⟨a, b', hb', c, c'⟩ := i1 p hp
        exact ⟨a, b', List.mem_cons_of_mem _ hb', c, c'⟩
    · obtain ⟨-, b', hb', -, hc⟩ := i1 q hq
      exact hsep.1 b' hb' p.1 (f1 p hp).2.1 q.2 hc

/-! ### Blocks -/

/-- The row `(P ∪ I, Q ∪ I)` of the block `(P, Q)` (if `I`, `P`, `Q` are disjoint). -/
def smallRowOf (P Q I : ℕ) : Option (ℕ × ℕ) :=
  if (I &&& (P ||| Q) == 0) && (P &&& Q == 0) then some (P ||| I, Q ||| I) else none

/-- The column `(Q ∪ J, P ∪ J)` of the block `(P, Q)` (if `J`, `P`, `Q` are disjoint). -/
def smallColOf (P Q J : ℕ) : Option (ℕ × ℕ) :=
  if (J &&& (P ||| Q) == 0) && (P &&& Q == 0) then some (Q ||| J, P ||| J) else none

/-- A block: its key `(P, Q)`, the sets `I` of its rows and the sets `J` of its columns. -/
abbrev STrip := (ℕ × ℕ) × List ℕ × List ℕ

/-- The rows and columns of a block. -/
def smallBlock (b : STrip) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (b.2.1.filterMap (smallRowOf b.1.1 b.1.2), b.2.2.filterMap (smallColOf b.1.1 b.1.2))

/-- The lexicographic order of keys. -/
def smallKeyLT (a b : ℕ × ℕ) : Bool := decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

/-- The keys of consecutive blocks increase. -/
def smallKeysOK : List STrip → Bool
  | a :: b :: l => smallKeyLT a.1 b.1 && smallKeysOK (b :: l)
  | _ => true

lemma small_keyLT_trans {a b c : ℕ × ℕ} (h1 : smallKeyLT a b = true)
    (h2 : smallKeyLT b c = true) : smallKeyLT a c = true := by
  unfold smallKeyLT at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at *
  omega

lemma small_keysOK_cons {a : STrip} {l : List STrip} (h : smallKeysOK (a :: l) = true) :
    (∀ b ∈ l, smallKeyLT a.1 b.1 = true) ∧ smallKeysOK l = true := by
  induction l generalizing a with
  | nil => simp [smallKeysOK]
  | cons b l ih =>
    unfold smallKeysOK at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨fun c hc => ?_, h.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact small_keyLT_trans h.1 (h1 c hc)

lemma small_keysOK_pairwise {l : List STrip} (h : smallKeysOK l = true) :
    l.Pairwise fun a b => a.1 ≠ b.1 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := small_keysOK_cons h
    refine List.Pairwise.cons (fun b hb he => ?_) (ih h2)
    have := h1 b hb
    rw [he] at this
    unfold smallKeyLT at this
    simp at this

/-- Entries between different blocks vanish (bit arithmetic). -/
lemma small_sep_bits {P Q I P' Q' J : ℕ} (h1 : I &&& (P ||| Q) = 0) (h2 : P &&& Q = 0)
    (h3 : J &&& (P' ||| Q') = 0) (h4 : P' &&& Q' = 0) (e1 : (P ||| I) &&& (Q' ||| J) = 0)
    (e2 : (Q ||| I) &&& (P' ||| J) = 0) (e3 : (P ||| I) ||| (Q' ||| J) = (Q ||| I) ||| (P' ||| J)) :
    P = P' ∧ Q = Q' := by
  have key : ∀ n, P.testBit n = P'.testBit n ∧ Q.testBit n = Q'.testBit n := by
    intro n
    have a1 := congrArg (fun m => Nat.testBit m n) h1
    have a2 := congrArg (fun m => Nat.testBit m n) h2
    have a3 := congrArg (fun m => Nat.testBit m n) h3
    have a4 := congrArg (fun m => Nat.testBit m n) h4
    have a5 := congrArg (fun m => Nat.testBit m n) e1
    have a6 := congrArg (fun m => Nat.testBit m n) e2
    have a7 := congrArg (fun m => Nat.testBit m n) e3
    simp only [Nat.testBit_land, Nat.testBit_lor, Nat.zero_testBit] at a1 a2 a3 a4 a5 a6 a7
    revert a1 a2 a3 a4 a5 a6 a7
    cases P.testBit n <;> cases Q.testBit n <;> cases I.testBit n <;> cases P'.testBit n <;>
      cases Q'.testBit n <;> cases J.testBit n <;> decide
  exact ⟨Nat.eq_of_testBit_eq fun n => (key n).1, Nat.eq_of_testBit_eq fun n => (key n).2⟩

lemma small_sep_block {b b' : STrip} (hne : b.1 ≠ b'.1) :
    ∀ r ∈ (smallBlock b).1, ∀ c ∈ (smallBlock b').2, smallNz r c = false := by
  intro r hr c hc
  simp only [smallBlock, List.mem_filterMap] at hr hc
  obtain ⟨I, -, hI⟩ := hr
  obtain ⟨J, -, hJ⟩ := hc
  unfold smallRowOf at hI
  unfold smallColOf at hJ
  split_ifs at hI with hI'
  split_ifs at hJ with hJ'
  cases hI
  cases hJ
  simp only [Bool.and_eq_true, beq_iff_eq] at hI' hJ'
  by_contra hnz
  simp only [smallNz, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hnz
  obtain ⟨⟨e1, e2⟩, e3⟩ := hnz
  obtain ⟨hP, hQ⟩ := small_sep_bits hI'.1 hI'.2 hJ'.1 hJ'.2 e1 e2 e3
  exact hne (Prod.ext hP hQ)

/-- The certificate check of a pair of diagrams: block keys increase, and first fit on the
blocks finds `μ` entries that all pass `smallTripleOK`. -/
def smallOutOK (d μ : ℕ) (rl₁ rl₂ : List ℕ) (out : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  decide (μ ≤ out.length) && out.all (smallTripleOK d rl₁ rl₂)

/-- The certificate check of a pair of diagrams. -/
def smallPairOK (d μ : ℕ) (rl₁ rl₂ : List ℕ) (trip : List STrip) : Bool :=
  smallKeysOK trip && smallOutOK d μ rl₁ rl₂ (smallBFF smallNz μ (trip.map smallBlock))

/-- **Soundness of the pair check.** -/
theorem small_le_of_pairOK {K : Type*} [Field K] {d μ w : ℕ} {rl₁ rl₂ : List ℕ}
    {trip : List STrip} (hp : smallPairOK d μ rl₁ rl₂ trip = true)
    (h : Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d)
      (famA (smallDof d rl₁)) (famA (smallDof d rl₂))) w) : μ ≤ w := by
  unfold smallPairOK smallOutOK at hp
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at hp
  obtain ⟨hk, hlen, hall⟩ := hp
  have hsep : (trip.map smallBlock).Pairwise
      fun b b' => ∀ r ∈ b.1, ∀ c ∈ b'.2, smallNz r c = false := by
    rw [List.pairwise_map]
    exact (small_keysOK_pairwise hk).imp fun hne => small_sep_block hne
  exact hlen.trans (small_card_le_of_list _ hall (small_bff_spec _ _ _ hsep).2 h)

/-- **Soundness of the pair check** for `R`. -/
theorem small_le_of_pairOK_cut {K : Type*} [Field K] {d μ w : ℕ} {rl₁ rl₂ : List ℕ}
    {trip : List STrip} (hp : smallPairOK d μ rl₁ rl₂ trip = true)
    (h : CutLE (detPoly K d) (coordSpace (smallDof d rl₁)) (coordSpace (smallDof d rl₂)) w) :
    μ ≤ w :=
  small_le_of_pairOK hp (h _ _ _ _ _ (small_famA_mem _) (small_famA_mem _))


/-! ### The search (not trusted) -/

/-- The number of set bits of `m` below `k`. -/
def smallPop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + smallPop k (m / 2)

/-- The subsets with `k` elements of a list of bits, as masks. -/
def smallComb : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _ + 1 => []
  | _ :: _, 0 => [0]
  | b :: bs, k + 1 => (smallComb bs k).map (· ||| 2 ^ b) ++ smallComb bs (k + 1)

/-- All subsets of a list of bits, by decreasing size. -/
def smallSubsDesc (bs : List ℕ) : List ℕ :=
  (List.range (bs.length + 1)).reverse.flatMap (smallComb bs)

/-- The diagram with row lengths `rl` contains a perfect matching from the rows `R` to the
columns `C` (for a north-west diagram: the lowest row gets the leftmost column, and so on). -/
def smallMatch (d : ℕ) (rl : List ℕ) (R C : ℕ) : Bool :=
  let rs := (smallBits d R).reverse
  let cs := smallBits d C
  rs.length == cs.length && (List.zip rs cs).all fun rc => decide (rc.2 < rl.getD rc.1 0)

/-- The block keys `(P, Q)`: disjoint sets of the same size, increasing. -/
def smallKeys (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ d)).flatMap fun P =>
    ((List.range (2 ^ d)).filter fun Q => P &&& Q == 0 && smallPop d P == smallPop d Q).map
      fun Q => (P, Q)

/-- The sets `I` of the rows of the block `k` for the diagram `rl` (largest first). -/
def smallRowIs (d : ℕ) (rl : List ℕ) (k : ℕ × ℕ) : List ℕ :=
  (smallSubsDesc (smallBits d (2 ^ d - 1 - (k.1 ||| k.2)))).filter
    fun I => smallMatch d rl (k.1 ||| I) (k.2 ||| I)

/-- The sets `J` of the columns of the block `k` for the diagram `rl` (largest first). -/
def smallColJs (d : ℕ) (rl : List ℕ) (k : ℕ × ℕ) : List ℕ :=
  (smallSubsDesc (smallBits d (2 ^ d - 1 - (k.1 ||| k.2)))).filter
    fun J => smallMatch d rl (k.2 ||| J) (k.1 ||| J)

/-- The row table of a diagram. -/
def smallRowTable (d : ℕ) (rl : List ℕ) : List (List ℕ) := (smallKeys d).map (smallRowIs d rl)

/-- The column table of a diagram. -/
def smallColTable (d : ℕ) (rl : List ℕ) : List (List ℕ) := (smallKeys d).map (smallColJs d rl)

/-- The blocks of a pair of diagrams. -/
def smallTrip (d : ℕ) (rl₁ rl₂ : List ℕ) : List STrip :=
  (smallKeys d).zip ((smallRowTable d rl₁).zip (smallColTable d rl₂))

/-! ### North-west diagrams with `h` cells -/

/-- The nonincreasing lists of `r` numbers at most `cap` with sum `a`. -/
def smallGen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, a, _ => if a = 0 then [[]] else []
  | r + 1, a, cap =>
    (List.range (cap + 1)).flatMap fun w => if w ≤ a then (smallGen r (a - w) w).map (w :: ·) else []

lemma small_mem_gen : ∀ (r a cap : ℕ) (l : List ℕ), l.length = r → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, x ≤ cap) → l.sum = a → l ∈ smallGen r a cap
  | 0, a, cap, l, hl, _, _, hs => by
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp only [List.sum_nil] at hs
    subst hs
    simp [smallGen]
  | r + 1, a, cap, l, hl, hp, hc, hs => by
    obtain ⟨w, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.length_cons, add_left_inj] at hl
    rw [List.pairwise_cons] at hp
    simp only [List.sum_cons] at hs
    simp only [smallGen, List.mem_flatMap, List.mem_range]
    refine ⟨w, by have := hc w List.mem_cons_self; omega, ?_⟩
    rw [ite_eq_left (by omega)]
    exact List.mem_map.mpr ⟨l', small_mem_gen r (a - w) w l' hl hp.2 (fun x hx => hp.1 x hx)
      (by omega), rfl⟩

/-- Checks `f a b ∨ f b a` for all pairs. -/
def smallPairs {α : Type*} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => (a :: l).all (f a) && smallPairs f l

lemma small_pairs_spec {α : Type*} {f : α → α → Bool} {l : List α} (h : smallPairs f l = true) :
    ∀ a ∈ l, ∀ b ∈ l, f a b = true ∨ f b a = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    unfold smallPairs at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl (h.1 b hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr (h.1 a (by simp [ha]))
      · exact ih h.2 a ha b hb

/-- The row lengths of a set of cells. -/
def smallRowLen {d : ℕ} (D : Finset (Fin d × Fin d)) (i : Fin d) : ℕ :=
  (univ.filter fun j : Fin d => (i, j) ∈ D).card

lemma small_mem_iff_lt {d : ℕ} {D : Finset (Fin d × Fin d)} (hD : IsNWFin D) (i j : Fin d) :
    (i, j) ∈ D ↔ (j : ℕ) < smallRowLen D i := by
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ univ.filter fun j' : Fin d => (i, j') ∈ D := by
      intro j' hj'
      simp only [Finset.mem_Iic] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hD _ h i j' le_rfl hj'
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold smallRowLen
    omega
  · intro h
    by_contra hn
    have hsub : (univ.filter fun j' : Fin d => (i, j') ∈ D) ⊆ Finset.Iio j := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_Iio]
      by_contra hle
      push Not at hle
      exact hn (hD _ hj' i j le_rfl hle)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    unfold smallRowLen at h
    omega

lemma small_getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

lemma small_eq_dof {d : ℕ} {D : Finset (Fin d × Fin d)} (hD : IsNWFin D) :
    D = smallDof d (List.ofFn (smallRowLen D)) := by
  ext c
  simp only [smallDof, Finset.mem_filter, Finset.mem_univ, true_and, small_getD_ofFn]
  exact small_mem_iff_lt hD c.1 c.2

lemma small_card_eq_sum {d : ℕ} (D : Finset (Fin d × Fin d)) :
    D.card = ∑ i, smallRowLen D i := by
  classical
  unfold smallRowLen
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun i j => if (i, j) ∈ D then 1 else 0)]
  simp

lemma small_rowLen_gen {d : ℕ} {D : Finset (Fin d × Fin d)} (hD : IsNWFin D) :
    List.ofFn (smallRowLen D) ∈ smallGen d D.card d := by
  refine small_mem_gen d D.card d _ (List.length_ofFn) ?_ ?_ ?_
  · rw [List.pairwise_ofFn]
    intro i i' hii'
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hD _ hj i j hii'.le le_rfl
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (Finset.card_le_univ _).trans (by simp)
  · rw [List.sum_ofFn, small_card_eq_sum]

/-! ### The lower bound -/

/-- Candidate subdiagrams. Rows missing from a list have length zero. Neither
coverage nor the ranks of these smaller diagrams are trusted. -/
def smallCrops : ℕ → List (List ℕ)
  | 2 => [[1]]
  | 3 => [[2, 1]]
  | 4 => [[2, 2]]
  | 5 => [[4, 4, 1, 1], [4, 2, 2, 2], [4, 3, 2, 0], [3, 3, 2, 1]]
  | 6 => [[4, 3, 3, 0], [4, 3, 2, 1], [3, 3, 3, 1]]
  | 7 => [[6, 5, 2, 2, 2, 1], [6, 5, 3, 1, 1, 1], [6, 4, 4, 3, 0, 0],
          [6, 3, 3, 2, 2, 1], [4, 4, 4, 3, 1, 1], [5, 5, 3, 2, 1, 0], [5, 4, 3, 2, 2, 0]]
  | 8 => [[5, 4, 4, 4, 0], [4, 4, 4, 4, 1], [5, 4, 3, 2, 1]]
  | d => smallGen d (d * d / 2) d

def smallFits (d : ℕ) (a b : List ℕ) : Bool :=
  smallAll (fun i => decide (a.getD i 0 ≤ b.getD i 0)) d

lemma small_subset_of_fits {a b : List ℕ} (h : smallFits d a b = true) :
    smallDof d a ⊆ smallDof d b := by
  intro c hc
  have hi : a.getD c.1.val 0 ≤ b.getD c.1.val 0 :=
    of_decide_eq_true ((small_all_iff _ _).mp h c.1.val c.1.isLt)
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hc).2 hi⟩

/-- Generate masks on the small board, but validate each diagonal term on the
original `d × d` board, including its unused identity rows. -/
def smallCropOK (d μ : ℕ) (a b : List ℕ) : Bool :=
  smallPairOK d μ a b (smallTrip (max a.length b.length) a b)

def smallAllOK (d μ : ℕ) : Bool :=
  (smallGen d (d * d / 2) d).all (fun b => (smallCrops d).any (fun a => smallFits d a b)) &&
    smallPairs (smallCropOK d μ) (smallCrops d)

/-- **Lower bound of Proposition `pr:small`, from a certificate.**  Over an infinite field, if
the certificate check `smallAllOK d μ` passes, then `R_{Det_d}(U, V) ≥ μ` for all subspaces
`U, V` of dimension `⌊d²/2⌋`. -/
theorem small_lower_of_cert {K : Type*} [Field K] [Infinite K] {d μ w : ℕ}
    (hcert : smallAllOK d μ = true) {U V : Submodule K (Fin d × Fin d → K)}
    (hU : finrank K U = d * d / 2) (hV : finrank K V = d * d / 2)
    (h : CutLE (detPoly K d) U V w) : μ ≤ w := by
  obtain ⟨D₁, D₂, h1, h2, c1, c2, hc⟩ := exists_nw h
  have g1 := small_rowLen_gen h1
  have g2 := small_rowLen_gen h2
  rw [c1, hU] at g1
  rw [c2, hV] at g2
  rw [small_eq_dof h1, small_eq_dof h2] at hc
  rw [smallAllOK, Bool.and_eq_true] at hcert
  obtain ⟨covers, pairs⟩ := hcert
  obtain ⟨a, ha, h₁⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers _ g1)
  obtain ⟨b, hb, h₂⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers _ g2)
  have sub := hc.mono (coordSpace_mono (small_subset_of_fits h₁))
    (coordSpace_mono (small_subset_of_fits h₂)) le_rfl
  rcases small_pairs_spec pairs a ha b hb with hp | hp
  · exact small_le_of_pairOK_cut hp sub
  · exact small_le_of_pairOK_cut hp sub.symm

end Compute

/-! ### Lemma `le:identity` -/

section Identity

open scoped Matrix

variable {K : Type*} [Field K] {d : ℕ}

/-- The cells of a `d × d` matrix. -/
def smallCells (M : Matrix (Fin d) (Fin d) K) : Fin d × Fin d → K := fun x => M x.1 x.2

/-- The `d × d` matrix of a function on the cells. -/
def smallMat (v : Fin d × Fin d → K) : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => v (i, j)

/-- `X ↦ P X Q` as a matrix on the cells. -/
def smallLR (P Q : Matrix (Fin d) (Fin d) K) : Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  Matrix.of fun x y => P x.1 y.1 * Q y.2 x.2

lemma small_LR_mulVec (P Q : Matrix (Fin d) (Fin d) K) (v : Fin d × Fin d → K) :
    smallLR P Q *ᵥ v = smallCells (P * smallMat v * Q) := by
  funext x
  simp only [smallLR, smallCells, smallMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- `Det_d(P X Q) = det P det Q Det_d(X)`. -/
lemma small_LR_det (P Q : Matrix (Fin d) (Fin d) K) :
    aeval (fun x => ∑ y, C (smallLR P Q x y) * X y) (detPoly K d) =
      C (P.det * Q.det) * detPoly K d := by
  rw [detPoly, AlgHom.map_det]
  have : (aeval fun x => ∑ y, C (smallLR P Q x y) * X y).mapMatrix
      (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin d × Fin d) K)) =
      (C : K →+* MvPolynomial (Fin d × Fin d) K).mapMatrix P *
        Matrix.of (fun i j => (X (i, j) : MvPolynomial (Fin d × Fin d) K)) *
        (C : K →+* MvPolynomial (Fin d × Fin d) K).mapMatrix Q := by
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, aeval_X, smallLR, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [this, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det, map_mul]
  ring

/-- Testing on spanning families at a fixed translation (Lemma `le:R`(a)). -/
lemma small_sep_span {ι : Type*} [Fintype ι] {f : MvPolynomial ι K} {Z : ι → K} {w k l m m' : ℕ}
    (bU : Fin k → ι → K) (bV : Fin l → ι → K) (A : Fin m → ι → K) (B : Fin m' → ι → K)
    (hA : ∀ i, A i ∈ Submodule.span K (Set.range bU))
    (hB : ∀ j, B j ∈ Submodule.span K (Set.range bV))
    (h : Sep (Set.range Sum.inl) (restr f Z bU bV) w) :
    Sep (Set.range Sum.inl) (restr f Z A B) w := by
  have hA' : ∀ i, ∃ α : Fin k → K, ∑ a, α a • bU a = A i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hA i)
  have hB' : ∀ j, ∃ β : Fin l → K, ∑ b, β b • bV b = B j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hB j)
  choose α hα using hA'
  choose β hβ using hB'
  have hAx : ∀ i x, A i x = ∑ a, α i a * bU a x := by
    intro i x; rw [← hα i]; simp [Finset.sum_apply]
  have hBx : ∀ j x, B j x = ∑ b, β j b * bV b x := by
    intro j x; rw [← hβ j]; simp [Finset.sum_apply]
  let φ : Fin k ⊕ Fin l → MvPolynomial (Fin m ⊕ Fin m') K :=
    Sum.elim (fun a => ∑ i, C (α i a) * X (Sum.inl i)) (fun b => ∑ j, C (β j b) * X (Sum.inr j))
  have key : restr f Z A B = aeval φ (restr f Z bU bV) := by
    rw [restr, restr, aeval_aeval']
    refine congrArg (fun g => aeval g f) (funext fun x => ?_)
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, φ, Sum.elim_inl,
      Sum.elim_inr, hAx, hBx, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      ring
  rw [key]
  refine h.aeval φ ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact sum_mem fun i _ => mul_mem (C_mem_supported _) (X_inl_mem i)
  · rintro s hs
    rcases s with a | b
    · exact absurd ⟨a, rfl⟩ hs
    · exact sum_mem fun j _ => mul_mem (C_mem_supported _) (X_inr_mem j)

/-- Linear invariance at a fixed translation (Lemma `le:R`(c)). -/
lemma small_restr_map {ι : Type*} [Fintype ι] [DecidableEq ι] {f : MvPolynomial ι K}
    (T : Matrix ι ι K) (c : K) (hf : aeval (fun x => ∑ y, C (T x y) * X y) f = C c * f)
    (Z : ι → K) {m m' : ℕ} (A : Fin m → ι → K) (B : Fin m' → ι → K) :
    restr f (T *ᵥ Z) (fun i => T *ᵥ A i) (fun j => T *ᵥ B j) = C c * restr f Z A B := by
  set ψ : ι → MvPolynomial (Fin m ⊕ Fin m') K :=
    fun x => C (Z x) + ∑ i, C (A i x) * X (Sum.inl i) + ∑ j, C (B j x) * X (Sum.inr j)
  calc _ = aeval ψ (aeval (fun x => ∑ y, C (T x y) * X y) f) := by
        rw [restr, aeval_aeval']
        refine congrArg (fun g => aeval g f) (funext fun x => ?_)
        rw [subst_mulVec]
        simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, ψ]
    _ = _ := by rw [hf, map_mul, aeval_C, algebraMap_eq, restr]

/-- The unit families of `D` span the coordinate space of `D`. -/
lemma small_span_famA (D : Finset (Fin d × Fin d)) :
    Submodule.span K (Set.range (famA (K := K) D)) = coordSpace D := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    exact small_famA_mem D k
  · rintro _ ⟨c, hc, rfl⟩
    refine Submodule.subset_span ⟨cellE d c, ?_⟩
    simp [famA, Finset.mem_coe.mp hc]

/-- Upper triangular `P` and lower triangular `Q` map a north-west coordinate space into
itself. -/
lemma small_mem_conj {D : Finset (Fin d × Fin d)} (hD : IsNWFin D)
    {P Q : Matrix (Fin d) (Fin d) K} (hP : P.IsUpperTriangular) (hQ : Q.IsLowerTriangular)
    {v : Fin d × Fin d → K} (hv : v ∈ coordSpace D) : smallCells (P * smallMat v * Q) ∈ coordSpace D := by
  rw [mem_coordSpace] at hv ⊢
  intro y hy
  simp only [smallCells, smallMat, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : k < y.1
  · rw [hP hik]; ring
  by_cases hlj : l < y.2
  · rw [hQ (show OrderDual.toDual y.2 < OrderDual.toDual l from hlj)]; ring
  rw [hv (k, l) fun hkl => hy (hD _ hkl y.1 y.2 (not_lt.mp hik) (not_lt.mp hlj))]
  ring

/-- **Invariance (proof of Lemma `le:identity`).**  For north-west diagrams, the rank at
`Z = P Q` (`P` upper unitriangular, `Q` lower triangular and invertible) is at most the rank at
`Z = I`. -/
lemma small_sep_PQ {D₁ D₂ : Finset (Fin d × Fin d)} (h₁ : IsNWFin D₁) (h₂ : IsNWFin D₂) {w : ℕ}
    {P Q : Matrix (Fin d) (Fin d) K} (hPu : P.IsUpperTriangular) (hP1 : ∀ i, P i i = 1)
    (hQl : Q.IsLowerTriangular) (hQ : Q.det ≠ 0)
    (h : Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)) w) :
    Sep (Set.range Sum.inl) (restr (detPoly K d) (smallCells (P * Q)) (famA D₁) (famA D₂)) w := by
  have hPdet : P.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hPu]
    simp [hP1]
  let _ := P.invertibleOfIsUnitDet (by rw [hPdet]; exact isUnit_one)
  let _ := Q.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hQ)
  have hPi : (P⁻¹).IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hPu
  have hQi : (Q⁻¹).IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hQl
  have hPP : P * P⁻¹ = 1 := Matrix.mul_inv_of_invertible P
  have hQQ : Q⁻¹ * Q = 1 := Matrix.inv_mul_of_invertible Q
  let A' : Fin (d * d) → Fin d × Fin d → K := fun k => smallCells (P⁻¹ * smallMat (famA D₁ k) * Q⁻¹)
  let B' : Fin (d * d) → Fin d × Fin d → K := fun k => smallCells (P⁻¹ * smallMat (famA D₂ k) * Q⁻¹)
  have hback : ∀ v : Fin d × Fin d → K,
      smallLR P Q *ᵥ smallCells (P⁻¹ * smallMat v * Q⁻¹) = v := by
    intro v
    rw [small_LR_mulVec]
    have : smallMat (smallCells (P⁻¹ * smallMat v * Q⁻¹)) = P⁻¹ * smallMat v * Q⁻¹ := by
      ext i j; rfl
    rw [this]
    have : P * (P⁻¹ * smallMat v * Q⁻¹) * Q = smallMat v := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.one_mul, Matrix.mul_assoc, hQQ,
        Matrix.mul_one]
    rw [this]
    rfl
  have hone : smallLR P Q *ᵥ smallOne K d = smallCells (P * Q) := by
    rw [small_LR_mulVec]
    have : smallMat (smallOne K d) = 1 := by
      ext i j
      simp [smallMat, smallOne, Matrix.one_apply]
    rw [this, Matrix.mul_one]
  have key : restr (detPoly K d) (smallCells (P * Q)) (famA D₁) (famA D₂) =
      C (P.det * Q.det) * restr (detPoly K d) (smallOne K d) A' B' := by
    rw [← small_restr_map (smallLR P Q) _ (small_LR_det P Q), hone]
    congr 1
    · funext k; exact (hback _).symm
    · funext k; exact (hback _).symm
  rw [key]
  refine Sep.C_mul ?_ _
  refine small_sep_span (famA D₁) (famA D₂) A' B' (fun k => ?_) (fun k => ?_) h
  · rw [small_span_famA]
    exact small_mem_conj h₁ hPi hQi (small_famA_mem D₁ k)
  · rw [small_span_famA]
    exact small_mem_conj h₂ hPi hQi (small_famA_mem D₂ k)

/-- All trailing principal minors are nonzero (recursively: the determinant and the trailing
minors of the matrix without its first row and column). -/
def SmallGood : (n : ℕ) → Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | n + 1, M => M.det ≠ 0 ∧ SmallGood n (M.submatrix Fin.succ Fin.succ)

lemma small_good_det : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) K}, SmallGood n M → M.det ≠ 0
  | 0, _, _ => by simp
  | _ + 1, _, h => h.1

/-- **UL decomposition.**  A matrix with nonzero trailing principal minors is `P Q` with `P`
upper unitriangular and `Q` lower triangular. -/
theorem small_UL : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K), SmallGood n M →
    ∃ P Q : Matrix (Fin n) (Fin n) K, P.IsUpperTriangular ∧ (∀ i, P i i = 1) ∧
      Q.IsLowerTriangular ∧ M = P * Q
  | 0, _, _ => ⟨1, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      Matrix.ext fun i => i.elim0⟩
  | n + 1, M, h => by
    obtain ⟨P', Q', hP', hP1', hQ', hM'⟩ := small_UL n _ h.2
    have hdet : (M.submatrix Fin.succ Fin.succ).det ≠ 0 := small_good_det h.2
    have hP'det : P'.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hP']
      simp [hP1']
    have hQ'det : Q'.det ≠ 0 := by
      rw [hM', Matrix.det_mul, hP'det, one_mul] at hdet
      exact hdet
    let _ := P'.invertibleOfIsUnitDet (by rw [hP'det]; exact isUnit_one)
    let _ := Q'.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hQ'det)
    set b : Fin n → K := fun j => M 0 j.succ
    set c : Fin n → K := fun i => M i.succ 0
    set u : Fin n → K := b ᵥ* Q'⁻¹
    set v : Fin n → K := P'⁻¹ *ᵥ c
    set s : K := M 0 0 - u ⬝ᵥ v
    have hu : u ᵥ* Q' = b := by
      rw [Matrix.vecMul_vecMul, Matrix.inv_mul_of_invertible, Matrix.vecMul_one]
    have hv : P' *ᵥ v = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    refine ⟨Matrix.of fun i j => Fin.cases (Fin.cases 1 u j) (fun i' => Fin.cases 0 (P' i') j) i,
      Matrix.of fun i j => Fin.cases (Fin.cases s (fun _ => 0) j) (fun i' => Fin.cases (v i') (Q' i') j) i,
      ?_, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ i =>
        induction j using Fin.cases with
        | zero => simp
        | succ j => simpa using hP' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simpa using hP1' i
    · intro i j hij
      change i < j at hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simp
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simpa using hQ' (show OrderDual.toDual j < OrderDual.toDual i from
            Fin.succ_lt_succ_iff.mp hij)
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, one_mul]
          simp only [s, dotProduct]
          ring
        | succ j =>
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          have := congrFun hu j
          simp only [Matrix.vecMul, dotProduct] at this
          rw [this]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun hv i
          simp only [Matrix.mulVec, dotProduct] at this
          rw [this]
        | succ j =>
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun (congrFun hM' i) j
          simp only [Matrix.submatrix_apply, Matrix.mul_apply] at this
          exact this

/-- The product of the characteristic polynomials of the trailing blocks of `-M`: away from its
roots `s`, `M + s I` has nonzero trailing principal minors. -/
noncomputable def smallGoodPoly : (n : ℕ) → Matrix (Fin n) (Fin n) K → Polynomial K
  | 0, _ => 1
  | n + 1, M => (-M).charpoly * smallGoodPoly n (M.submatrix Fin.succ Fin.succ)

lemma small_goodPoly_monic : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K), (smallGoodPoly n M).Monic
  | 0, _ => Polynomial.monic_one
  | n + 1, _ => (Matrix.charpoly_monic _).mul (small_goodPoly_monic n _)

lemma small_good_of_eval : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K) (s : K),
    (smallGoodPoly n M).eval s ≠ 0 → SmallGood n (M + s • 1)
  | 0, _, _, _ => trivial
  | n + 1, M, s, h => by
    rw [smallGoodPoly, Polynomial.eval_mul] at h
    refine ⟨?_, ?_⟩
    · have h1 := left_ne_zero_of_mul h
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        sub_neg_eq_add] at h1
      have he : M + s • 1 = s • 1 + M := add_comm _ _
      rw [he]
      exact h1
    · have he : (M + s • 1).submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ + s • 1 := by
        ext i j
        simp [Matrix.one_apply, Fin.succ_inj]
      show SmallGood n ((M + s • 1).submatrix Fin.succ Fin.succ)
      rw [he]
      exact small_good_of_eval n _ s (right_ne_zero_of_mul h)

/-- Degeneration with finitely many exceptions (core of Lemma `le:R`(d)): if the specialization
at every `s` outside a finite set is a sum of at most `w` separated products, so is the
specialization at `s = 0`. -/
lemma small_sep_eval_zero [Infinite K] {σ : Type*} {S : Set σ}
    {g : MvPolynomial σ (Polynomial K)} {w : ℕ} (E : Finset K)
    (h : ∀ s : K, s ∉ E → Sep S (MvPolynomial.map (Polynomial.evalRingHom s) g) w) :
    Sep S (MvPolynomial.map (Polynomial.evalRingHom 0) g) w := by
  classical
  by_contra hne
  obtain ⟨μ, ν, hμ, hν, hdet⟩ := exists_testMinor_of_not_sep hne
  set D : Polynomial K := (Matrix.of fun i j => g.coeff (μ i + ν j)).det with hDdef
  have hev : ∀ s, D.eval s = (Matrix.of fun i j =>
      (MvPolynomial.map (Polynomial.evalRingHom s) g).coeff (μ i + ν j)).det := by
    intro s
    rw [← Polynomial.coe_evalRingHom, hDdef, RingHom.map_det]
    congr 1
  have hD : D ≠ 0 := by
    intro h0
    apply hdet
    rw [← hev, h0, Polynomial.eval_zero]
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (E ∪ D.roots.toFinset)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hD,
    Polynomial.IsRoot.def] at hs
  have := (h s hs.1).card_le_of_testMinor μ ν hμ hν (by rw [← hev]; exact hs.2)
  simp at this

/-- `Det_d(Z + s I + A + B)` with `s` as a polynomial variable. -/
noncomputable def smallShift (Z : Fin d × Fin d → K) {m m' : ℕ} (A : Fin m → Fin d × Fin d → K)
    (B : Fin m' → Fin d × Fin d → K) : MvPolynomial (Fin m ⊕ Fin m') (Polynomial K) :=
  aeval (fun x => C (Polynomial.C (Z x) + Polynomial.C (smallOne K d x) * Polynomial.X) +
    ∑ i, C (Polynomial.C (A i x)) * X (Sum.inl i) +
      ∑ j, C (Polynomial.C (B j x)) * X (Sum.inr j)) (detPoly K d)

lemma small_shift_eval (Z : Fin d × Fin d → K) {m m' : ℕ} (A : Fin m → Fin d × Fin d → K)
    (B : Fin m' → Fin d × Fin d → K) (s : K) :
    MvPolynomial.map (Polynomial.evalRingHom s) (smallShift Z A B) =
      restr (detPoly K d) (Z + s • smallOne K d) A B := by
  rw [smallShift, MvPolynomial.map_aeval, restr, aeval_eq_eval₂Hom]
  have h1 : (MvPolynomial.map (Polynomial.evalRingHom s)).comp
      (algebraMap K (MvPolynomial (Fin m ⊕ Fin m') (Polynomial K))) =
      algebraMap K (MvPolynomial (Fin m ⊕ Fin m') K) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_C]
      simp
  rw [h1]
  congr 2
  funext x
  simp only [map_add, map_sum, map_mul, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Lemma `le:identity`.**  Over an infinite field, for north-west diagrams `D₁`, `D₂`,
`R_{Det_d}(D₁, D₂) ≤ w` if and only if the coefficient rank of `Det_d(I + A + B)` (unit
families of `D₁` and `D₂`) is at most `w`: the cut rank is attained at `Z = I`. -/
theorem small_identity [Infinite K] {D₁ D₂ : Finset (Fin d × Fin d)} (h₁ : IsNWFin D₁)
    (h₂ : IsNWFin D₂) (w : ℕ) :
    CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w ↔
      Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d) (famA D₁) (famA D₂)) w := by
  constructor
  · intro h
    exact h _ _ _ _ _ (small_famA_mem _) (small_famA_mem _)
  · intro h
    classical
    refine cutLE_of_spanning (famA D₁) (famA D₂) (small_span_famA D₁) (small_span_famA D₂)
      fun Z => ?_
    set Zm : Matrix (Fin d) (Fin d) K := smallMat Z
    have hp : smallGoodPoly d Zm ≠ 0 := (small_goodPoly_monic d Zm).ne_zero
    have h0 := small_sep_eval_zero (S := Set.range Sum.inl) (g := smallShift Z (famA D₁) (famA D₂))
      (w := w) (smallGoodPoly d Zm).roots.toFinset fun s hs => ?_
    · rwa [small_shift_eval, zero_smul, add_zero] at h0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def] at hs
    have hg := small_good_of_eval d Zm s hs
    obtain ⟨P, Q, hPu, hP1, hQl, hPQ⟩ := small_UL d _ hg
    have hPdet : P.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hPu]
      simp [hP1]
    have hQdet : Q.det ≠ 0 := by
      have := small_good_det hg
      rwa [hPQ, Matrix.det_mul, hPdet, one_mul] at this
    have hZ : Z + s • smallOne K d = smallCells (P * Q) := by
      rw [← hPQ]
      funext x
      simp [smallCells, Zm, smallMat, smallOne, Matrix.one_apply]
    rw [small_shift_eval, hZ]
    exact small_sep_PQ h₁ h₂ hPu hP1 hQl hQdet h

end Identity

/-! ### Upper bounds: explicit equal pairs (via Lemma `le:identity`) -/

section Upper

/-- Membership of explicit polynomials in `supported` (for the explicit decompositions). -/
macro "small_supp" : tactic =>
  `(tactic| repeat' first
    | with_reducible exact X_inl_mem _ | with_reducible exact X_inr_mem _
    | with_reducible exact one_mem _
    | with_reducible apply add_mem | with_reducible apply sub_mem
    | with_reducible apply mul_mem | with_reducible apply neg_mem)

/-- `Sep` from an explicit decomposition. -/
lemma small_sep_explicit {K σ : Type*} [Field K] {S : Set σ} {w : ℕ} {g : MvPolynomial σ K}
    (l m : Fin w → MvPolynomial σ K) (hl : ∀ i, l i ∈ supported K S)
    (hm : ∀ i, m i ∈ supported K Sᶜ) (h : ∑ i, l i * m i = g) : Sep S g w :=
  ⟨l, m, hl, hm, h.symm⟩

/-- The Leibniz expansion of a `4 × 4` determinant. -/
lemma small_det_fin_4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * A 1 1 * A 2 2 * A 3 3
      - A 0 0 * A 1 1 * A 3 2 * A 2 3
      - A 0 0 * A 2 1 * A 1 2 * A 3 3
      + A 0 0 * A 2 1 * A 3 2 * A 1 3
      + A 0 0 * A 3 1 * A 1 2 * A 2 3
      - A 0 0 * A 3 1 * A 2 2 * A 1 3
      - A 1 0 * A 0 1 * A 2 2 * A 3 3
      + A 1 0 * A 0 1 * A 3 2 * A 2 3
      + A 1 0 * A 2 1 * A 0 2 * A 3 3
      - A 1 0 * A 2 1 * A 3 2 * A 0 3
      - A 1 0 * A 3 1 * A 0 2 * A 2 3
      + A 1 0 * A 3 1 * A 2 2 * A 0 3
      + A 2 0 * A 0 1 * A 1 2 * A 3 3
      - A 2 0 * A 0 1 * A 3 2 * A 1 3
      - A 2 0 * A 1 1 * A 0 2 * A 3 3
      + A 2 0 * A 1 1 * A 3 2 * A 0 3
      + A 2 0 * A 3 1 * A 0 2 * A 1 3
      - A 2 0 * A 3 1 * A 1 2 * A 0 3
      - A 3 0 * A 0 1 * A 1 2 * A 2 3
      + A 3 0 * A 0 1 * A 2 2 * A 1 3
      + A 3 0 * A 1 1 * A 0 2 * A 2 3
      - A 3 0 * A 1 1 * A 2 2 * A 0 3
      - A 3 0 * A 2 1 * A 0 2 * A 1 3
      + A 3 0 * A 2 1 * A 1 2 * A 0 3 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.det_unique, Fin.default_eq_zero, Finset.univ_unique, Finset.sum_singleton, Fin.val_zero,
    Fin.val_succ, Matrix.submatrix_submatrix, Function.comp_apply]
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3]
  ring

/-- The Leibniz expansion of a `5 × 5` determinant. -/
lemma small_det_fin_5 {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = A 0 0 * A 1 1 * A 2 2 * A 3 3 * A 4 4
      - A 0 0 * A 1 1 * A 2 2 * A 4 3 * A 3 4
      - A 0 0 * A 1 1 * A 3 2 * A 2 3 * A 4 4
      + A 0 0 * A 1 1 * A 3 2 * A 4 3 * A 2 4
      + A 0 0 * A 1 1 * A 4 2 * A 2 3 * A 3 4
      - A 0 0 * A 1 1 * A 4 2 * A 3 3 * A 2 4
      - A 0 0 * A 2 1 * A 1 2 * A 3 3 * A 4 4
      + A 0 0 * A 2 1 * A 1 2 * A 4 3 * A 3 4
      + A 0 0 * A 2 1 * A 3 2 * A 1 3 * A 4 4
      - A 0 0 * A 2 1 * A 3 2 * A 4 3 * A 1 4
      - A 0 0 * A 2 1 * A 4 2 * A 1 3 * A 3 4
      + A 0 0 * A 2 1 * A 4 2 * A 3 3 * A 1 4
      + A 0 0 * A 3 1 * A 1 2 * A 2 3 * A 4 4
      - A 0 0 * A 3 1 * A 1 2 * A 4 3 * A 2 4
      - A 0 0 * A 3 1 * A 2 2 * A 1 3 * A 4 4
      + A 0 0 * A 3 1 * A 2 2 * A 4 3 * A 1 4
      + A 0 0 * A 3 1 * A 4 2 * A 1 3 * A 2 4
      - A 0 0 * A 3 1 * A 4 2 * A 2 3 * A 1 4
      - A 0 0 * A 4 1 * A 1 2 * A 2 3 * A 3 4
      + A 0 0 * A 4 1 * A 1 2 * A 3 3 * A 2 4
      + A 0 0 * A 4 1 * A 2 2 * A 1 3 * A 3 4
      - A 0 0 * A 4 1 * A 2 2 * A 3 3 * A 1 4
      - A 0 0 * A 4 1 * A 3 2 * A 1 3 * A 2 4
      + A 0 0 * A 4 1 * A 3 2 * A 2 3 * A 1 4
      - A 1 0 * A 0 1 * A 2 2 * A 3 3 * A 4 4
      + A 1 0 * A 0 1 * A 2 2 * A 4 3 * A 3 4
      + A 1 0 * A 0 1 * A 3 2 * A 2 3 * A 4 4
      - A 1 0 * A 0 1 * A 3 2 * A 4 3 * A 2 4
      - A 1 0 * A 0 1 * A 4 2 * A 2 3 * A 3 4
      + A 1 0 * A 0 1 * A 4 2 * A 3 3 * A 2 4
      + A 1 0 * A 2 1 * A 0 2 * A 3 3 * A 4 4
      - A 1 0 * A 2 1 * A 0 2 * A 4 3 * A 3 4
      - A 1 0 * A 2 1 * A 3 2 * A 0 3 * A 4 4
      + A 1 0 * A 2 1 * A 3 2 * A 4 3 * A 0 4
      + A 1 0 * A 2 1 * A 4 2 * A 0 3 * A 3 4
      - A 1 0 * A 2 1 * A 4 2 * A 3 3 * A 0 4
      - A 1 0 * A 3 1 * A 0 2 * A 2 3 * A 4 4
      + A 1 0 * A 3 1 * A 0 2 * A 4 3 * A 2 4
      + A 1 0 * A 3 1 * A 2 2 * A 0 3 * A 4 4
      - A 1 0 * A 3 1 * A 2 2 * A 4 3 * A 0 4
      - A 1 0 * A 3 1 * A 4 2 * A 0 3 * A 2 4
      + A 1 0 * A 3 1 * A 4 2 * A 2 3 * A 0 4
      + A 1 0 * A 4 1 * A 0 2 * A 2 3 * A 3 4
      - A 1 0 * A 4 1 * A 0 2 * A 3 3 * A 2 4
      - A 1 0 * A 4 1 * A 2 2 * A 0 3 * A 3 4
      + A 1 0 * A 4 1 * A 2 2 * A 3 3 * A 0 4
      + A 1 0 * A 4 1 * A 3 2 * A 0 3 * A 2 4
      - A 1 0 * A 4 1 * A 3 2 * A 2 3 * A 0 4
      + A 2 0 * A 0 1 * A 1 2 * A 3 3 * A 4 4
      - A 2 0 * A 0 1 * A 1 2 * A 4 3 * A 3 4
      - A 2 0 * A 0 1 * A 3 2 * A 1 3 * A 4 4
      + A 2 0 * A 0 1 * A 3 2 * A 4 3 * A 1 4
      + A 2 0 * A 0 1 * A 4 2 * A 1 3 * A 3 4
      - A 2 0 * A 0 1 * A 4 2 * A 3 3 * A 1 4
      - A 2 0 * A 1 1 * A 0 2 * A 3 3 * A 4 4
      + A 2 0 * A 1 1 * A 0 2 * A 4 3 * A 3 4
      + A 2 0 * A 1 1 * A 3 2 * A 0 3 * A 4 4
      - A 2 0 * A 1 1 * A 3 2 * A 4 3 * A 0 4
      - A 2 0 * A 1 1 * A 4 2 * A 0 3 * A 3 4
      + A 2 0 * A 1 1 * A 4 2 * A 3 3 * A 0 4
      + A 2 0 * A 3 1 * A 0 2 * A 1 3 * A 4 4
      - A 2 0 * A 3 1 * A 0 2 * A 4 3 * A 1 4
      - A 2 0 * A 3 1 * A 1 2 * A 0 3 * A 4 4
      + A 2 0 * A 3 1 * A 1 2 * A 4 3 * A 0 4
      + A 2 0 * A 3 1 * A 4 2 * A 0 3 * A 1 4
      - A 2 0 * A 3 1 * A 4 2 * A 1 3 * A 0 4
      - A 2 0 * A 4 1 * A 0 2 * A 1 3 * A 3 4
      + A 2 0 * A 4 1 * A 0 2 * A 3 3 * A 1 4
      + A 2 0 * A 4 1 * A 1 2 * A 0 3 * A 3 4
      - A 2 0 * A 4 1 * A 1 2 * A 3 3 * A 0 4
      - A 2 0 * A 4 1 * A 3 2 * A 0 3 * A 1 4
      + A 2 0 * A 4 1 * A 3 2 * A 1 3 * A 0 4
      - A 3 0 * A 0 1 * A 1 2 * A 2 3 * A 4 4
      + A 3 0 * A 0 1 * A 1 2 * A 4 3 * A 2 4
      + A 3 0 * A 0 1 * A 2 2 * A 1 3 * A 4 4
      - A 3 0 * A 0 1 * A 2 2 * A 4 3 * A 1 4
      - A 3 0 * A 0 1 * A 4 2 * A 1 3 * A 2 4
      + A 3 0 * A 0 1 * A 4 2 * A 2 3 * A 1 4
      + A 3 0 * A 1 1 * A 0 2 * A 2 3 * A 4 4
      - A 3 0 * A 1 1 * A 0 2 * A 4 3 * A 2 4
      - A 3 0 * A 1 1 * A 2 2 * A 0 3 * A 4 4
      + A 3 0 * A 1 1 * A 2 2 * A 4 3 * A 0 4
      + A 3 0 * A 1 1 * A 4 2 * A 0 3 * A 2 4
      - A 3 0 * A 1 1 * A 4 2 * A 2 3 * A 0 4
      - A 3 0 * A 2 1 * A 0 2 * A 1 3 * A 4 4
      + A 3 0 * A 2 1 * A 0 2 * A 4 3 * A 1 4
      + A 3 0 * A 2 1 * A 1 2 * A 0 3 * A 4 4
      - A 3 0 * A 2 1 * A 1 2 * A 4 3 * A 0 4
      - A 3 0 * A 2 1 * A 4 2 * A 0 3 * A 1 4
      + A 3 0 * A 2 1 * A 4 2 * A 1 3 * A 0 4
      + A 3 0 * A 4 1 * A 0 2 * A 1 3 * A 2 4
      - A 3 0 * A 4 1 * A 0 2 * A 2 3 * A 1 4
      - A 3 0 * A 4 1 * A 1 2 * A 0 3 * A 2 4
      + A 3 0 * A 4 1 * A 1 2 * A 2 3 * A 0 4
      + A 3 0 * A 4 1 * A 2 2 * A 0 3 * A 1 4
      - A 3 0 * A 4 1 * A 2 2 * A 1 3 * A 0 4
      + A 4 0 * A 0 1 * A 1 2 * A 2 3 * A 3 4
      - A 4 0 * A 0 1 * A 1 2 * A 3 3 * A 2 4
      - A 4 0 * A 0 1 * A 2 2 * A 1 3 * A 3 4
      + A 4 0 * A 0 1 * A 2 2 * A 3 3 * A 1 4
      + A 4 0 * A 0 1 * A 3 2 * A 1 3 * A 2 4
      - A 4 0 * A 0 1 * A 3 2 * A 2 3 * A 1 4
      - A 4 0 * A 1 1 * A 0 2 * A 2 3 * A 3 4
      + A 4 0 * A 1 1 * A 0 2 * A 3 3 * A 2 4
      + A 4 0 * A 1 1 * A 2 2 * A 0 3 * A 3 4
      - A 4 0 * A 1 1 * A 2 2 * A 3 3 * A 0 4
      - A 4 0 * A 1 1 * A 3 2 * A 0 3 * A 2 4
      + A 4 0 * A 1 1 * A 3 2 * A 2 3 * A 0 4
      + A 4 0 * A 2 1 * A 0 2 * A 1 3 * A 3 4
      - A 4 0 * A 2 1 * A 0 2 * A 3 3 * A 1 4
      - A 4 0 * A 2 1 * A 1 2 * A 0 3 * A 3 4
      + A 4 0 * A 2 1 * A 1 2 * A 3 3 * A 0 4
      + A 4 0 * A 2 1 * A 3 2 * A 0 3 * A 1 4
      - A 4 0 * A 2 1 * A 3 2 * A 1 3 * A 0 4
      - A 4 0 * A 3 1 * A 0 2 * A 1 3 * A 2 4
      + A 4 0 * A 3 1 * A 0 2 * A 2 3 * A 1 4
      + A 4 0 * A 3 1 * A 1 2 * A 0 3 * A 2 4
      - A 4 0 * A 3 1 * A 1 2 * A 2 3 * A 0 4
      - A 4 0 * A 3 1 * A 2 2 * A 0 3 * A 1 4
      + A 4 0 * A 3 1 * A 2 2 * A 1 3 * A 0 4 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.det_unique, Fin.default_eq_zero, Finset.univ_unique, Finset.sum_singleton, Fin.val_zero,
    Fin.val_succ, Matrix.submatrix_submatrix, Function.comp_apply]
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have e3' : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
  have e4 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3, e3', e4]
  ring

/-- The north-west diagram with rows `(2, 0)` (`2×2`, `2` cells). -/
def smallUD2 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}

/-- `Det_2(I + A + B)` on the diagram with rows `(2, 0)`, written as a sum of `2`
separated products (found by unit-pivot elimination). -/
lemma small_restr_UD2 {K : Type*} [Field K] :
    restr (detPoly K 2) (smallOne K 2) (famA smallUD2) (famA smallUD2) =
      (1 + X (Sum.inl 0)) * (1 + X (Sum.inr 0)) +
      (X (Sum.inl 0)) * (-(X (Sum.inr 0))) := by
  classical
  rw [restr, detPoly, AlgHom.map_det, Matrix.det_fin_two]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA]
  simp [smallUD2, smallOne, cellE, finProdFinEquiv]
  ring

/-- The rank of `Det_2(I + A + B)` on the diagram with rows `(2, 0)` is at most `2`. -/
lemma small_sep_UD2 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 2) (smallOne K 2) (famA smallUD2) (famA smallUD2)) 2 := by
  rw [small_restr_UD2]
  refine small_sep_explicit ![(1 + X (Sum.inl 0)), (X (Sum.inl 0))]
    ![(1 + X (Sum.inr 0)), (-(X (Sum.inr 0)))] ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]


/-- The north-west diagram with rows `(3, 1, 0)` (`3×3`, `4` cells). -/
def smallUD3 : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0)}

/-- `Det_3(I + A + B)` on the diagram with rows `(3, 1, 0)`, written as a sum of `4`
separated products (found by unit-pivot elimination). -/
lemma small_restr_UD3 {K : Type*} [Field K] :
    restr (detPoly K 3) (smallOne K 3) (famA smallUD3) (famA smallUD3) =
      (1 + X (Sum.inl 0) - X (Sum.inl 1) * X (Sum.inl 3)) * (1 + X (Sum.inr 0) - X (Sum.inr 1) * X (Sum.inr 3)) +
      (X (Sum.inl 0) - X (Sum.inl 1) * X (Sum.inl 3)) * (-(X (Sum.inr 0)) + X (Sum.inr 1) * X (Sum.inr 3)) +
      (X (Sum.inl 3)) * (-(X (Sum.inr 1))) +
      (X (Sum.inl 1)) * (-(X (Sum.inr 3))) := by
  classical
  rw [restr, detPoly, AlgHom.map_det, Matrix.det_fin_three]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA]
  simp [smallUD3, smallOne, cellE, finProdFinEquiv]
  ring

/-- The rank of `Det_3(I + A + B)` on the diagram with rows `(3, 1, 0)` is at most `4`. -/
lemma small_sep_UD3 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 3) (smallOne K 3) (famA smallUD3) (famA smallUD3)) 4 := by
  rw [small_restr_UD3]
  refine small_sep_explicit ![(1 + X (Sum.inl 0) - X (Sum.inl 1) * X (Sum.inl 3)), (X (Sum.inl 0) - X (Sum.inl 1) * X (Sum.inl 3)), (X (Sum.inl 3)), (X (Sum.inl 1))]
    ![(1 + X (Sum.inr 0) - X (Sum.inr 1) * X (Sum.inr 3)), (-(X (Sum.inr 0)) + X (Sum.inr 1) * X (Sum.inr 3)), (-(X (Sum.inr 1))), (-(X (Sum.inr 3)))] ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    simp only [add_assoc]

/-- The north-west diagram with rows `(4, 4, 0, 0)` (`4×4`, `8` cells). -/
def smallUD4 : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)}

/-- `Det_4(I + A + B)` on the diagram with rows `(4, 4, 0, 0)`, written as a sum of `6`
separated products (found by unit-pivot elimination). -/
lemma small_restr_UD4 {K : Type*} [Field K] :
    restr (detPoly K 4) (smallOne K 4) (famA smallUD4) (famA smallUD4) =
      (1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4) + X (Sum.inl 5)) * (1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 4) + X (Sum.inr 5)) +
      (X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4) + X (Sum.inl 5)) * (-(X (Sum.inr 0) * X (Sum.inr 5)) + X (Sum.inr 1) * X (Sum.inr 4) - X (Sum.inr 5)) +
      (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4)) * (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 4)) +
      (X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4)) * (X (Sum.inr 0) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 4)) +
      (X (Sum.inl 4)) * (-(X (Sum.inr 1))) +
      (X (Sum.inl 1)) * (-(X (Sum.inr 4))) := by
  classical
  rw [restr, detPoly, AlgHom.map_det, small_det_fin_4]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA]
  simp [smallUD4, smallOne, cellE, finProdFinEquiv]
  ring

/-- The rank of `Det_4(I + A + B)` on the diagram with rows `(4, 4, 0, 0)` is at most `6`. -/
lemma small_sep_UD4 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 4) (smallOne K 4) (famA smallUD4) (famA smallUD4)) 6 := by
  rw [small_restr_UD4]
  refine small_sep_explicit ![(1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4) + X (Sum.inl 5)), (X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4) + X (Sum.inl 5)), (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4)), (X (Sum.inl 0) * X (Sum.inl 5) - X (Sum.inl 1) * X (Sum.inl 4)), (X (Sum.inl 4)), (X (Sum.inl 1))]
    ![(1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 4) + X (Sum.inr 5)), (-(X (Sum.inr 0) * X (Sum.inr 5)) + X (Sum.inr 1) * X (Sum.inr 4) - X (Sum.inr 5)), (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 4)), (X (Sum.inr 0) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 4)), (-(X (Sum.inr 1))), (-(X (Sum.inr 4)))] ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    simp only [add_assoc]

/-- The north-west diagram with rows `(5, 5, 2, 0, 0)` (`5×5`, `12` cells). -/
def smallUD5 : Finset (Fin 5 × Fin 5) := {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1)}

set_option maxHeartbeats 4000000 in
/-- `Det_5(I + A + B)` on the diagram with rows `(5, 5, 2, 0, 0)`, written as a sum of `18`
separated products (found by unit-pivot elimination). -/
lemma small_restr_UD5 {K : Type*} [Field K] :
    restr (detPoly K 5) (smallOne K 5) (famA smallUD5) (famA smallUD5) =
      (1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 2) * X (Sum.inl 10) + X (Sum.inl 6) - X (Sum.inl 7) * X (Sum.inl 11)) * (1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 6) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 10) + X (Sum.inr 6) - X (Sum.inr 7) * X (Sum.inr 11)) +
      (X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) + X (Sum.inl 6) - X (Sum.inl 7) * X (Sum.inl 11)) * (-(X (Sum.inr 0) * X (Sum.inr 6)) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) + X (Sum.inr 1) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 6) + X (Sum.inr 7) * X (Sum.inr 11)) +
      (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 2) * X (Sum.inl 10)) * (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 6) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) + X (Sum.inr 1) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 10)) +
      (X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10)) * (X (Sum.inr 0) * X (Sum.inr 6) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10)) +
      (X (Sum.inl 7) * X (Sum.inl 11)) * (-(X (Sum.inr 2) * X (Sum.inr 10))) +
      (X (Sum.inl 0) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 10) + X (Sum.inl 11)) * (-(X (Sum.inr 0) * X (Sum.inr 7)) + X (Sum.inr 2) * X (Sum.inr 5) - X (Sum.inr 7)) +
      (X (Sum.inl 0) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 5) + X (Sum.inl 7)) * (-(X (Sum.inr 0) * X (Sum.inr 11)) + X (Sum.inr 1) * X (Sum.inr 10) - X (Sum.inr 11)) +
      (X (Sum.inl 0) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 10)) * (X (Sum.inr 0) * X (Sum.inr 7) - X (Sum.inr 2) * X (Sum.inr 5)) +
      (X (Sum.inl 0) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 5)) * (X (Sum.inr 0) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 10)) +
      (X (Sum.inl 5) - X (Sum.inl 7) * X (Sum.inl 10)) * (-(X (Sum.inr 1)) + X (Sum.inr 2) * X (Sum.inr 11)) +
      (X (Sum.inl 1) - X (Sum.inl 2) * X (Sum.inl 11)) * (-(X (Sum.inr 5)) + X (Sum.inr 7) * X (Sum.inr 10)) +
      (X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 10)) * (X (Sum.inr 2)) +
      (X (Sum.inl 2) * X (Sum.inl 11)) * (X (Sum.inr 7) * X (Sum.inr 10)) +
      (X (Sum.inl 2)) * (X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 10)) +
      (X (Sum.inl 7) * X (Sum.inl 10)) * (X (Sum.inr 2) * X (Sum.inr 11)) +
      (X (Sum.inl 10)) * (X (Sum.inr 1) * X (Sum.inr 7) - X (Sum.inr 2) * X (Sum.inr 6)) +
      (X (Sum.inl 1) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 6)) * (X (Sum.inr 10)) +
      (X (Sum.inl 2) * X (Sum.inl 10)) * (-(X (Sum.inr 7) * X (Sum.inr 11))) := by
  classical
  rw [restr, detPoly, AlgHom.map_det, small_det_fin_5]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA]
  simp [smallUD5, smallOne, cellE, finProdFinEquiv]
  ring

set_option maxHeartbeats 4000000 in
/-- The rank of `Det_5(I + A + B)` on the diagram with rows `(5, 5, 2, 0, 0)` is at most `18`. -/
lemma small_sep_UD5 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 5) (smallOne K 5) (famA smallUD5) (famA smallUD5)) 18 := by
  rw [small_restr_UD5]
  refine small_sep_explicit ![(1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 2) * X (Sum.inl 10) + X (Sum.inl 6) - X (Sum.inl 7) * X (Sum.inl 11)), (X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) + X (Sum.inl 6) - X (Sum.inl 7) * X (Sum.inl 11)), (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 2) * X (Sum.inl 10)), (X (Sum.inl 0) * X (Sum.inl 6) - X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 5) + X (Sum.inl 1) * X (Sum.inl 7) * X (Sum.inl 10) + X (Sum.inl 2) * X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 10)), (X (Sum.inl 7) * X (Sum.inl 11)), (X (Sum.inl 0) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 10) + X (Sum.inl 11)), (X (Sum.inl 0) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 5) + X (Sum.inl 7)), (X (Sum.inl 0) * X (Sum.inl 11) - X (Sum.inl 1) * X (Sum.inl 10)), (X (Sum.inl 0) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 5)), (X (Sum.inl 5) - X (Sum.inl 7) * X (Sum.inl 10)), (X (Sum.inl 1) - X (Sum.inl 2) * X (Sum.inl 11)), (X (Sum.inl 5) * X (Sum.inl 11) - X (Sum.inl 6) * X (Sum.inl 10) - X (Sum.inl 10)), (X (Sum.inl 2) * X (Sum.inl 11)), (X (Sum.inl 2)), (X (Sum.inl 7) * X (Sum.inl 10)), (X (Sum.inl 10)), (X (Sum.inl 1) * X (Sum.inl 7) - X (Sum.inl 2) * X (Sum.inl 6)), (X (Sum.inl 2) * X (Sum.inl 10))]
    ![(1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 6) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 10) + X (Sum.inr 6) - X (Sum.inr 7) * X (Sum.inr 11)), (-(X (Sum.inr 0) * X (Sum.inr 6)) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) + X (Sum.inr 1) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 6) + X (Sum.inr 7) * X (Sum.inr 11)), (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 6) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) + X (Sum.inr 1) * X (Sum.inr 5) - X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) - X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 10)), (X (Sum.inr 0) * X (Sum.inr 6) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 5) + X (Sum.inr 1) * X (Sum.inr 7) * X (Sum.inr 10) + X (Sum.inr 2) * X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 10)), (-(X (Sum.inr 2) * X (Sum.inr 10))), (-(X (Sum.inr 0) * X (Sum.inr 7)) + X (Sum.inr 2) * X (Sum.inr 5) - X (Sum.inr 7)), (-(X (Sum.inr 0) * X (Sum.inr 11)) + X (Sum.inr 1) * X (Sum.inr 10) - X (Sum.inr 11)), (X (Sum.inr 0) * X (Sum.inr 7) - X (Sum.inr 2) * X (Sum.inr 5)), (X (Sum.inr 0) * X (Sum.inr 11) - X (Sum.inr 1) * X (Sum.inr 10)), (-(X (Sum.inr 1)) + X (Sum.inr 2) * X (Sum.inr 11)), (-(X (Sum.inr 5)) + X (Sum.inr 7) * X (Sum.inr 10)), (X (Sum.inr 2)), (X (Sum.inr 7) * X (Sum.inr 10)), (X (Sum.inr 5) * X (Sum.inr 11) - X (Sum.inr 6) * X (Sum.inr 10) - X (Sum.inr 10)), (X (Sum.inr 2) * X (Sum.inr 11)), (X (Sum.inr 1) * X (Sum.inr 7) - X (Sum.inr 2) * X (Sum.inr 6)), (X (Sum.inr 10)), (-(X (Sum.inr 7) * X (Sum.inr 11)))] ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    simp only [add_assoc]



/-- Expansion along a last row that is a unit row. -/
lemma small_det_last {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ j, A (Fin.last n) j = if j = Fin.last n then 1 else 0) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · simp [h, Fin.succAbove_last]
  · intro j _ hj
    simp [h, hj]
  · simp

/-- The north-west diagram with rows `(6, 6, 6, 0, 0, 0)` (`6×6`, `18` cells). -/
def smallUD6 : Finset (Fin 6 × Fin 6) := {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5)}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- `Det_6(I + A + B)` on the diagram with rows `(6, 6, 6, 0, 0, 0)`, written as a sum of `20`
separated products (found by unit-pivot elimination). -/
lemma small_restr_UD6 {K : Type*} [Field K] :
    restr (detPoly K 6) (smallOne K 6) (famA smallUD6) (famA smallUD6) =
      (1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12) + X (Sum.inl 7) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 14)) * (1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 7) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 0) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 6) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 12) + X (Sum.inr 7) + X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 14)) +
      (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 14)) * (-(X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14)) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 0) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 12) - X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 14)) +
      (X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) + X (Sum.inl 7) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13)) * (-(X (Sum.inr 0) * X (Sum.inr 7)) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 1) * X (Sum.inr 6) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 7) - X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 13)) +
      (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13)) * (X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 13)) +
      (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12)) * (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 7) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 0) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 6) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 12)) +
      (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12)) * (X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 0) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 12)) +
      (X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12)) * (X (Sum.inr 0) * X (Sum.inr 7) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 6) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12)) +
      (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12)) * (-(X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14)) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12)) +
      (X (Sum.inl 0) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 12) + X (Sum.inl 13)) * (-(X (Sum.inr 0) * X (Sum.inr 8)) + X (Sum.inr 2) * X (Sum.inr 6) - X (Sum.inr 8)) +
      (X (Sum.inl 0) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 6) + X (Sum.inl 8)) * (-(X (Sum.inr 0) * X (Sum.inr 13)) + X (Sum.inr 1) * X (Sum.inr 12) - X (Sum.inr 13)) +
      (X (Sum.inl 0) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 12)) * (X (Sum.inr 0) * X (Sum.inr 8) - X (Sum.inr 2) * X (Sum.inr 6)) +
      (X (Sum.inl 0) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 6)) * (X (Sum.inr 0) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 12)) +
      (X (Sum.inl 6) + X (Sum.inl 6) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 12)) * (-(X (Sum.inr 1)) - X (Sum.inr 1) * X (Sum.inr 14) + X (Sum.inr 2) * X (Sum.inr 13)) +
      (X (Sum.inl 6) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 12)) * (X (Sum.inr 1) * X (Sum.inr 14) - X (Sum.inr 2) * X (Sum.inr 13)) +
      (X (Sum.inl 1) + X (Sum.inl 1) * X (Sum.inl 14) - X (Sum.inl 2) * X (Sum.inl 13)) * (-(X (Sum.inr 6)) - X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 12)) +
      (X (Sum.inl 1) * X (Sum.inl 14) - X (Sum.inl 2) * X (Sum.inl 13)) * (X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 12)) +
      (X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 12)) * (X (Sum.inr 2)) +
      (X (Sum.inl 2)) * (X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 12)) +
      (X (Sum.inl 12)) * (X (Sum.inr 1) * X (Sum.inr 8) - X (Sum.inr 2) * X (Sum.inr 7)) +
      (X (Sum.inl 1) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 7)) * (X (Sum.inr 12)) := by
  classical
  rw [restr, detPoly, AlgHom.map_det]
  rw [small_det_last _ (by intro j; fin_cases j <;> simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA] <;> simp [smallUD6, smallOne, cellE, finProdFinEquiv]),
    small_det_last _ (by intro j; fin_cases j <;> simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA] <;> simp [smallUD6, smallOne, cellE, finProdFinEquiv]),
    small_det_last _ (by intro j; fin_cases j <;> simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA] <;> simp [smallUD6, smallOne, cellE, finProdFinEquiv]),
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, small_sum_famA]
  simp [smallUD6, smallOne, cellE, finProdFinEquiv]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The rank of `Det_6(I + A + B)` on the diagram with rows `(6, 6, 6, 0, 0, 0)` is at most `20`. -/
lemma small_sep_UD6 {K : Type*} [Field K] :
    Sep (Set.range Sum.inl) (restr (detPoly K 6) (smallOne K 6) (famA smallUD6) (famA smallUD6)) 20 := by
  rw [small_restr_UD6]
  refine small_sep_explicit ![(1 + X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12) + X (Sum.inl 7) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 14)), (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 14)), (X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) + X (Sum.inl 7) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13)), (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) + X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 13)), (X (Sum.inl 0) + X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12)), (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) + X (Sum.inl 0) * X (Sum.inl 14) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 2) * X (Sum.inl 12)), (X (Sum.inl 0) * X (Sum.inl 7) + X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12)), (X (Sum.inl 0) * X (Sum.inl 7) * X (Sum.inl 14) - X (Sum.inl 0) * X (Sum.inl 8) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 6) * X (Sum.inl 14) + X (Sum.inl 1) * X (Sum.inl 8) * X (Sum.inl 12) + X (Sum.inl 2) * X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 2) * X (Sum.inl 7) * X (Sum.inl 12)), (X (Sum.inl 0) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 12) + X (Sum.inl 13)), (X (Sum.inl 0) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 6) + X (Sum.inl 8)), (X (Sum.inl 0) * X (Sum.inl 13) - X (Sum.inl 1) * X (Sum.inl 12)), (X (Sum.inl 0) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 6)), (X (Sum.inl 6) + X (Sum.inl 6) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 12)), (X (Sum.inl 6) * X (Sum.inl 14) - X (Sum.inl 8) * X (Sum.inl 12)), (X (Sum.inl 1) + X (Sum.inl 1) * X (Sum.inl 14) - X (Sum.inl 2) * X (Sum.inl 13)), (X (Sum.inl 1) * X (Sum.inl 14) - X (Sum.inl 2) * X (Sum.inl 13)), (X (Sum.inl 6) * X (Sum.inl 13) - X (Sum.inl 7) * X (Sum.inl 12) - X (Sum.inl 12)), (X (Sum.inl 2)), (X (Sum.inl 12)), (X (Sum.inl 1) * X (Sum.inl 8) - X (Sum.inl 2) * X (Sum.inl 7))]
    ![(1 + X (Sum.inr 0) + X (Sum.inr 0) * X (Sum.inr 7) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 0) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 6) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 12) + X (Sum.inr 7) + X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 14)), (-(X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14)) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 0) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 12) - X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 14)), (-(X (Sum.inr 0) * X (Sum.inr 7)) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 1) * X (Sum.inr 6) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 7) - X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 13)), (X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 13)), (-(X (Sum.inr 0)) - X (Sum.inr 0) * X (Sum.inr 7) - X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 0) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 6) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 12)), (X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 0) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 12)), (X (Sum.inr 0) * X (Sum.inr 7) + X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14) - X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 6) - X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) + X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12)), (-(X (Sum.inr 0) * X (Sum.inr 7) * X (Sum.inr 14)) + X (Sum.inr 0) * X (Sum.inr 8) * X (Sum.inr 13) + X (Sum.inr 1) * X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 1) * X (Sum.inr 8) * X (Sum.inr 12) - X (Sum.inr 2) * X (Sum.inr 6) * X (Sum.inr 13) + X (Sum.inr 2) * X (Sum.inr 7) * X (Sum.inr 12)), (-(X (Sum.inr 0) * X (Sum.inr 8)) + X (Sum.inr 2) * X (Sum.inr 6) - X (Sum.inr 8)), (-(X (Sum.inr 0) * X (Sum.inr 13)) + X (Sum.inr 1) * X (Sum.inr 12) - X (Sum.inr 13)), (X (Sum.inr 0) * X (Sum.inr 8) - X (Sum.inr 2) * X (Sum.inr 6)), (X (Sum.inr 0) * X (Sum.inr 13) - X (Sum.inr 1) * X (Sum.inr 12)), (-(X (Sum.inr 1)) - X (Sum.inr 1) * X (Sum.inr 14) + X (Sum.inr 2) * X (Sum.inr 13)), (X (Sum.inr 1) * X (Sum.inr 14) - X (Sum.inr 2) * X (Sum.inr 13)), (-(X (Sum.inr 6)) - X (Sum.inr 6) * X (Sum.inr 14) + X (Sum.inr 8) * X (Sum.inr 12)), (X (Sum.inr 6) * X (Sum.inr 14) - X (Sum.inr 8) * X (Sum.inr 12)), (X (Sum.inr 2)), (X (Sum.inr 6) * X (Sum.inr 13) - X (Sum.inr 7) * X (Sum.inr 12) - X (Sum.inr 12)), (X (Sum.inr 1) * X (Sum.inr 8) - X (Sum.inr 2) * X (Sum.inr 7)), (X (Sum.inr 12))] ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · intro i; fin_cases i <;> dsimp <;> small_supp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    simp only [add_assoc]

end Upper

/-! ### Proposition `pr:small` for ROABPs -/

variable {F : Type*} [Field F]

section Assembly

/-- **Proposition `pr:small`, consequence, from a certificate.**  Let `F` be any field, `p ≥ 0`.
If an ROABP `H` over `F` on the `d² + p` variables `(Fin d × Fin d) ⊕ Fin p`, reading them in
any order, computes `Det_d(ρ(Ax + b))` with `A` invertible (the hypotheses of
`elementary_bound`), and the certificate check `smallAllOK d μ` passes, then the width of `H`
is at least `μ`. -/
theorem small_bound_of_cert {d μ p n w : ℕ} (hcert : smallAllOK d μ = true)
    (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
    (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F) (hA : IsUnit A)
    (b : (Fin d × Fin d) ⊕ Fin p → F)
    (hH : H.eval = MvPolynomial.aeval
      (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d)) :
    μ ≤ w := by
  classical
  let L : (Fin d × Fin d) ⊕ Fin p → Fin d × Fin d → F := fun s ij => A (Sum.inl ij) s
  let Z0 : Fin d × Fin d → F := fun ij => b (Sum.inl ij)
  have hL : Submodule.span F (Set.range L) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun Mx => ?_
    let v : (Fin d × Fin d) ⊕ Fin p → F := Sum.elim Mx 0
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨A⁻¹.mulVec v, ?_⟩
    funext ij
    have := congrFun (show A.mulVec (A⁻¹.mulVec v) = v by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) (Sum.inl ij)
    simp only [Matrix.mulVec, dotProduct, v, Sum.elim_inl] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hH' : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s)
      (detPoly F d) := by
    rw [hH]
    exact congrArg (fun g => aeval g (detPoly F d)) (funext fun x => add_comm _ _)
  obtain ⟨U, V, hU, hV, hc⟩ := exists_cut_pair (detPoly F d) Z0 L hL H hH' (d * d / 2) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega)
  rw [map_detPoly] at hc
  exact small_lower_of_cert hcert hU hV hc

end Assembly

/-! ### Kernel-checked certificates

Each `smallAllOK d μ = true` checks containment once per diagram and validates
triangular minors only on the unordered pairs of covering subdiagrams. -/

section Certs

set_option maxRecDepth 100000

/-- Certificate for `d = 2`, `μ₂ ≥ 2`. -/
theorem small_cert_2 : smallAllOK 2 2 = true := by decide +kernel

/-- Certificate for `d = 3`, `μ₃ ≥ 4`. -/
theorem small_cert_3 : smallAllOK 3 4 = true := by decide +kernel

/-- Certificate for `d = 4`, `μ₄ ≥ 6`. -/
theorem small_cert_4 : smallAllOK 4 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Certificate for `d = 5`, `μ₅ ≥ 18` (10 crop pairs). -/
theorem small_cert_5 : smallAllOK 5 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Certificate for `d = 6`, `μ₆ ≥ 20` (6 crop pairs). -/
theorem small_cert_6 : smallAllOK 6 20 = true := by decide +kernel

end Certs

/-! ### Proposition `pr:small` for `d ≤ 6` -/

/-- The exact minima `μ_d` of Proposition `pr:small` (`d = 2, …, 8`; `0` elsewhere). -/
def smallMu (d : ℕ) : ℕ := [0, 0, 2, 4, 6, 18, 20, 68, 70].getD d 0

/-- The certificates, as one statement for `2 ≤ d ≤ 6`. -/
theorem small_cert {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 6) : smallAllOK d (smallMu d) = true := by
  obtain ⟨h2, h6⟩ := hd
  interval_cases d
  · exact small_cert_2
  · exact small_cert_3
  · exact small_cert_4
  · exact small_cert_5
  · exact small_cert_6

/-- An equal pair of coordinate spaces of north-west diagrams with `⌊d²/2⌋` cells whose rank at
`Z = I` is at most `μ` gives the upper bound `μ` (via Lemma `le:identity`). -/
theorem small_upper_of_sep {K : Type*} [Field K] [Infinite K] {d μ : ℕ}
    {D : Finset (Fin d × Fin d)} (hD : IsNWFin D) (hc : D.card = d * d / 2)
    (h : Sep (Set.range Sum.inl) (restr (detPoly K d) (smallOne K d) (famA D) (famA D)) μ) :
    ∃ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 ∧
      finrank K V = d * d / 2 ∧ CutLE (detPoly K d) U V μ :=
  ⟨coordSpace D, coordSpace D, by rw [finrank_coordSpace, hc], by rw [finrank_coordSpace, hc],
    (small_identity hD hD μ).mpr h⟩

/-- The upper bounds `μ_d` for `2 ≤ d ≤ 6`, by the explicit equal pairs. -/
theorem small_upper {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 6) :
    ∃ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 ∧
      finrank K V = d * d / 2 ∧ CutLE (detPoly K d) U V (smallMu d) := by
  obtain ⟨h2, h6⟩ := hd
  interval_cases d
  · exact small_upper_of_sep (by unfold IsNWFin smallUD2; decide) (by decide) small_sep_UD2
  · exact small_upper_of_sep (by unfold IsNWFin smallUD3; decide) (by decide) small_sep_UD3
  · exact small_upper_of_sep (by unfold IsNWFin smallUD4; decide) (by decide) small_sep_UD4
  · exact small_upper_of_sep (by unfold IsNWFin smallUD5; decide) (by decide) small_sep_UD5
  · exact small_upper_of_sep (by unfold IsNWFin smallUD6; decide) (by decide) small_sep_UD6

/-- **Proposition `pr:small`, exact minimum, kernel-checked for `2 ≤ d ≤ 6`.**  Over an
infinite field, `μ_d = min R_{Det_d}(U, V)` over pairs of `⌊d²/2⌋`-dimensional subspaces equals
`2, 4, 6, 18, 20` for `d = 2, …, 6`: some pair attains `μ_d`, and every pair has
`R_{Det_d}(U, V) ≥ μ_d`. -/
theorem small_exact {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 6) :
    (∃ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 ∧
      finrank K V = d * d / 2 ∧ CutLE (detPoly K d) U V (smallMu d)) ∧
    ∀ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 →
      finrank K V = d * d / 2 → ∀ w, CutLE (detPoly K d) U V w → smallMu d ≤ w :=
  ⟨small_upper hd, fun _ _ hU hV _ h => small_lower_of_cert (small_cert hd) hU hV h⟩

/-- **Proposition `pr:small`, consequence for ROABPs, kernel-checked for `2 ≤ d ≤ 6`.**  Every
ROABP as in Theorem `th:main` (any field `F`, any padding `p`, `A` invertible) computing
`Det_d(ρ(Ax + b))` has width at least `μ_d` (`2, 4, 6, 18, 20` for `d = 2, …, 6`). -/
theorem small_bound {d p n w : ℕ} (hd : 2 ≤ d ∧ d ≤ 6)
    (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
    (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F) (hA : IsUnit A)
    (b : (Fin d × Fin d) ⊕ Fin p → F)
    (hH : H.eval = MvPolynomial.aeval
      (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d)) :
    smallMu d ≤ w :=
  small_bound_of_cert (small_cert hd) H A hA b hH

end DetOrbit
