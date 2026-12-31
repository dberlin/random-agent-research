module

public import RecoverConverseCore
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Dimensions at simultaneous equality

The paper's closing remark: at the two upper endpoints `D_R = 2d(r+1)`,
`D_C = 2γ(r+1)` the unpunctured example uses the fewest possible rows and columns.
For any ambiguity `W = L + E = L' + E'` with `rank L = r`, `rank L' ≤ r`, `L ≠ L'`,
both error bounds, and the two distances at least those endpoint values,

* `card_le_of_ambiguity`: `4γr ≤ s` (the number of rows), and
* `dim_bounds`: also `4dr ≤ v`, by transposition.

The argument of the paper: a relation of `L'` modulo the column space `U` of `L` uses
at most `r` columns, so `Δ = L - L'` sends it into `U` with weight at most `2γr`, below
the distance; hence `Δ` kills the kernel of `L'` modulo `U` and uniqueness follows as in
`ImplicitRecovery`. So the image of `U'` modulo `U` has dimension `r`: the two column
spaces are `r`-dimensional with zero intersection, and likewise the two row spaces. The
stacked matrix then has rank `2r`, so the range of `Δ` is `U ⊕ U'`. Any `r + 1` columns
of a column basis of `Δ` span a space meeting `U`, so their supports (each of size at
most `2γ`) cover at least `D_C = 2γ(r+1)` coordinates; hence all `2r` basis columns have
pairwise disjoint supports of size `2γ`.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Two pieces of linear algebra -/

/-- Every subspace of a coordinate space is the kernel of a matrix. -/
theorem exists_ker_matrix (U : Submodule ℚ (ι → ℚ)) :
    ∃ (m : ℕ) (M : Matrix (Fin m) ι ℚ), LinearMap.ker M.mulVecLin = U := by
  classical
  set Q := (ι → ℚ) ⧸ U
  set m := finrank ℚ Q with hm
  let e : Q ≃ₗ[ℚ] (Fin m → ℚ) := (Module.finBasis ℚ Q).equivFun
  let f : (ι → ℚ) →ₗ[ℚ] (Fin m → ℚ) := e.toLinearMap ∘ₗ U.mkQ
  refine ⟨m, LinearMap.toMatrix' f, ?_⟩
  have hf : (LinearMap.toMatrix' f).mulVecLin = f := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  ext x
  simp only [LinearMap.mem_ker, hf, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff]
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

omit [DecidableEq ι] in
/-- A row of a matrix whose kernel contains the kernel of `L` lies in the row space of
`L`: the row is a functional vanishing on that kernel, so it factors through `L`. -/
theorem row_mem_span_row {L B : Matrix ι κ ℚ}
    (h : L.mulVecLin.ker ≤ B.mulVecLin.ker) (i : ι) :
    B.row i ∈ span ℚ (Set.range L.row) := by
  classical
  let f : Dual ℚ (κ → ℚ) := (LinearMap.proj i).comp B.mulVecLin
  have hf : f ∈ L.mulVecLin.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, mem_dualAnnihilator]
    intro x hx
    exact congrFun (LinearMap.mem_ker.mp (h hx)) i
  obtain ⟨φ, hφ⟩ := hf
  rw [← col_transpose, ← range_mulVecLin]
  refine ⟨fun k => φ (Pi.basisFun ℚ ι k), ?_⟩
  funext j
  have hev := LinearMap.congr_fun hφ (Pi.single j 1)
  simp only [LinearMap.dualMap_apply, f, LinearMap.comp_apply, LinearMap.proj_apply,
    mulVecLin_apply, mulVec_single_one] at hev
  have hsum := congrArg φ ((Pi.basisFun ℚ ι).sum_repr (L.col j))
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at hsum
  exact hsum.trans hev

/-- Vectors supported inside a fixed set form a submodule, so a combination of them is
supported there too. -/
theorem supp_subset_of_mem_span {S : Finset ι} {T : Set (ι → ℚ)}
    (hT : ∀ y ∈ T, supp y ⊆ S) {x : ι → ℚ} (hx : x ∈ span ℚ T) : supp x ⊆ S := by
  classical
  let P : Submodule ℚ (ι → ℚ) :=
    { carrier := {y | ∀ i, i ∉ S → y i = 0}
      add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
      zero_mem' := by intro i _; rfl
      smul_mem' := by intro c a ha i hi; simp [ha i hi] }
  have hsub : T ⊆ (P : Set (ι → ℚ)) := by
    intro y hy i hi
    by_contra hne
    exact hi (hT y hy (mem_supp.mpr hne))
  have := (span_le.mpr hsub) hx
  intro i hi
  by_contra hiS
  exact (mem_supp.mp hi) (this i hiS)


omit [DecidableEq ι] in
/-- Rank-nullity for the restriction of a map to a submodule, in `finrank` form. -/
theorem finrank_map_add_finrank_inf_ker {m : ℕ} (f : (ι → ℚ) →ₗ[ℚ] (Fin m → ℚ))
    (p : Submodule ℚ (ι → ℚ)) :
    finrank ℚ ↥(p.map f) + finrank ℚ ↥(p ⊓ LinearMap.ker f) = finrank ℚ ↥p := by
  have h := LinearMap.rank_map_add_rank_inf_ker f p
  have h1 : Module.rank ℚ ↥(p.map f) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ _
  have h2 : Module.rank ℚ ↥(p ⊓ LinearMap.ker f) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ _
  have := congrArg Cardinal.toNat h
  rwa [Cardinal.toNat_add h1 h2] at this

omit [DecidableEq ι] in
private theorem weight_sub' {x y : ι → ℚ} {k : ℕ}
    (hx : hammingNorm x ≤ k) (hy : hammingNorm y ≤ k) : hammingNorm (x - y) ≤ 2 * k := by
  have h := hammingDist_triangle y 0 x
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm,
    add_comm (-y), ← sub_eq_add_neg] at h
  rw [two_mul]
  exact h.trans (Nat.add_le_add hy hx)

/-! ### Uniqueness when the two column spaces are not independent -/

section Ambiguity

variable {L L' E E' : Matrix ι κ ℚ} {r d γ : ℕ}

/-- The paper's first step: if the column space of `L'` does not contribute `r` new
dimensions, the relations of `L'` modulo the column space of `L` are short enough that
`L - L'` annihilates them, and uniqueness follows as in `ImplicitRecovery`. -/
theorem eq_of_finrank_sup_lt
    (heq : L + E = L' + E') (hrank : L.rank = r) (hrank' : L'.rank ≤ r)
    (hec : ∀ j, hammingNorm (E.col j) ≤ γ) (hfc : ∀ j, hammingNorm (E'.col j) ≤ γ)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hfr : ∀ i, hammingNorm (E'.row i) ≤ d)
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * r))
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    (hdim : finrank ℚ ↥(span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col)) < 2 * r) :
    L' = L := by
  classical
  set U := span ℚ (Set.range L.col) with hU
  set U' := span ℚ (Set.range L'.col) with hU'
  obtain ⟨m, M, hM⟩ := exists_ker_matrix U
  have hdiff : L - L' = E' - E := sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm L' E'))
  have hΔcol : ∀ j, hammingNorm ((L - L').col j) ≤ 2 * γ := by
    intro j
    rw [hdiff, col_sub, Pi.sub_apply]
    exact weight_sub' (hfc j) (hec j)
  -- the rank of `L'` modulo `U`
  have hfU : finrank ℚ ↥U = r := by
    rw [hU, ← Matrix.rank_eq_finrank_span_cols, hrank]
  have hmapU : U.map M.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, hx, rfl⟩
    have : x ∈ LinearMap.ker M.mulVecLin := by rw [hM]; exact hx
    simpa using LinearMap.mem_ker.mp this
  have hrankML : (M * L').rank < r := by
    have hrange : LinearMap.range (M * L').mulVecLin = U'.map M.mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, range_mulVecLin]
    have h1 := finrank_map_add_finrank_inf_ker M.mulVecLin U'
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U U'
    have h3 : U' ⊓ LinearMap.ker M.mulVecLin = U ⊓ U' := by rw [hM, inf_comm]
    have h4 : Matrix.rank (M * L') = finrank ℚ ↥(U'.map M.mulVecLin) := by
      rw [Matrix.rank, hrange]
    rw [h3] at h1
    omega
  -- short relations are annihilated by the difference
  have hshort : LinearMap.ker (M * L').mulVecLin ≤ LinearMap.ker (L - L').mulVecLin := by
    rw [ker_eq_span_short (M * L')]
    apply span_le.mpr
    rintro x ⟨hx, hw⟩
    apply LinearMap.mem_ker.mpr
    change (L - L') *ᵥ x = 0
    by_contra hn
    have hLx : L *ᵥ x ∈ U := by
      rw [hU, ← range_mulVecLin]
      exact L.mulVecLin.mem_range_self x
    have hL'x : L' *ᵥ x ∈ U := by
      rw [← hM]
      apply LinearMap.mem_ker.mpr
      show M *ᵥ (L' *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec]
      exact hx
    have hmemU : (L - L') *ᵥ x ∈ U := by
      rw [sub_mulVec]
      exact U.sub_mem hLx hL'x
    have hwt : hammingNorm ((L - L') *ᵥ x) ≤ 2 * γ * r :=
      (weight_mulVec hΔcol x).trans (Nat.mul_le_mul_left _ (by omega))
    exact (hcol _ hmemU hn).not_ge hwt
  have hkerL' : LinearMap.ker L'.mulVecLin ≤ LinearMap.ker (L - L').mulVecLin := by
    refine le_trans (fun x hx => ?_) hshort
    apply LinearMap.mem_ker.mpr
    show (M * L') *ᵥ x = 0
    have h2 : L' *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  have hker : LinearMap.ker L'.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
    intro x hx
    have h1 : (L - L') *ᵥ x = 0 := LinearMap.mem_ker.mp (hkerL' hx)
    have h2 : L' *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    rw [sub_mulVec, h2, sub_zero] at h1
    exact LinearMap.mem_ker.mpr h1
  have hsame : LinearMap.ker L'.mulVecLin = LinearMap.ker L.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le hker ?_
    have hL := L.mulVecLin.finrank_range_add_finrank_ker
    have hB := L'.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hrank hrank'
    omega
  -- the rows of the difference lie in the common row space and are too light
  have hzero : ∀ i, (L - L').row i = 0 := by
    intro i
    by_contra hn
    exact (hrow _ (row_mem_span_row (B := L - L') (hsame.ge.trans hkerL') i) hn).not_ge
      (by rw [hdiff, row_sub, Pi.sub_apply]; exact weight_sub' (hfr i) (her i))
  have : L - L' = 0 := by
    ext i j
    exact congrFun (hzero i) j
  exact (sub_eq_zero.mp this).symm

end Ambiguity


theorem finrank_submodule_prod {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (p : Submodule ℚ A) (q : Submodule ℚ B) :
    finrank ℚ ↥(p.prod q) = finrank ℚ ↥p + finrank ℚ ↥q := by
  have e : ↥(p.prod q) ≃ₗ[ℚ] ↥p × ↥q :=
    { toFun := fun x =>
        (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), Submodule.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-! ### The ambiguity hypotheses -/

/-- An ambiguity at the two upper endpoints: `W = L + E = L' + E'` with `L ≠ L'`, both
error bounds, `rank L = r`, `rank L' ≤ r`, and the two distances of `L` at least
`2γ(r+1)` and `2d(r+1)`. -/
structure Amb (r d γ : ℕ) (L L' E E' : Matrix ι κ ℚ) : Prop where
  heq : L + E = L' + E'
  rank : L.rank = r
  rank' : L'.rank ≤ r
  ne : L ≠ L'
  erow : ∀ i, hammingNorm (E.row i) ≤ d
  ecol : ∀ j, hammingNorm (E.col j) ≤ γ
  frow : ∀ i, hammingNorm (E'.row i) ≤ d
  fcol : ∀ j, hammingNorm (E'.col j) ≤ γ
  dcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1) - 1)
  drow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1) - 1)

omit [DecidableEq ι] in
theorem distanceAbove_mono {U : Submodule ℚ (ι → ℚ)} {t t' : ℕ} (h : t' ≤ t)
    (hU : DistanceAbove U t) : DistanceAbove U t' :=
  fun x hx hn => lt_of_le_of_lt h (hU x hx hn)

variable {L L' E E' : Matrix ι κ ℚ} {r d γ : ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposing exchanges the two error budgets and the two distances. -/
theorem Amb.transpose (h : Amb r d γ L L' E E') : Amb r γ d Lᵀ L'ᵀ Eᵀ E'ᵀ where
  heq := by rw [← transpose_add, ← transpose_add, h.heq]
  rank := (Matrix.rank_transpose L).trans h.rank
  rank' := (Matrix.rank_transpose L').le.trans h.rank'
  ne := fun hc => h.ne (Matrix.transpose_injective hc)
  erow := h.ecol
  ecol := h.erow
  frow := h.fcol
  fcol := h.frow
  dcol := by rw [Matrix.col_transpose]; exact h.drow
  drow := by rw [← Matrix.col_transpose]; exact h.dcol

/-- The column spaces of `L` and `L'` are independent and `r`-dimensional. -/
theorem Amb.finrank_sup (h : Amb r d γ L L' E E') (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    finrank ℚ ↥(span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col)) = 2 * r := by
  set U := span ℚ (Set.range L.col) with hU
  set U' := span ℚ (Set.range L'.col) with hU'
  have hfU : finrank ℚ ↥U = r := by rw [hU, ← Matrix.rank_eq_finrank_span_cols, h.rank]
  have hfU' : finrank ℚ ↥U' ≤ r := by rw [hU', ← Matrix.rank_eq_finrank_span_cols]; exact h.rank'
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hlow : 2 * r ≤ finrank ℚ ↥(U ⊔ U') := by
    by_contra hc
    have hc1 : 2 * γ * (r + 1) = 2 * γ * r + 2 * γ := by ring
    have hc2 : 2 * d * (r + 1) = 2 * d * r + 2 * d := by ring
    have hc3 : 0 < 2 * d * r := Nat.mul_pos (Nat.mul_pos (by norm_num) hd) hr
    have hlt : finrank ℚ ↥(span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col)) < 2 * r := by
      rw [← hU, ← hU']; omega
    exact h.ne (eq_of_finrank_sup_lt h.heq h.rank h.rank' h.ecol h.fcol h.erow h.frow
      (distanceAbove_mono (by omega) h.dcol)
      (distanceAbove_mono (by omega) h.drow) hlt).symm
  omega

/-- The row spaces are independent too. -/
theorem Amb.finrank_sup_row (h : Amb r d γ L L' E E') (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    finrank ℚ ↥(span ℚ (Set.range L.row) ⊔ span ℚ (Set.range L'.row)) = 2 * r := by
  have := (h.transpose).finrank_sup hr hγ hd
  rwa [Matrix.col_transpose, Matrix.col_transpose] at this

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem range_row_fromRows (A B : Matrix ι κ ℚ) :
    Set.range (Matrix.fromRows A B).row = Set.range A.row ∪ Set.range B.row := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr i => exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

/-- The paper's stacked matrix: its rank is `2r`, so the pairs `(L x, L' x)` fill the
product of the two column spaces and the range of the difference is their sum. -/
theorem Amb.range_sub (h : Amb r d γ L L' E E') (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    LinearMap.range (L - L').mulVecLin
      = span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col) := by
  classical
  set U := span ℚ (Set.range L.col) with hU
  set U' := span ℚ (Set.range L'.col) with hU'
  have hle : LinearMap.range (L - L').mulVecLin ≤ U ⊔ U' := by
    rintro y ⟨x, rfl⟩
    have h1 : L.mulVecLin x ∈ U := by rw [hU, ← range_mulVecLin]; exact ⟨x, rfl⟩
    have h2 : L'.mulVecLin x ∈ U' := by rw [hU', ← range_mulVecLin]; exact ⟨x, rfl⟩
    have : (L - L').mulVecLin x = L.mulVecLin x - L'.mulVecLin x := by
      simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  -- the stacked matrix
  set S := Matrix.fromRows L L' with hS
  have hkerS : LinearMap.ker S.mulVecLin
      = LinearMap.ker L.mulVecLin ⊓ LinearMap.ker L'.mulVecLin := by
    ext x
    constructor
    · intro hx
      have hx' : S *ᵥ x = 0 := hx
      rw [hS, Matrix.fromRows_mulVec] at hx'
      exact ⟨LinearMap.mem_ker.mpr (funext fun i => congrFun hx' (Sum.inl i)),
        LinearMap.mem_ker.mpr (funext fun i => congrFun hx' (Sum.inr i))⟩
    · rintro ⟨h1, h2⟩
      have h1' : L *ᵥ x = 0 := h1
      have h2' : L' *ᵥ x = 0 := h2
      show S *ᵥ x = 0
      rw [hS, Matrix.fromRows_mulVec, h1', h2']
      ext i
      cases i <;> rfl
  have hrankS : S.rank = 2 * r := by
    rw [Matrix.rank_eq_finrank_span_row, hS, range_row_fromRows, Submodule.span_union]
    exact h.finrank_sup_row hr hd hγ
  have hnull : S.rank + finrank ℚ ↥(LinearMap.ker S.mulVecLin) = Fintype.card κ := by
    have := S.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.rank]
    simpa using this
  -- the product map
  set P := L.mulVecLin.prod L'.mulVecLin with hP
  have hkerP : LinearMap.ker P = LinearMap.ker S.mulVecLin := by rw [hP, LinearMap.ker_prod, hkerS]
  have hfU : finrank ℚ ↥U = r := by rw [hU, ← Matrix.rank_eq_finrank_span_cols, h.rank]
  have hfU' : finrank ℚ ↥U' = r := by
    have hsup := h.finrank_sup hr hd hγ
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U U'
    have h3 : finrank ℚ ↥U' ≤ r := by
      rw [hU', ← Matrix.rank_eq_finrank_span_cols]; exact h.rank'
    rw [← hU, ← hU'] at hsup
    omega
  have hrangeP : LinearMap.range P = U.prod U' := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro y ⟨x, rfl⟩
      exact ⟨by rw [hU, ← range_mulVecLin]; exact ⟨x, rfl⟩,
        by rw [hU', ← range_mulVecLin]; exact ⟨x, rfl⟩⟩
    · have hprod : finrank ℚ ↥(U.prod U') = 2 * r := by
        rw [finrank_submodule_prod, hfU, hfU']; ring
      have hrk := P.finrank_range_add_finrank_ker
      rw [hkerP] at hrk
      have hcard : Fintype.card κ = finrank ℚ (κ → ℚ) := by simp
      omega
  refine le_antisymm hle (sup_le ?_ ?_)
  · intro y hy
    have : (y, (0 : ι → ℚ)) ∈ LinearMap.range P := by rw [hrangeP]; exact ⟨hy, Submodule.zero_mem _⟩
    obtain ⟨x, hx⟩ := this
    refine ⟨x, ?_⟩
    have h1 : L.mulVecLin x = y := congrArg Prod.fst hx
    have h2 : L'.mulVecLin x = 0 := congrArg Prod.snd hx
    have : (L - L').mulVecLin x = L.mulVecLin x - L'.mulVecLin x := by
      simp
    rw [this, h1, h2, sub_zero]
  · intro y hy
    have : ((0 : ι → ℚ), y) ∈ LinearMap.range P := by rw [hrangeP]; exact ⟨Submodule.zero_mem _, hy⟩
    obtain ⟨x, hx⟩ := this
    have h1 : L.mulVecLin x = 0 := congrArg Prod.fst hx
    have h2 : L'.mulVecLin x = y := congrArg Prod.snd hx
    have h3 : (L - L').mulVecLin x = -y := by
      have : (L - L').mulVecLin x = L.mulVecLin x - L'.mulVecLin x := by
        simp
      rw [this, h1, h2, zero_sub]
    have : -y ∈ LinearMap.range (L - L').mulVecLin := ⟨x, h3⟩
    simpa using Submodule.neg_mem _ this


/-! ### Counting the rows -/

/-- The paper's count: any `r + 1` columns of a column basis of `Δ = L - L'` span a space
meeting the column space of `L`, so their supports cover at least `D_C = 2γ(r+1)`
coordinates; as each support has at most `2γ` elements they are disjoint and of size
exactly `2γ`, and there are `2r` of them. -/
theorem Amb.card_le (h : Amb r d γ L L' E E') (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    4 * γ * r ≤ Fintype.card ι := by
  classical
  have hdiff : L - L' = E' - E := sub_eq_sub_iff_add_eq_add.mpr (h.heq.trans (add_comm L' E'))
  have hΔcol : ∀ j, hammingNorm ((L - L').col j) ≤ 2 * γ := by
    intro j
    rw [hdiff, col_sub, Pi.sub_apply]
    exact weight_sub' (h.fcol j) (h.ecol j)
  have hrange : LinearMap.range (L - L').mulVecLin
      = span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col) := h.range_sub hr hd hγ
  have hsup := h.finrank_sup hr hd hγ
  have hfU : finrank ℚ ↥(span ℚ (Set.range L.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols, h.rank]
  have hrankΔ : (L - L').rank = 2 * r := by rw [Matrix.rank, hrange]; exact hsup
  obtain ⟨J, a, ha, hspan, hind⟩ := exists_linearIndependent' ℚ (L - L').col
  have : Fintype J := Fintype.ofInjective a ha
  have hcardJ : Fintype.card J = 2 * r := by
    rw [← finrank_span_eq_card hind, hspan, ← Matrix.rank_eq_finrank_span_cols, hrankΔ]
  set S : J → Finset ι := fun t => supp ((L - L').col (a t)) with hS
  have hScard : ∀ t, (S t).card ≤ 2 * γ := fun t => hΔcol (a t)
  -- any `r + 1` of the basis columns cover at least `2γ(r+1)` coordinates
  have hkey : ∀ T : Finset J, T.card = r + 1 → 2 * γ * (r + 1) ≤ (T.biUnion S).card := by
    intro T hT
    have hli : LinearIndependent ℚ (fun t : {x // x ∈ T} => ((L - L').col ∘ a) t.val) :=
      hind.comp _ Subtype.val_injective
    have hVfin : finrank ℚ ↥(span ℚ (((L - L').col ∘ a) '' ↑T)) = r + 1 := by
      have hc := finrank_span_eq_card hli
      rw [show Set.range (fun t : {x // x ∈ T} => ((L - L').col ∘ a) t.val)
        = ((L - L').col ∘ a) '' ↑T from (Set.image_eq_range _ _).symm, Fintype.card_coe, hT] at hc
      exact hc
    have hVle : span ℚ (((L - L').col ∘ a) '' ↑T)
        ≤ span ℚ (Set.range L.col) ⊔ span ℚ (Set.range L'.col) := by
      rw [← hrange]
      apply span_le.mpr
      rintro _ ⟨t, -, rfl⟩
      exact ⟨Pi.single (a t) 1, by simp⟩
    have hne : span ℚ (((L - L').col ∘ a) '' ↑T) ⊓ span ℚ (Set.range L.col) ≠ ⊥ := by
      intro hc
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (span ℚ (((L - L').col ∘ a) '' ↑T)) (span ℚ (Set.range L.col))
      rw [hc, hVfin, hfU] at h1
      have h2 : finrank ℚ ↥(span ℚ (((L - L').col ∘ a) '' ↑T) ⊔ span ℚ (Set.range L.col))
          ≤ 2 * r := (Submodule.finrank_mono (sup_le hVle le_sup_left)).trans_eq hsup
      simp only [finrank_bot] at h1
      omega
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hw : 2 * γ * (r + 1) ≤ hammingNorm y := by
      have := h.dcol y (Submodule.mem_inf.mp hy).2 hy0
      omega
    have hsupp : supp y ⊆ T.biUnion S := by
      refine supp_subset_of_mem_span ?_ (Submodule.mem_inf.mp hy).1
      rintro z ⟨t, htT, rfl⟩ i hi
      exact Finset.mem_biUnion.mpr ⟨t, htT, hi⟩
    calc 2 * γ * (r + 1) ≤ hammingNorm y := hw
      _ = (supp y).card := (card_supp y).symm
      _ ≤ (T.biUnion S).card := Finset.card_le_card hsupp
  -- the supports of distinct basis columns are disjoint
  have hdisj : ∀ t₁ t₂ : J, t₁ ≠ t₂ → Disjoint (S t₁) (S t₂) := by
    intro t₁ t₂ hne
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hpair : ({t₁, t₂} : Finset J).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
    obtain ⟨T, hsub, -, hTcard⟩ := Finset.exists_subsuperset_card_eq (n := k + 1 + 1)
      (Finset.subset_univ ({t₁, t₂} : Finset J)) (by omega)
      (by rw [Finset.card_univ, hcardJ]; omega)
    have hkeyT := hkey T hTcard
    have hsplit : T.biUnion S ⊆ (S t₁ ∪ S t₂) ∪ (T \ {t₁, t₂}).biUnion S := by
      intro i hi
      obtain ⟨t, htT, hit⟩ := Finset.mem_biUnion.mp hi
      by_cases hmem : t ∈ ({t₁, t₂} : Finset J)
      · rcases Finset.mem_insert.mp hmem with rfl | hone
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
        · rw [Finset.mem_singleton] at hone
          subst hone
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hit)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_sdiff.mpr ⟨htT, hmem⟩, hit⟩)
    have hrest : ((T \ {t₁, t₂}).biUnion S).card ≤ k * (2 * γ) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * γ) fun u _ => hScard u).trans ?_
      rw [smul_eq_mul]
      have hcard : (T \ {t₁, t₂}).card ≤ k := by
        have h0 : ({t₁, t₂} : Finset J) ∩ T = {t₁, t₂} := Finset.inter_eq_left.mpr hsub
        have h1 : (T \ ({t₁, t₂} : Finset J)).card = T.card - ({t₁, t₂} : Finset J).card := by
          rw [Finset.card_sdiff, h0]
        omega
      exact Nat.mul_le_mul_right _ hcard
    have hunion := Finset.card_union_add_card_inter (S t₁) (S t₂)
    have hle1 : (T.biUnion S).card ≤ (S t₁ ∪ S t₂).card + ((T \ {t₁, t₂}).biUnion S).card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hring : k * (2 * γ) + 2 * 2 * γ = 2 * γ * (k + 1 + 1) := by ring
    have h1 := hScard t₁
    have h2 := hScard t₂
    have hzero : (S t₁ ∩ S t₂).card = 0 := by omega
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hzero
  -- each support has exactly `2γ` elements
  have hSeq : ∀ t, (S t).card = 2 * γ := by
    intro t
    obtain ⟨T, hsub, -, hTcard⟩ := Finset.exists_subsuperset_card_eq (n := r + 1)
      (Finset.subset_univ ({t} : Finset J)) (by simp)
      (by rw [Finset.card_univ, hcardJ]; omega)
    have h1 := hkey T hTcard
    have h2 : (T.biUnion S).card ≤ ∑ u ∈ T, (S u).card := Finset.card_biUnion_le
    by_contra hlt
    have hlt' : (S t).card < 2 * γ := lt_of_le_of_ne (hScard t) hlt
    have h3 : ∑ u ∈ T, (S u).card < ∑ _u ∈ T, 2 * γ :=
      Finset.sum_lt_sum (fun u _ => hScard u)
        ⟨t, hsub (Finset.mem_singleton_self t), hlt'⟩
    rw [Finset.sum_const, hTcard, smul_eq_mul] at h3
    have hring : (r + 1) * (2 * γ) = 2 * γ * (r + 1) := by ring
    omega
  -- add them up
  have hbig : (Finset.univ.biUnion S).card = ∑ _t : J, 2 * γ := by
    rw [Finset.card_biUnion (fun x _ y _ hxy => hdisj x y hxy)]
    exact Finset.sum_congr rfl fun t _ => hSeq t
  rw [Finset.sum_const, Finset.card_univ, hcardJ, smul_eq_mul] at hbig
  have hle : (Finset.univ.biUnion S).card ≤ Fintype.card ι := by
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion S))
  have hring : 2 * r * (2 * γ) = 4 * γ * r := by ring
  omega

/-- **Dimensions at simultaneous equality.** Any ambiguity whose distances reach the two
upper endpoints needs at least `4γr` rows and `4dr` columns. -/
theorem dim_bounds (h : Amb r d γ L L' E E') (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    4 * γ * r ≤ Fintype.card ι ∧ 4 * d * r ≤ Fintype.card κ :=
  ⟨h.card_le hr hd hγ, h.transpose.card_le hr hγ hd⟩

end ThresholdCounting.RecoverConverse
