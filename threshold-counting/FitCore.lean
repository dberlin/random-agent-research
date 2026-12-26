module
public import ImplicitRecovery

/-!
# The two fits in implicit recovery

The greedy scan uses only the observed matrix and the column error budget.
We characterize its residual tests and prove the good-predictor hypothesis of
both fitting searches, counting observation indices even for repeated rows.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
noncomputable section
open Finset Matrix Module Submodule
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The check made on all observations, not just a sampled subsystem. -/
def Pass (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ) (x : τ → ℚ) : Prop :=
  hammingNorm (M *ᵥ x - f) ≤ u

/-- The normal can be real even though the observations and fit are rational. -/
def GoodOutside (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ) (x : τ → ℚ) : Prop :=
  ∀ z : τ → ℝ, z ≠ 0 → u < (univ.filter fun i =>
    (M *ᵥ x) i = f i ∧ (∑ k, (M i k : ℝ) * z k) ≠ 0).card

/-- A residual check recognizes exactly the clean equations, and every
solution meets the hypothesis for finding a fit. -/
structure FitGuarantee (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ)
    (A : Matrix ι τ ℚ) (b : ι → ℚ) : Prop where
  correct (x : τ → ℚ) : Pass M f u x ↔ A *ᵥ x = b
  outside (x : τ → ℚ) : A *ᵥ x = b → GoodOutside M f u x

omit [Fintype ι] in
/-- Take one rational coordinate of a real normal. This preserves every
vanishing rational dot product, and the coordinate can be chosen nonzero. -/
private theorem rational_normal (M : Matrix ι τ ℚ) {z : τ → ℝ} (hz : z ≠ 0) :
    ∃ y : τ → ℚ, y ≠ 0 ∧ ∀ i, (M *ᵥ y) i ≠ 0 → (∑ k, (M i k : ℝ) * z k) ≠ 0 := by
  let e := Basis.ofVectorSpace ℚ ℝ
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  obtain ⟨a, ha⟩ := not_forall.mp (mt e.ext_elem hk)
  let φ := e.coord a
  refine ⟨φ ∘ z, fun h => ha ?_, ?_⟩
  · change φ (z k) = φ 0
    rw [map_zero]
    exact congrFun h k
  intro i hi he
  have h := congrArg φ he
  rw [map_sum, map_zero] at h
  apply hi
  change ∑ j, M i j * φ (z j) = 0
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

/-- Deleting at most `u` contaminated observations leaves more than `u`
clean witnesses to every nonzero word of the clean space. -/
theorem fit_on_clean_rows {M A : Matrix ι τ ℚ} {f b : ι → ℚ} {u : ℕ}
    {U : Submodule ℚ (ι → ℚ)} (hd : DistanceAbove U (2 * u))
    (hinj : Function.Injective A.mulVec) (hrange : A.mulVecLin.range ≤ U) (hb : b ∈ U)
    (I : Finset ι) (hI : I.card ≤ u) (hM : ∀ i ∉ I, M i = A i) (hf : ∀ i ∉ I, f i = b i) :
    FitGuarantee M f u A b := by
  have hclean (x : τ → ℚ) (i : ι) (hi : i ∉ I) : (M *ᵥ x) i = (A *ᵥ x) i := by
    change M i ⬝ᵥ x = A i ⬝ᵥ x
    rw [hM i hi]
  constructor
  · intro x
    constructor
    · intro hx
      by_contra hn
      have hlarge := hd _ (U.sub_mem (hrange (A.mulVecLin.mem_range_self x)) hb)
        (sub_ne_zero.mpr hn)
      let D := univ.filter fun i => (M *ᵥ x - f) i ≠ 0
      have hsub : univ.filter (fun i => (A *ᵥ x - b) i ≠ 0) ⊆ I ∪ D := by
        intro i hi
        by_cases h : i ∈ I
        · exact mem_union_left _ h
        apply mem_union_right
        apply mem_filter.mpr
        rw [Pi.sub_apply, hclean x i h, hf i h]
        exact mem_filter.mp hi
      have hsmall : hammingNorm (A *ᵥ x - b) ≤ u + u :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hI hx))
      exact hlarge.not_ge (by rw [two_mul]; exact hsmall)
    · intro hx
      refine le_trans (card_le_card ?_) hI
      intro i hi
      by_contra hn
      apply (mem_filter.mp hi).2
      rw [Pi.sub_apply, hclean x i hn, hx, hf i hn, sub_self]
  · intro x hx z hz
    obtain ⟨y, hy, hyz⟩ := rational_normal M hz
    have hne : A *ᵥ y ≠ 0 := fun h => hy (hinj (h.trans A.mulVec_zero.symm))
    have hlarge := hd (A *ᵥ y) (hrange (A.mulVecLin.mem_range_self y)) hne
    let G := univ.filter fun i => (M *ᵥ x) i = f i ∧ (∑ k, (M i k : ℝ) * z k) ≠ 0
    have hsub : univ.filter (fun i => (A *ᵥ y) i ≠ 0) ⊆ I ∪ G := by
      intro i hi
      by_cases h : i ∈ I
      · exact mem_union_left _ h
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_, hyz i ?_⟩)
      · rw [hclean x i h, hx, hf i h]
      · rw [hclean y i h]
        exact (mem_filter.mp hi).2
    have hbound : hammingNorm (A *ᵥ y) ≤ I.card + G.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    change u < G.card
    omega

/-- Retain column indices, not distinct column values. -/
def columns (W : Matrix ι κ ℚ) (J : Finset κ) : Matrix ι J ℚ := W.submatrix id Subtype.val

variable {L E W : Matrix ι κ ℚ} {γ d : ℕ} {J : Finset κ}

omit [Fintype ι] [Fintype κ] in
private theorem columns_range (L : Matrix ι κ ℚ) (J : Finset κ) :
    (columns L J).mulVecLin.range = span ℚ (L.col '' (J : Set κ)) := by
  rw [range_mulVecLin, ← Set.range_domRestrict]
  rfl

omit [Fintype ι] [Fintype κ] in
private theorem independent_card (hi : LinearIndepOn ℚ L.col (J : Set κ)) :
    finrank ℚ (span ℚ (L.col '' (J : Set κ))) = J.card := by
  rw [← columns_range, range_mulVecLin]
  exact (finrank_span_eq_card (show LinearIndependent ℚ (columns L J).col from hi)).trans
    (Fintype.card_coe J)

/-- Every independent state respects the true rank cap. -/
theorem independent_card_le_rank (hi : LinearIndepOn ℚ L.col (J : Set κ)) : J.card ≤ L.rank := by
  rw [← independent_card hi, L.rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (span_mono (Set.image_subset_range _ _))

/-- The first fit. The exceptional set is the actual union of the error
supports in `J` and `j`; there is no assumption about their overlap. -/
theorem column_fit (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    (hi : LinearIndepOn ℚ L.col (J : Set κ)) (j : κ) :
    FitGuarantee (columns W J) (W.col j) (γ * (J.card + 1)) (columns L J) (L.col j) := by
  let S (k : κ) := univ.filter fun i => E i k ≠ 0
  let I := (insert j J).biUnion S
  have hI : I.card ≤ γ * (J.card + 1) := by
    rw [mul_comm]
    exact card_biUnion_le.trans ((sum_le_card_nsmul _ (fun k => (S k).card) γ
      (fun k _ => he k)).trans (Nat.mul_le_mul_right γ (card_insert_le j J)))
  have clean (i : ι) (h : i ∉ I) (k : κ) (hk : k ∈ insert j J) : W i k = L i k := by
    have hz : E i k = 0 := by
      by_contra hn
      exact h (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
    rw [hW, Matrix.add_apply, hz, add_zero]
  have hle : 2 * (γ * (J.card + 1)) ≤ 2 * γ * (L.rank + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (independent_card_le_rank hi) 1)
  refine fit_on_clean_rows (U := span ℚ (Set.range L.col))
    (fun x hx hn => lt_of_le_of_lt hle (hd x hx hn)) (mulVec_injective_iff.mpr hi)
    ?_ (subset_span (Set.mem_range_self j)) I hI ?_ ?_
  · rw [columns_range]
    exact span_mono (Set.image_subset_range _ _)
  · intro i h
    funext k
    exact clean i h k (mem_insert_of_mem k.property)
  · exact fun i h => clean i h j (mem_insert_self _ _)

/-- Rejection is precisely independence from the current columns. -/
theorem column_pass_iff_span (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    (hi : LinearIndepOn ℚ L.col (J : Set κ)) (j : κ) :
    (∃ x, Pass (columns W J) (W.col j) (γ * (J.card + 1)) x) ↔
      L.col j ∈ span ℚ (L.col '' (J : Set κ)) := by
  rw [← columns_range]
  exact exists_congr (column_fit hW he hd hi j).correct

/-- Process the listed observations from right to left. Only `W` and `γ`
enter the test; neither the rank nor a clean column is supplied. -/
def greedy (W : Matrix ι κ ℚ) (γ : ℕ) : List κ → Finset κ
  | [] => ∅
  | j :: js =>
    let J := greedy W γ js
    if ∃ x, Pass (columns W J) (W.col j) (γ * (J.card + 1)) x then J else insert j J

/-- Scan invariant, also valid for a partial scan or repeated indices. -/
theorem greedy_independent (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1))) (js : List κ) :
    LinearIndepOn ℚ L.col (greedy W γ js : Set κ) ∧
    ∀ j ∈ js, L.col j ∈ span ℚ (L.col '' (greedy W γ js : Set κ)) := by
  induction js with
  | nil => simp [greedy, linearIndepOn_empty]
  | cons j js ih =>
    rw [greedy, column_pass_iff_span hW he hd ih.1]
    split
    · next hj =>
      refine ⟨ih.1, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hj
      · exact ih.2 k hk
    · next hj =>
      rw [coe_insert]
      refine ⟨ih.1.insert hj, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact subset_span (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      · exact span_mono (Set.image_mono (Set.subset_insert _ _)) (ih.2 k hk)

/-- All columns can be fit on the final state, which has size exactly the rank. -/
theorem greedy_basis (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    (js : List κ) (hall : ∀ j, j ∈ js) :
    let K := greedy W γ js
    LinearIndepOn ℚ L.col (K : Set κ) ∧ K.card = L.rank ∧
    ∀ j, ∃ x, Pass (columns W K) (W.col j) (γ * (K.card + 1)) x := by
  obtain ⟨hi, hs⟩ := greedy_independent hW he hd js
  refine ⟨hi, ?_, fun j => (column_pass_iff_span hW he hd hi j).mpr (hs j (hall j))⟩
  have hspan : span ℚ (L.col '' (greedy W γ js : Set κ)) = span ℚ (Set.range L.col) := by
    refine le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact hs j (hall j)
  rw [← independent_card hi, hspan, L.rank_eq_finrank_span_cols]

/-- The observable checks on the candidate coordinate matrix. -/
def PassingCoordinates (W : Matrix ι κ ℚ) (γ : ℕ) (J : Finset κ) (B : Matrix J κ ℚ) : Prop :=
  ∀ j, Pass (columns W J) (W.col j) (γ * (J.card + 1)) (B.col j)

/-- Any matrix of accepted fits gives the exact factorization, the identity
on the selected columns, and the true row space. -/
theorem passing_coordinates (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    (hi : LinearIndepOn ℚ L.col (J : Set κ)) {B : Matrix J κ ℚ}
    (hp : PassingCoordinates W γ J B) :
    L = columns L J * B ∧ (∀ j : J, B.col j = Pi.single j 1) ∧
    span ℚ (Set.range B.row) = span ℚ (Set.range L.row) := by
  have hc (j : κ) := ((column_fit hW he hd hi j).correct _).mp (hp j)
  have hfact : L = columns L J * B := by
    ext i j
    exact (congrFun (hc j) i).symm
  refine ⟨hfact, ?_, ?_⟩
  · intro j
    apply (mulVec_injective_iff.mpr (show LinearIndependent ℚ (columns L J).col from hi))
    rw [hc, mulVec_single_one]
    rfl
  · have hle : span ℚ (Set.range L.row) ≤ span ℚ (Set.range B.row) := by
      rw [← col_transpose B, ← range_mulVecLin]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(columns L J).row i, ?_⟩
      rw [mulVecLin_apply, mulVec_transpose]
      exact congrArg (fun A : Matrix ι κ ℚ => A.row i) hfact.symm
    symm
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← col_transpose B, ← col_transpose L, ← rank_eq_finrank_span_cols,
      ← rank_eq_finrank_span_cols, rank_transpose, rank_transpose]
    exact B.rank_le_card_height.trans ((Fintype.card_coe J).le.trans (independent_card_le_rank hi))

omit [Fintype ι] in
/-- The second fit uses the computed coordinates as predictors. In particular
the right hand side is the noisy row, not its unknown clean counterpart. -/
theorem row_fit (hW : W = L + E) (he : ∀ i, hammingNorm (E.row i) ≤ d)
    (hd : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    {B : Matrix J κ ℚ} (hu : ∀ j : J, B.col j = Pi.single j 1)
    (hs : span ℚ (Set.range B.row) = span ℚ (Set.range L.row)) (i : ι) :
    FitGuarantee Bᵀ (W.row i) d Bᵀ (L.row i) ∧ ∃ x, Pass Bᵀ (W.row i) d x := by
  have hr : Bᵀ.mulVecLin.range = span ℚ (Set.range L.row) := by
    rw [range_mulVecLin, col_transpose, hs]
  have hinj : Function.Injective Bᵀ.mulVec := by
    intro x y h
    funext j
    have hj := congrFun h j.val
    change B.col j.val ⬝ᵥ x = B.col j.val ⬝ᵥ y at hj
    simpa only [hu j, single_dotProduct, one_mul] using hj
  have hb : L.row i ∈ span ℚ (Set.range L.row) := subset_span (Set.mem_range_self i)
  have hg : FitGuarantee Bᵀ (W.row i) d Bᵀ (L.row i) := by
    refine fit_on_clean_rows hd hinj hr.le hb (univ.filter fun j => E i j ≠ 0) (he i)
      (fun _ _ => rfl) ?_
    intro j hj
    have hz : E i j = 0 := by simpa using hj
    change W i j = L i j
    rw [hW, Matrix.add_apply, hz, add_zero]
  rw [← hr] at hb
  obtain ⟨x, hx⟩ := hb
  exact ⟨hg, x, (hg.correct x).mpr hx⟩

/-- At the true cap, the greedy state admits a full matrix of passing fits.
For *any* such output, all row searches meet the fitting guarantee and
succeed. Assembling any passing rows recovers both matrices exactly. -/
theorem two_stage_fitting (hW : W = L + E) (her : ∀ i, hammingNorm (E.row i) ≤ d)
    (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    (js : List κ) (hall : ∀ j, j ∈ js) :
    let K := greedy W γ js
    K.card = L.rank ∧ (∃ B, PassingCoordinates W γ K B) ∧
    ∀ B, PassingCoordinates W γ K B →
      (∀ i, FitGuarantee Bᵀ (W.row i) d Bᵀ (L.row i) ∧ ∃ x, Pass Bᵀ (W.row i) d x) ∧
      ∀ X : Matrix ι K ℚ, (∀ i, Pass Bᵀ (W.row i) d (X.row i)) →
        X * B = L ∧ W - X * B = E := by
  obtain ⟨hi, hc, hp⟩ := greedy_basis hW hec hcol js hall
  refine ⟨hc, ?_, ?_⟩
  · choose x hx using hp
    exact ⟨Matrix.of fun k j => x j k, hx⟩
  intro B hB
  obtain ⟨_, hu, hs⟩ := passing_coordinates hW hec hcol hi hB
  have good := row_fit hW her hrow hu hs
  refine ⟨good, ?_⟩
  intro X hX
  have h : X * B = L := by
    ext i j
    have heq := ((good i).1.correct _).mp (hX i)
    rw [mulVec_transpose] at heq
    exact congrFun heq j
  exact ⟨h, by rw [h, hW, add_sub_cancel_left]⟩

end
end ThresholdCounting.ImplicitRecovery
