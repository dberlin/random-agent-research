module

public import RecoverConverseCore
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# Theorem 8, sharpness converse: the Reed–Solomon pair and its projector

The paper takes the `2r × r` Vandermonde matrix `V` of the powers zero through `r - 1` at
distinct rational points and forms `P = V (Vᵀ V)⁻¹ Vᵀ`, the orthogonal projector onto the
image of `V`. Here `codeS` is that image and `codeT` is its orthogonal complement, taken
as the kernel of `Vᵀ`; over `ℚ` the two are complementary because the standard bilinear
form is positive definite. `basePr` is the projector onto `codeS` along `codeT`, which is
the same matrix `P`: it is symmetric, has rank `r`, and both its row space and its column
space are `codeS`, while `basePr - 1` has rank `r` and both spaces equal to `codeT`.

Both spaces have minimum weight `r + 1` (`codeS_min`, `codeT_min`), with a word supported
on *any* prescribed `r + 1` positions (`exists_supp_eq` of the core file, applied in
`codeS_supp`, `codeT_supp`).
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable (r : ℕ)

/-- Distinct rational evaluation points. -/
def pts (a : Fin (2 * r)) : ℚ := (a : ℕ)

theorem pts_inj : Function.Injective (pts r) := by
  intro a b hab
  have : ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) := hab
  exact Fin.ext (Nat.cast_injective this)

/-- The `2r × r` Vandermonde matrix of the powers zero through `r - 1`. -/
def vdm : Matrix (Fin (2 * r)) (Fin r) ℚ := Matrix.of fun a k => (pts r a) ^ (k : ℕ)

/-- The image of the Vandermonde matrix: a `[2r, r, r+1]` Reed–Solomon code. -/
def codeS : Submodule ℚ (Fin (2 * r) → ℚ) := LinearMap.range (vdm r).mulVecLin

/-- Its orthogonal complement, as the kernel of the transpose. -/
def codeT : Submodule ℚ (Fin (2 * r) → ℚ) := LinearMap.ker (vdm r)ᵀ.mulVecLin

variable {r}

/-- Any `r` coordinates determine a word of `codeS`. -/
theorem vdm_eq_zero_of_vanish {σ : Fin r → Fin (2 * r)} (hσ : Function.Injective σ)
    {c : Fin r → ℚ} (h : ∀ i, (vdm r *ᵥ c) (σ i) = 0) : c = 0 := by
  refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (f := fun i => pts r (σ i)) ((pts_inj r).comp hσ) (fun j => ?_)
  have := h j
  simpa [Matrix.mulVec, dotProduct, vdm] using this

/-- Any `r` coordinates determine a word of `codeT`. -/
theorem codeT_eq_zero_of_support {σ : Fin r → Fin (2 * r)} (hσ : Function.Injective σ)
    {y : Fin (2 * r) → ℚ} (hy : y ∈ codeT r) (hsupp : ∀ a, (∀ i, a ≠ σ i) → y a = 0) :
    y = 0 := by
  classical
  have hker : ∀ k : Fin r, ∑ a : Fin (2 * r), y a * (pts r a) ^ (k : ℕ) = 0 := by
    intro k
    have h0 : ((vdm r)ᵀ *ᵥ y) k = 0 := congrFun (LinearMap.mem_ker.mp hy) k
    simpa [Matrix.mulVec, dotProduct, vdm, mul_comm] using h0
  have hrestrict : ∀ k : Fin r, ∑ i : Fin r, y (σ i) * (pts r (σ i)) ^ (k : ℕ) = 0 := by
    intro k
    have himg : ∑ a ∈ Finset.image σ Finset.univ, y a * (pts r a) ^ (k : ℕ)
        = ∑ i : Fin r, y (σ i) * (pts r (σ i)) ^ (k : ℕ) :=
      Finset.sum_image fun i _ j _ h => hσ h
    have hsub : ∑ a ∈ Finset.image σ Finset.univ, y a * (pts r a) ^ (k : ℕ)
        = ∑ a : Fin (2 * r), y a * (pts r a) ^ (k : ℕ) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hnr : ∀ i, a ≠ σ i := by
        intro i hai
        exact ha (hai ▸ Finset.mem_image_of_mem σ (Finset.mem_univ i))
      rw [hsupp a hnr, zero_mul]
    rw [← himg, hsub, hker k]
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun i => pts r (σ i)) ((pts_inj r).comp hσ) hrestrict
  funext a
  by_cases ha : ∀ i, a ≠ σ i
  · exact hsupp a ha
  · push Not at ha
    obtain ⟨i, rfl⟩ := ha
    exact congrFun hz i

/-- A vector of weight at most `r` vanishes on an `r`-element set. -/
theorem exists_inj_vanish {z : Fin (2 * r) → ℚ} (h : hammingNorm z ≤ r) :
    ∃ σ : Fin r → Fin (2 * r), Function.Injective σ ∧ ∀ i, z (σ i) = 0 := by
  classical
  set Z : Finset (Fin (2 * r)) := (supp z)ᶜ with hZ
  have hcard : r ≤ Z.card := by
    have h1 : (supp z).card = hammingNorm z := card_supp z
    have h2 : Z.card + (supp z).card = 2 * r := by
      rw [hZ, Finset.card_compl]
      have : Fintype.card (Fin (2 * r)) = 2 * r := Fintype.card_fin _
      omega
    omega
  obtain ⟨Z', hZ'sub, hZ'card⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨fun i => Z'.orderEmbOfFin hZ'card i, (Z'.orderEmbOfFin hZ'card).injective, fun i => ?_⟩
  have hmem : Z'.orderEmbOfFin hZ'card i ∈ Z' := Finset.orderEmbOfFin_mem _ _ _
  have : Z'.orderEmbOfFin hZ'card i ∈ Z := hZ'sub hmem
  rw [hZ, Finset.mem_compl, mem_supp, not_not] at this
  exact this

/-- A vector of weight at most `r` is supported inside an `r`-element set. -/
theorem exists_inj_support {z : Fin (2 * r) → ℚ} (h : hammingNorm z ≤ r) :
    ∃ σ : Fin r → Fin (2 * r), Function.Injective σ ∧ ∀ a, (∀ i, a ≠ σ i) → z a = 0 := by
  classical
  have hle : (supp z).card ≤ r := by rw [card_supp]; exact h
  have hr2 : r ≤ (Finset.univ : Finset (Fin (2 * r))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨Z', hsub, -, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ (supp z)) hle hr2
  refine ⟨fun i => Z'.orderEmbOfFin hcard i, (Z'.orderEmbOfFin hcard).injective, fun a ha => ?_⟩
  by_contra hz
  have hmemZ : a ∈ Z' := hsub (mem_supp.mpr hz)
  have hmem2 : a ∈ Set.range (Z'.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin Z' hcard]
    exact hmemZ
  obtain ⟨i, hi⟩ := hmem2
  exact ha i hi.symm

/-- Minimum weight of the Reed–Solomon code. -/
theorem codeS_min {z : Fin (2 * r) → ℚ} (hz : z ∈ codeS r) (h0 : z ≠ 0) : r < hammingNorm z := by
  by_contra hle
  push Not at hle
  obtain ⟨σ, hσ, hvan⟩ := exists_inj_vanish hle
  obtain ⟨c, rfl⟩ := hz
  have : c = 0 := vdm_eq_zero_of_vanish hσ (fun i => hvan i)
  exact h0 (by rw [this]; simp)

/-- Minimum weight of the dual code. -/
theorem codeT_min {z : Fin (2 * r) → ℚ} (hz : z ∈ codeT r) (h0 : z ≠ 0) : r < hammingNorm z := by
  by_contra hle
  push Not at hle
  obtain ⟨σ, hσ, hsupp⟩ := exists_inj_support hle
  exact h0 (codeT_eq_zero_of_support hσ hz hsupp)

theorem vdm_mulVecLin_inj : Function.Injective (vdm r).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  refine vdm_eq_zero_of_vanish (σ := fun i => Fin.castLE (by omega) i) ?_ (fun i => ?_)
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · rw [show (vdm r *ᵥ c) = (vdm r).mulVecLin c from rfl, hc]; rfl

theorem finrank_codeS : finrank ℚ (codeS r) = r := by
  rw [codeS, LinearMap.finrank_range_of_inj vdm_mulVecLin_inj]
  simp

theorem rank_vdm : (vdm r).rank = r := finrank_codeS

theorem finrank_codeT : finrank ℚ (codeT r) = r := by
  have hrn := (vdm r)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have h1 : finrank ℚ (LinearMap.range (vdm r)ᵀ.mulVecLin) = r := by
    have : (vdm r)ᵀ.rank = (vdm r).rank := Matrix.rank_transpose _
    rw [show finrank ℚ (LinearMap.range (vdm r)ᵀ.mulVecLin) = (vdm r)ᵀ.rank from rfl, this,
      rank_vdm]
  have h2 : finrank ℚ (Fin (2 * r) → ℚ) = 2 * r := by simp
  rw [codeT]
  omega

/-- The two codes are orthogonal for the standard form. -/
theorem codeS_dotProduct_codeT {z y : Fin (2 * r) → ℚ} (hz : z ∈ codeS r) (hy : y ∈ codeT r) :
    z ⬝ᵥ y = 0 := by
  obtain ⟨c, rfl⟩ := hz
  have h0 : (vdm r)ᵀ *ᵥ y = 0 := LinearMap.mem_ker.mp hy
  have key := Matrix.dotProduct_mulVec y (vdm r) c
  rw [← Matrix.mulVec_transpose, h0, zero_dotProduct] at key
  rw [dotProduct_comm]
  simpa using key

theorem codeS_codeT_isCompl : IsCompl (codeS r) (codeT r) := by
  have hdisj : Disjoint (codeS r) (codeT r) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    have := codeS_dotProduct_codeT hx hy
    exact dotProduct_self_eq_zero.mp this
  have hinf : codeS r ⊓ codeT r = ⊥ := by
    rwa [disjoint_iff] at hdisj
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (codeS r) (codeT r)
  rw [hinf, finrank_codeS, finrank_codeT] at hsum
  have htop : codeS r ⊔ codeT r = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h2 : finrank ℚ (Fin (2 * r) → ℚ) = 2 * r := by simp
    simp only [finrank_bot] at hsum
    omega
  exact ⟨hdisj, codisjoint_iff.mpr htop⟩

/-- The projector onto `codeS` along `codeT`: the matrix `P` of the paper. -/
noncomputable def projLin : (Fin (2 * r) → ℚ) →ₗ[ℚ] (Fin (2 * r) → ℚ) :=
  (codeS r).projection (codeT r) codeS_codeT_isCompl

/-- The complementary projector, up to sign: `projLin - id`. -/
theorem projLin_sub_id :
    projLin (r := r) - LinearMap.id = -((codeT r).projection (codeS r) codeS_codeT_isCompl.symm) := by
  have := Submodule.projection_add_projection_eq_id (p := codeS r) (q := codeT r)
    codeS_codeT_isCompl
  rw [projLin]
  rw [← this]
  abel

theorem range_projLin : LinearMap.range (projLin (r := r)) = codeS r :=
  Submodule.range_projection _

theorem range_projLin_sub_id :
    LinearMap.range (projLin (r := r) - LinearMap.id) = codeT r := by
  rw [projLin_sub_id, LinearMap.range_neg, Submodule.range_projection]

theorem projLin_mem (x : Fin (2 * r) → ℚ) : projLin (r := r) x ∈ codeS r :=
  Submodule.projection_apply_mem _ _

theorem sub_projLin_mem (x : Fin (2 * r) → ℚ) : x - projLin (r := r) x ∈ codeT r := by
  have h := Submodule.projection_add_projection_eq_self (p := codeS r) (q := codeT r)
    codeS_codeT_isCompl x
  have hx : x - projLin (r := r) x
      = (codeT r).projection (codeS r) codeS_codeT_isCompl.symm x := by
    rw [projLin]
    exact (eq_sub_of_add_eq' h).symm
  rw [hx]
  exact Submodule.projection_apply_mem _ _

theorem projLin_self_adjoint (x y : Fin (2 * r) → ℚ) :
    x ⬝ᵥ projLin (r := r) y = projLin (r := r) x ⬝ᵥ y := by
  have h1 : (x - projLin (r := r) x) ⬝ᵥ projLin (r := r) y = 0 := by
    rw [dotProduct_comm]
    exact codeS_dotProduct_codeT (projLin_mem y) (sub_projLin_mem x)
  have h2 : projLin (r := r) x ⬝ᵥ (y - projLin (r := r) y) = 0 :=
    codeS_dotProduct_codeT (projLin_mem x) (sub_projLin_mem y)
  rw [sub_dotProduct] at h1
  rw [dotProduct_sub] at h2
  have e1 : x ⬝ᵥ projLin (r := r) y = projLin (r := r) x ⬝ᵥ projLin (r := r) y := by
    linarith [h1]
  have e2 : projLin (r := r) x ⬝ᵥ y = projLin (r := r) x ⬝ᵥ projLin (r := r) y := by
    linarith [h2]
  rw [e1, e2]

/-- The projector as a matrix: the `P` of the paper. -/
noncomputable def basePr : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ :=
  LinearMap.toMatrix' (projLin (r := r))

theorem basePr_mulVecLin : (basePr (r := r)).mulVecLin = projLin (r := r) := by
  rw [basePr, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']

theorem basePr_sub_one_mulVecLin :
    (basePr (r := r) - 1).mulVecLin = projLin (r := r) - LinearMap.id := by
  have : ((basePr (r := r) - 1)).mulVecLin
      = (basePr (r := r)).mulVecLin - (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ).mulVecLin := by
    ext x i
    simp
  rw [this, basePr_mulVecLin, Matrix.mulVecLin_one]

theorem basePr_apply (i j : Fin (2 * r)) :
    basePr (r := r) i j = projLin (r := r) (Pi.single j 1) i := by
  rw [basePr, LinearMap.toMatrix'_apply]

theorem basePr_symm : (basePr (r := r))ᵀ = basePr (r := r) := by
  ext i j
  rw [Matrix.transpose_apply, basePr_apply, basePr_apply]
  have hi : projLin (r := r) (Pi.single i 1) j
      = (Pi.single j (1 : ℚ)) ⬝ᵥ projLin (r := r) (Pi.single i 1) := by
    rw [single_dotProduct]; ring
  have hj : projLin (r := r) (Pi.single j 1) i
      = (Pi.single i (1 : ℚ)) ⬝ᵥ projLin (r := r) (Pi.single j 1) := by
    rw [single_dotProduct]; ring
  rw [hi, hj, projLin_self_adjoint, dotProduct_comm]

theorem basePr_sub_one_symm : (basePr (r := r) - 1)ᵀ = basePr (r := r) - 1 := by
  rw [Matrix.transpose_sub, basePr_symm, Matrix.transpose_one]

/-! ### The four spaces -/

theorem colSpace_basePr : span ℚ (Set.range (basePr (r := r)).col) = codeS r := by
  rw [← Matrix.range_mulVecLin, basePr_mulVecLin, range_projLin]

theorem rowSpace_basePr : span ℚ (Set.range (basePr (r := r)).row) = codeS r := by
  have h : (basePr (r := r)).row = ((basePr (r := r))ᵀ).col := rfl
  rw [h, ← Matrix.range_mulVecLin, basePr_symm, basePr_mulVecLin, range_projLin]

theorem colSpace_basePr_sub_one :
    span ℚ (Set.range (basePr (r := r) - 1).col) = codeT r := by
  rw [← Matrix.range_mulVecLin, basePr_sub_one_mulVecLin, range_projLin_sub_id]

theorem rowSpace_basePr_sub_one :
    span ℚ (Set.range (basePr (r := r) - 1).row) = codeT r := by
  have h : (basePr (r := r) - 1).row = ((basePr (r := r) - 1)ᵀ).col := rfl
  rw [h, ← Matrix.range_mulVecLin, basePr_sub_one_symm, basePr_sub_one_mulVecLin,
    range_projLin_sub_id]

/-! ### Words of prescribed support -/

theorem codeS_supp {Y : Finset (Fin (2 * r))} (hY : Y.card = r + 1) :
    ∃ z ∈ codeS r, supp z = Y := by
  refine exists_supp_eq ?_ (fun z hz h0 => ?_)
  · rw [finrank_codeS, hY, Fintype.card_fin]
    omega
  · rw [hY]
    exact codeS_min hz h0
theorem codeT_supp {Y : Finset (Fin (2 * r))} (hY : Y.card = r + 1) :
    ∃ z ∈ codeT r, supp z = Y := by
  refine exists_supp_eq ?_ (fun z hz h0 => ?_)
  · rw [finrank_codeT, hY, Fintype.card_fin]
    omega
  · rw [hY]
    exact codeT_min hz h0

/-! ### Spans of a subset of the columns -/

theorem map_codeT_projLin : (codeT r).map (projLin (r := r)) = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨x, hx, rfl⟩
  have hker : x ∈ LinearMap.ker (projLin (r := r)) := by
    rw [projLin, Submodule.ker_projection]
    exact hx
  simpa using LinearMap.mem_ker.mp hker

theorem map_codeS_projLin_sub : (codeS r).map (projLin (r := r) - LinearMap.id) = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨x, hx, rfl⟩
  have hker : x ∈ LinearMap.ker (projLin (r := r) - LinearMap.id) := by
    rw [projLin_sub_id, LinearMap.ker_neg, Submodule.ker_projection]
    exact hx
  simpa using LinearMap.mem_ker.mp hker

private theorem span_col_of_mulVecLin (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ)
    (Q : Finset (Fin (2 * r))) :
    span ℚ (A.col '' ↑Q) = (coordSpan Q).map A.mulVecLin := by
  have himg : A.col '' (↑Q : Set (Fin (2 * r)))
      = A.mulVecLin '' ((fun b => (Pi.single b (1 : ℚ) : Fin (2 * r) → ℚ)) '' ↑Q) := by
    rw [Set.image_image]
    refine Set.image_congr fun b _ => ?_
    simp
  rw [himg, Submodule.span_image, coordSpan_eq_span_image]

/-- The surviving columns still span the whole code. -/
theorem span_col_basePr {Q : Finset (Fin (2 * r))} (hQ : r + 1 ≤ Q.card + 1) :
    span ℚ ((basePr (r := r)).col '' ↑Q) = codeS r := by
  rw [span_col_of_mulVecLin, basePr_mulVecLin]
  have htop : coordSpan Q ⊔ codeT r = ⊤ :=
    coordSpan_sup_eq_top (q := r + 1) (by omega) (fun Y hY => codeT_supp hY) hQ
  calc (coordSpan Q).map (projLin (r := r))
      = (coordSpan Q ⊔ codeT r).map (projLin (r := r)) := by
        rw [Submodule.map_sup, map_codeT_projLin, sup_bot_eq]
    _ = (⊤ : Submodule ℚ (Fin (2 * r) → ℚ)).map (projLin (r := r)) := by rw [htop]
    _ = codeS r := by rw [Submodule.map_top, range_projLin]

theorem span_row_basePr {Q : Finset (Fin (2 * r))} (hQ : r + 1 ≤ Q.card + 1) :
    span ℚ ((basePr (r := r)).row '' ↑Q) = codeS r := by
  have h : (basePr (r := r)).row = (basePr (r := r)).col := by
    rw [Matrix.col, basePr_symm]
    rfl
  rw [h, span_col_basePr hQ]

theorem span_col_basePr_sub_one {Q : Finset (Fin (2 * r))} (hQ : r + 1 ≤ Q.card + 1) :
    span ℚ ((basePr (r := r) - 1).col '' ↑Q) = codeT r := by
  rw [span_col_of_mulVecLin, basePr_sub_one_mulVecLin]
  have htop : coordSpan Q ⊔ codeS r = ⊤ :=
    coordSpan_sup_eq_top (q := r + 1) (by omega) (fun Y hY => codeS_supp hY) hQ
  calc (coordSpan Q).map (projLin (r := r) - LinearMap.id)
      = (coordSpan Q ⊔ codeS r).map (projLin (r := r) - LinearMap.id) := by
        rw [Submodule.map_sup, map_codeS_projLin_sub, sup_bot_eq]
    _ = (⊤ : Submodule ℚ (Fin (2 * r) → ℚ)).map (projLin (r := r) - LinearMap.id) := by rw [htop]
    _ = codeT r := by rw [Submodule.map_top, range_projLin_sub_id]

theorem span_row_basePr_sub_one {Q : Finset (Fin (2 * r))} (hQ : r + 1 ≤ Q.card + 1) :
    span ℚ ((basePr (r := r) - 1).row '' ↑Q) = codeT r := by
  have h : (basePr (r := r) - 1).row = (basePr (r := r) - 1).col := by
    rw [Matrix.col, basePr_sub_one_symm]
    rfl
  rw [h, span_col_basePr_sub_one hQ]

end ThresholdCounting.RecoverConverse
