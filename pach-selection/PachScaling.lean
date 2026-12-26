module

public import Mathlib

/-! Joint rescaling of the rows and sampling laws in Theorem 2′, §4.1. -/

@[expose] public section

open Matrix Finset

namespace PachSelection

variable {ι : Type*} [Fintype ι]

/-- The row normalizers cancel separately for every transversal, including
singular transversals and zero-probability choices. -/
theorem weightedDet_rescale [DecidableEq ι] (D L : Matrix ι ι ℝ) (q a t : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    (∏ i, q i * a i / t i) * (diagonal (fun i => (√(a i))⁻¹) * D * L).det ^ 2 =
      L.det ^ 2 / (∏ i, t i) * ((∏ i, q i) * D.det ^ 2) := by
  have hd : (∏ i, (√(a i))⁻¹) ^ 2 = (∏ i, a i)⁻¹ := by
    rw [← prod_pow, ← prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [inv_pow, Real.sq_sqrt (ha i).le]
  have hn : (∏ i, a i) ≠ 0 := (prod_pos fun i _ => ha i).ne'
  rw [prod_div_distrib, prod_mul_distrib, det_mul, det_mul, det_diagonal,
    mul_pow, mul_pow, hd]
  calc
    _ = L.det ^ 2 / (∏ i, t i) * ((∏ i, q i) * D.det ^ 2) *
        ((∏ i, a i) * (∏ i, a i)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]

/-- The factor `x P xᵀ` used to reweight a row. -/
noncomputable def frameFactor (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

/-- Right multiplication followed by radial normalization in Euclidean norm. -/
noncomputable def frameRow (L : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (√((x ᵥ* L) ⬝ᵥ (x ᵥ* L)))⁻¹ • (x ᵥ* L)

variable {P L : Matrix ι ι ℝ} {x : ι → ℝ}

theorem frameFactor_eq (hL : L * Lᵀ = P) (x : ι → ℝ) :
    frameFactor P x = (x ᵥ* L) ⬝ᵥ (x ᵥ* L) := by
  rw [frameFactor, ← hL, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]

theorem frameFactor_pos (hP : P.PosDef) (hx : x ≠ 0) : 0 < frameFactor P x := by
  simpa only [frameFactor, star_trivial] using hP.dotProduct_mulVec_pos hx

theorem frameRow_unit (hP : P.PosDef) (hL : L * Lᵀ = P) (hx : x ≠ 0) :
    frameRow L x ⬝ᵥ frameRow L x = 1 := by
  have ha := frameFactor_pos hP hx
  rw [frameRow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← frameFactor_eq hL, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']

theorem frameRow_norm (hP : P.PosDef) (hL : L * Lᵀ = P) (hx : x ≠ 0) :
    ‖WithLp.toLp 2 (frameRow L x)‖ = 1 := by
  have h : ‖WithLp.toLp 2 (frameRow L x)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, sq, WithLp.ofLp_toLp] using frameRow_unit hP hL hx
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

section Color

variable {κ : Type*} [Fintype κ] {q : κ → ℝ} {X : κ → ι → ℝ}

/-- Second moment of a single color, with indices kept distinct. -/
noncomputable def frameMoment (q : κ → ℝ) (X : κ → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ j, q j • vecMulVec (X j) (X j)

noncomputable def frameMass (P : Matrix ι ι ℝ) (q : κ → ℝ) (X : κ → ι → ℝ) : ℝ :=
  ∑ j, q j * frameFactor P (X j)

noncomputable def frameLaw (P : Matrix ι ι ℝ) (q : κ → ℝ) (X : κ → ι → ℝ) (j : κ) : ℝ :=
  q j * frameFactor P (X j) / frameMass P q X

omit [Fintype ι] in
theorem frameMoment_psd (hq : ∀ j, 0 ≤ q j) (X : κ → ι → ℝ) :
    (frameMoment q X).PosSemidef := by
  apply posSemidef_sum
  intro j _
  simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (X j)).smul (hq j)

theorem frameMoment_trace (hs : ∑ j, q j = 1) (hX : ∀ j, X j ⬝ᵥ X j = 1) :
    (frameMoment q X).trace = 1 := by
  simp only [frameMoment, trace_sum, trace_smul, trace_vecMulVec, hX, smul_eq_mul, mul_one, hs]

/-- The expectation defining `t` is precisely the trace used for isotropy. -/
theorem frameMass_eq_trace (P : Matrix ι ι ℝ) (q : κ → ℝ) (X : κ → ι → ℝ) :
    frameMass P q X = (frameMoment q X * P).trace := by
  rw [frameMoment, Finset.sum_mul, trace_sum]
  exact sum_congr rfl fun j _ => by
    rw [Matrix.smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul,
      frameFactor, dotProduct_mulVec, dotProduct_comm]

theorem frameMass_pos (hP : P.PosDef) (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (hX : ∀ j, X j ≠ 0) : 0 < frameMass P q X := by
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero (hs ▸ one_ne_zero : ∑ j, q j ≠ 0)
  exact sum_pos' (fun k _ => mul_nonneg (hq k) (frameFactor_pos hP (hX k)).le)
    ⟨j, hj, mul_pos ((hq j).lt_of_ne hn.symm) (frameFactor_pos hP (hX j))⟩

/-- The change of law preserves the probability simplex, even on its boundary. -/
theorem frameLaw_probability (hP : P.PosDef) (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (hX : ∀ j, X j ≠ 0) :
    (∀ j, 0 ≤ frameLaw P q X j) ∧ ∑ j, frameLaw P q X j = 1 := by
  have ht := frameMass_pos hP hq hs hX
  refine ⟨fun j => div_nonneg (mul_nonneg (hq j) (frameFactor_pos hP (hX j)).le) ht.le, ?_⟩
  unfold frameLaw
  rw [← Finset.sum_div]
  exact div_self ht.ne'

end Color

variable {κ : ι → Type*}

/-- Normalize every row by the same right action. -/
noncomputable def frameAction (L : Matrix ι ι ℝ) (X : ∀ i, κ i → ι → ℝ) :
    ∀ i, κ i → ι → ℝ := fun i j => frameRow L (X i j)

private theorem frameRow_comp (T L : Matrix ι ι ℝ) (x : ι → ℝ) :
    frameRow L (frameRow T x) = frameRow (T * L) x := by
  by_cases hz : x ᵥ* T = 0
  · simp [frameRow, ← vecMul_vecMul, hz]
  have hp : 0 < (x ᵥ* T) ⬝ᵥ (x ᵥ* T) :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun he => hz (dotProduct_self_eq_zero.mp he.symm))
  have hr := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  unfold frameRow
  rw [smul_vecMul, vecMul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
    smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

variable [DecidableEq ι]

/-- Realized normalized configurations before taking the compact closure. -/
def frameOrbit (V : ∀ i, κ i → ι → ℝ) : Set (∀ i, κ i → ι → ℝ) :=
  {Y | ∃ T : Matrix ι ι ℝ, IsUnit T ∧ Y = frameAction T V}

/-- Feasibility persists at a limit of realizable configurations: normalization
is continuous at the given rows and the two right actions compose. -/
theorem frameAction_mem_closure {V X : ∀ i, κ i → ι → ℝ}
    (hmem : X ∈ closure (frameOrbit V)) (hX : ∀ i j, X i j ≠ 0)
    (hP : P.PosDef) (hL : L * Lᵀ = P) (hu : IsUnit L) :
    frameAction L X ∈ closure (frameOrbit V) := by
  have hc : ContinuousAt (frameAction L) X := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hv : Continuous (fun Y : ∀ i, κ i → ι → ℝ => Y i j ᵥ* L) := by
      simp only [vecMul_eq_sum]
      fun_prop
    have hp := frameFactor_pos hP (hX i j)
    rw [frameFactor_eq hL] at hp
    exact ((hv.dotProduct hv).sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hp).ne').smul
      hv.continuousAt
  have := mem_closure_iff_nhdsWithin_neBot.mp hmem
  apply mem_closure_of_tendsto (hc.continuousWithinAt (s := frameOrbit V))
  filter_upwards [self_mem_nhdsWithin] with Y hY
  obtain ⟨T, hT, rfl⟩ := hY
  exact ⟨T * L, hT.mul hu, funext fun i => funext fun j => frameRow_comp T L (V i j)⟩

/-- The determinant weight of a transversal of heterogeneous color classes. -/
noncomputable def frameWeight (q : ∀ i, κ i → ℝ) (X : ∀ i, κ i → ι → ℝ)
    (J : ∀ i, κ i) : ℝ :=
  (∏ i, q i (J i)) * (Matrix.of fun i => X i (J i)).det ^ 2

variable [∀ i, Fintype (κ i)] {q : ∀ i, κ i → ℝ} {X : ∀ i, κ i → ι → ℝ}

/-- A single positive determinant weight supplies a spanning set of rows in
positive-mass supports, so the sum of all color moments is positive definite. -/
theorem frameMoment_sum_posDef (hq : ∀ i j, 0 ≤ q i j) {J : ∀ i, κ i}
    (hw : 0 < frameWeight q X J) : (∑ i, frameMoment (q i) (X i)).PosDef := by
  let D : Matrix ι ι ℝ := Matrix.of fun i => X i (J i)
  have hd : D.det ≠ 0 := by
    intro he
    apply hw.ne'
    change (∏ i, q i (J i)) * D.det ^ 2 = 0
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hj (i : ι) : 0 < q i (J i) := by
    refine (hq i _).lt_of_ne fun he => hw.ne' ?_
    rw [frameWeight, prod_eq_zero (mem_univ i) he.symm, zero_mul]
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨(posSemidef_sum _ fun i _ => frameMoment_psd (hq i) (X i)).isHermitian, ?_⟩
  intro v hv
  have hn : D *ᵥ v ≠ 0 := fun h => hv (mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hd)) (h.trans (mulVec_zero D).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change X i (J i) ⬝ᵥ v ≠ 0 at hi
  rw [sum_mulVec, dotProduct_sum]
  refine sum_pos' (fun l _ => (frameMoment_psd (hq l) (X l)).dotProduct_mulVec_nonneg v)
    ⟨i, mem_univ _, ?_⟩
  rw [frameMoment, sum_mulVec, dotProduct_sum, star_trivial]
  have term (j : κ i) : v ⬝ᵥ ((q i j • vecMulVec (X i j) (X i j)) *ᵥ v) =
      q i j * (X i j ⬝ᵥ v) ^ 2 := by
    rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_vecMulVec,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm v, sq]
  simp_rw [term]
  exact sum_pos' (fun j _ => mul_nonneg (hq i j) (sq_nonneg _))
    ⟨J i, mem_univ _, mul_pos (hj i) (sq_pos_of_ne_zero hi)⟩

/-- Actual row and law transforms give the same multiplier for every choice of indices. -/
theorem frameWeight_rescale (q : ∀ i, κ i → ℝ) (hX : ∀ i j, X i j ≠ 0)
    (hP : P.PosDef) (hL : L * Lᵀ = P) (J : ∀ i, κ i) :
    frameWeight (fun i => frameLaw P (q i) (X i)) (frameAction L X) J =
      L.det ^ 2 / (∏ i, frameMass P (q i) (X i)) * frameWeight q X J := by
  let D : Matrix ι ι ℝ := Matrix.of fun i => X i (J i)
  let a := fun i => frameFactor P (X i (J i))
  have he : (Matrix.of fun i => frameAction L X i (J i)) =
      diagonal (fun i => (√(a i))⁻¹) * D * L := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [diagonal_mul, of_apply, frameAction, frameRow, Pi.smul_apply, smul_eq_mul]
    dsimp only [a]
    rw [frameFactor_eq hL]
    rfl
  rw [frameWeight, he]
  exact weightedDet_rescale D L (fun i => q i (J i)) a (fun i => frameMass P (q i) (X i))
    (fun i => frameFactor_pos hP (hX i (J i)))

/-- The multiplier in the inverse-moment frame, expressed entirely in terms
of the original moments. No choice of symmetric square root is needed. -/
theorem frameWeight_inverse (q : ∀ i, κ i → ℝ) (hX : ∀ i j, X i j ≠ 0)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hL : L * Lᵀ = S⁻¹) (J : ∀ i, κ i) :
    frameWeight (fun i => frameLaw S⁻¹ (q i) (X i)) (frameAction L X) J =
      S.det⁻¹ / (∏ i, (frameMoment (q i) (X i) * S⁻¹).trace) * frameWeight q X J := by
  have hd := congrArg Matrix.det hL
  rw [det_mul, det_transpose, ← sq, det_nonsing_inv, Ring.inverse_eq_inv] at hd
  rw [frameWeight_rescale q hX hS.inv hL, hd]
  simp_rw [frameMass_eq_trace]

open scoped MatrixOrder in
/-- Invertible right factors exist for every positive definite inverse moment. -/
theorem exists_inverse_frame {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ L : Matrix ι ι ℝ, IsUnit L ∧ L * Lᵀ = S⁻¹ := by
  obtain ⟨B, hu, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hS.inv.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at he
  exact ⟨Bᵀ, (isUnit_transpose B).2 hu, by rw [transpose_transpose, ← he]⟩

/-- A feasible inverse-moment competitor with its common positive multiplier.
Only one positive-weight transversal is required, not full support of the laws. -/
theorem exists_frame_normalization {V : ∀ i, κ i → ι → ℝ}
    (hmem : X ∈ closure (frameOrbit V)) (hX : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i, ∑ j, q i j = 1)
    {J : ∀ i, κ i} (hw : 0 < frameWeight q X J) :
    let A := fun i => frameMoment (q i) (X i)
    let S := ∑ i, A i
    let c := S.det⁻¹ / ∏ i, (A i * S⁻¹).trace
    S.PosDef ∧ 0 < c ∧ ∃ L : Matrix ι ι ℝ,
      IsUnit L ∧ L * Lᵀ = S⁻¹ ∧ frameAction L X ∈ closure (frameOrbit V) ∧
      (∀ i j, frameAction L X i j ⬝ᵥ frameAction L X i j = 1) ∧
      (∀ i, (∀ j, 0 ≤ frameLaw S⁻¹ (q i) (X i) j) ∧
        ∑ j, frameLaw S⁻¹ (q i) (X i) j = 1) ∧
      ∀ K, frameWeight (fun i => frameLaw S⁻¹ (q i) (X i)) (frameAction L X) K =
        c * frameWeight q X K := by
  intro A S c
  have hS : S.PosDef := frameMoment_sum_posDef hq hw
  have hn (i : ι) (j : κ i) : X i j ≠ 0 := by
    intro he
    simpa [he] using hX i j
  obtain ⟨L, hu, hL⟩ := exists_inverse_frame hS
  refine ⟨hS, div_pos (inv_pos.mpr hS.det_pos) (prod_pos fun i _ => ?_), L, hu, hL,
    frameAction_mem_closure hmem hn hS.inv hL hu,
    fun i j => frameRow_unit hS.inv hL (hn i j),
    fun i => frameLaw_probability hS.inv (hq i) (hs i) (hn i),
    frameWeight_inverse q hn hS hL⟩
  exact (frameMass_pos hS.inv (hq i) (hs i) (hn i)).trans_eq
    (frameMass_eq_trace S⁻¹ (q i) (X i))

end PachSelection

end
