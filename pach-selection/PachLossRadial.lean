module

public import PachRadial

/-! Aggregate isotropy suffices for global optimality in the fixed-law radial problem. -/

@[expose] public section

namespace PachSelection

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem radial_spectral_factor (U : Matrix ι ι ℝ) (e x : ι → ℝ) :
    frameFactor (U * diagonal e * Uᵀ) x = ∑ r, ((x ᵥ* U) r) ^ 2 * e r := by
  rw [frameFactor, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  unfold dotProduct
  refine sum_congr rfl fun r _ => ?_
  rw [mulVec_diagonal]
  ring

/-- In an eigenbasis the squared coordinates of a unit row are Jensen weights.
The resulting quadratic lower bound on the log has trace `log det P`. -/
private theorem radial_log_support {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ B : Matrix ι ι ℝ, B.trace = log P.det ∧
      ∀ x : ι → ℝ, x ⬝ᵥ x = 1 → frameFactor B x ≤ log (frameFactor P x) := by
  let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
  let e := hP.isHermitian.eigenvalues
  have he (r : ι) : 0 < e r := hP.eigenvalues_pos r
  have hU : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have hU' : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hd : U * diagonal e * Uᵀ = P := by
    have h := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.symm
  refine ⟨U * diagonal (fun r => log (e r)) * Uᵀ, ?_, ?_⟩
  · have hdet : P.det = ∏ r, e r := hP.isHermitian.det_eq_prod_eigenvalues
    rw [trace_mul_cycle, hU', one_mul, trace_diagonal, hdet, log_prod (fun r _ => (he r).ne')]
  · intro x hx
    have hw : (∑ r, ((x ᵥ* U) r) ^ 2) = 1 := by
      simp only [sq]
      change (x ᵥ* U) ⬝ᵥ (x ᵥ* U) = 1
      rw [← frameFactor_eq hU, frameFactor, one_mulVec, hx]
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := e)
      (fun r _ => sq_nonneg ((x ᵥ* U) r)) hw (fun r _ => he r)
    have hfactor := radial_spectral_factor U e x
    rw [hd] at hfactor
    rw [radial_spectral_factor, hfactor]
    simpa only [smul_eq_mul] using hj

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {p : ∀ i, κ i → ℝ} {V : ∀ i, κ i → ι → ℝ}

/-- The log gain in the radial problem is nonpositive for every positive definite
form. Only the aggregate moment is specified, not each color moment. -/
theorem radial_log_det_le (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hp : ∀ i j, 0 ≤ p i j) (hiso : ∑ i, frameMoment (p i) (V i) = 1)
    {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    log P.det ≤ ∑ i, ∑ j, p i j * log (frameFactor P (V i j)) := by
  obtain ⟨B, htr, hB⟩ := radial_log_support hP
  calc
    log P.det = ∑ i, frameMass B (p i) (V i) := by
      simp_rw [frameMass_eq_trace]
      rw [← trace_sum, ← Finset.sum_mul, hiso, one_mul, htr]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hB _ (hV i j)) (hp i j)

/-- The objective maximized in `exists_radial_frame`, with the probabilities held fixed. -/
noncomputable def radialG (p : ∀ i, κ i → ℝ) (X : ∀ i, κ i → ι → ℝ) : ℝ :=
  ∏ J : ∀ i, κ i, ((Matrix.of fun i => X i (J i)).det ^ 2) ^ (∏ i, p i (J i))

/-- Equivalently, use absolute determinants as in Proposition 2. -/
theorem radialG_eq_prod_abs_det (p : ∀ i, κ i → ℝ) (X : ∀ i, κ i → ι → ℝ) :
    radialG p X = ∏ J : ∀ i, κ i, |(Matrix.of fun i => X i (J i)).det| ^
      (2 * ∏ i, p i (J i)) := by
  refine prod_congr rfl fun J _ => ?_
  rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]

theorem continuous_radialG (hp : ∀ i j, 0 < p i j) : Continuous (radialG p) := by
  refine continuous_finsetProd _ fun J _ => ?_
  have hD : Continuous (fun X : ∀ i, κ i → ι → ℝ => (Matrix.of fun i => X i (J i)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [of_apply]
    fun_prop
  exact (hD.pow 2).rpow_const fun _ => Or.inr (prod_nonneg fun i _ => (hp i _).le)

private theorem radial_expectation_sum (hs : ∀ i, ∑ j, p i j = 1) (f : ∀ i, κ i → ℝ) :
    (∑ J : ∀ i, κ i, (∏ i, p i (J i)) * ∑ i, f i (J i)) =
      ∑ i, ∑ j, p i j * f i j := by
  classical
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise univ (fun J : ∀ k, κ k => J i)]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← sum_frameProduct_fiber hs i j, Finset.sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

omit [∀ i, Fintype (κ i)] in
/-- The determinant ratio after clearing the row normalizers. This identity
also holds for a singular transversal. -/
private theorem radial_det_action (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    {P T : Matrix ι ι ℝ} (hP : P.PosDef) (hT : T * Tᵀ = P) (J : ∀ i, κ i) :
    (Matrix.of fun i => frameAction T V i (J i)).det ^ 2 =
      P.det / (∏ i, frameFactor P (V i (J i))) * (Matrix.of fun i => V i (J i)).det ^ 2 := by
  let D := Matrix.of fun i => V i (J i)
  let a := fun i => frameFactor P (V i (J i))
  have ha (i : ι) : 0 < a i := frameFactor_pos hP (by
    intro hz
    simpa [hz] using hV i (J i))
  have he : (Matrix.of fun i => frameAction T V i (J i)) =
      diagonal (fun i => (√(a i))⁻¹) * D * T := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [diagonal_mul, of_apply, frameAction, frameRow, Pi.smul_apply, smul_eq_mul]
    dsimp only [a]
    rw [frameFactor_eq hT]
    rfl
  have hd : P.det = T.det ^ 2 := by rw [← hT, det_mul, det_transpose, sq]
  rw [he, hd]
  simpa only [one_mul, div_self (ha _).ne', prod_const_one] using
    weightedDet_rescale D T (fun _ => 1) a a ha

/-- No invertible right action can improve the original fixed-law objective.
Only the strictly positive multiplier is logged, never a transversal determinant. -/
theorem radialG_frameAction_le (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hiso : ∑ i, frameMoment (p i) (V i) = 1) {T : Matrix ι ι ℝ} (hT : IsUnit T) :
    radialG p (frameAction T V) ≤ radialG p V := by
  let P := T * Tᵀ
  have hps : P.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose T
  have hd : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hT)
  have hP : P.PosDef := hps.posDef_iff_det_ne_zero.mpr (by
    rw [show P = T * Tᵀ from rfl, det_mul, det_transpose]
    exact mul_ne_zero hd hd)
  let w := fun J : ∀ i, κ i => ∏ i, p i (J i)
  let a := fun J : ∀ i, κ i => ∏ i, frameFactor P (V i (J i))
  let r := fun J => P.det / a J
  have ha (i : ι) (j : κ i) : 0 < frameFactor P (V i j) := frameFactor_pos hP (by
    intro hz
    simpa [hz] using hV i j)
  have hap (J : ∀ i, κ i) : 0 < a J := prod_pos fun i _ => ha i _
  have hr (J : ∀ i, κ i) : 0 < r J := div_pos hP.det_pos (hap J)
  have hlog (J : ∀ i, κ i) : log (r J ^ w J) =
      w J * log P.det - w J * ∑ i, log (frameFactor P (V i (J i))) := by
    rw [log_rpow (hr J), show r J = P.det / a J from rfl,
      log_div hP.det_pos.ne' (hap J).ne', mul_sub]
    dsimp only [a]
    rw [log_prod (fun i _ => (ha i (J i)).ne')]
  have hle : (∏ J, r J ^ w J) ≤ 1 := by
    apply (log_le_log_iff (prod_pos fun J _ => rpow_pos_of_pos (hr J) (w J)) zero_lt_one).mp
    rw [log_prod (fun J _ => (rpow_pos_of_pos (hr J) (w J)).ne'), log_one]
    simp_rw [hlog]
    rw [sum_sub_distrib, ← Finset.sum_mul, show ∑ J, w J = 1 from sum_frameProduct hs, one_mul]
    dsimp only [w]
    rw [radial_expectation_sum hs (fun i j => log (frameFactor P (V i j)))]
    exact sub_nonpos.mpr (radial_log_det_le hV (fun i j => (hp i j).le) hiso hP)
  calc
    radialG p (frameAction T V) = (∏ J, r J ^ w J) * radialG p V := by
      rw [radialG, radialG, ← prod_mul_distrib]
      refine prod_congr rfl fun J _ => ?_
      rw [radial_det_action hV hP (show T * Tᵀ = P from rfl) J]
      exact Real.mul_rpow (hr J).le (sq_nonneg _)
    _ ≤ radialG p V := mul_le_of_le_one_left
      (prod_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _) hle

/-- The identity configuration is a global maximizer on the entire compact closure,
without requiring the original or limiting transversals to be nonsingular. -/
theorem radial_identity_optimal (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hiso : ∑ i, frameMoment (p i) (V i) = 1) :
    V ∈ closure (frameOrbit V) ∧ IsMaxOn (radialG p) (closure (frameOrbit V)) V := by
  refine ⟨subset_closure (self_mem_frameOrbit hV), ?_⟩
  intro X hX
  refine closure_minimal (s := frameOrbit V) ?_
    (isClosed_le (continuous_radialG hp) (continuous_const (y := radialG p V))) hX
  rintro _ ⟨T, hT, rfl⟩
  exact radialG_frameAction_le hV hp hs hiso hT

#check radial_identity_optimal
#print axioms radial_identity_optimal
#check radial_log_det_le
#print axioms radial_log_det_le

end PachSelection

end
