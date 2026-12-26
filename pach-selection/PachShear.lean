module

public import Mathlib

/-! # Translation compensation by a shear of the homogeneous column -/

open Matrix Finset Real

public section

namespace PachSelection

/-- A uniform quadratic remainder on the full interval needed for the heights. -/
theorem log_one_sub_le_quadratic {x : ℝ} (hl : -1 ≤ x) (hu : x < 1) :
    log (1 - x) ≤ -x - x ^ 2 / 4 := by
  let f (t : ℝ) := log (1 - t) + t + t ^ 2 / 4
  let g (t : ℝ) := -(t * (1 + t)) / (2 * (1 - t))
  have hd (t : ℝ) (ht : t < 1) : HasDerivAt f (g t) t := by
    have hn := (sub_pos.mpr ht).ne'
    have h := ((((hasDerivAt_id' t).const_sub 1).log hn).add (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 2).div_const 4)
    convert h using 1
    dsimp [g]
    field_simp
    ring
  have hc {a b : ℝ} (hb : b < 1) : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hd t (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
  have h0 : f 0 = 0 := by simp [f]
  suffices h : f x ≤ f 0 by
    rw [h0] at h
    unfold f at h
    linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · obtain ⟨c, h, he⟩ := exists_hasDerivAt_eq_slope f g hx (hc zero_lt_one)
      (fun t ht => hd t (ht.2.trans zero_lt_one))
    have hgc : 0 ≤ g c := div_nonneg
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h.2.le (by linarith [h.1])))
      (by linarith [h.2])
    exact sub_nonneg.mp ((eq_div_iff (sub_pos.mpr hx).ne').mp he ▸
      mul_nonneg hgc (sub_pos.mpr hx).le : 0 ≤ f 0 - f x)
  · exact le_of_eq (congrArg f hx)
  · obtain ⟨c, h, he⟩ := exists_hasDerivAt_eq_slope f g hx (hc hu)
      (fun t ht => hd t (ht.2.trans hu))
    have hgc : g c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg h.1.le (by linarith [h.1]))) (by linarith [h.2])
    exact sub_nonpos.mp ((eq_div_iff (sub_pos.mpr hx).ne').mp he ▸
      mul_nonpos_of_nonpos_of_nonneg hgc (sub_pos.mpr hx).le : f x - f 0 ≤ 0)

/-- The logarithmic cost of the change in squared row lengths. -/
theorem shear_log_sum_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, |x i| < 1)
    {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hd : 0 < d) :
    (∑ i, ((1 + r * x i) ^ 2 - 1) / d) ≤ -(2 * r / d) * ∑ i, log (1 - x i) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  have h := log_one_sub_le_quadratic hl.le hu
  have h' : x i + r * x i ^ 2 / 2 ≤ -log (1 - x i) := by
    nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg (x i))]
  calc
    _ = 2 * r / d * (x i + r * x i ^ 2 / 2) := by ring
    _ ≤ 2 * r / d * -log (1 - x i) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hadamard followed by `log t ≤ t - 1`, in one step on the Gram eigenvalues.
Equality in this combined estimate forces orthonormal rows. -/
theorem log_det_row_energy (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) :
    2 * log |A.det| ≤ ∑ i, ((A * Aᵀ) i i - 1) ∧
    (2 * log |A.det| = ∑ i, ((A * Aᵀ) i i - 1) → A * Aᵀ = 1) := by
  have hps : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  have hpd := hps.posDef_iff_det_ne_zero.mpr (by rw [det_mul, det_transpose]; exact mul_ne_zero ha ha)
  let e := hpd.isHermitian.eigenvalues
  have he (i : ι) : 0 < e i := hpd.eigenvalues_pos i
  have hd : (A * Aᵀ).det = ∏ i, e i := by
    simpa [e] using hpd.isHermitian.det_eq_prod_eigenvalues
  have ht : (A * Aᵀ).trace = ∑ i, e i := by
    simpa [e] using hpd.isHermitian.trace_eq_sum_eigenvalues
  have hlog : 2 * log |A.det| = ∑ i, log (e i) := by
    rw [← Real.log_prod (fun i _ => (he i).ne'), ← hd, det_mul, det_transpose,
      Real.log_mul ha ha, Real.log_abs, two_mul]
  have hsum : (∑ i, ((A * Aᵀ) i i - 1)) = ∑ i, (e i - 1) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← ht]
    rfl
  rw [hlog, hsum]
  have hle : ∀ i ∈ (univ : Finset ι), log (e i) ≤ e i - 1 :=
    fun i _ => Real.log_le_sub_one_of_pos (he i)
  refine ⟨sum_le_sum hle, fun heq => ?_⟩
  have h1 : RCLike.ofReal (K := ℝ) ∘ e = fun _ => (1 : ℝ) := by
    funext i
    have hi := (sum_eq_sum_iff_of_le hle).mp heq i (mem_univ i)
    have : e i = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (he i) hne).ne hi
    simp [this]
  exact hpd.isHermitian.spectral_theorem.trans (by rw [show RCLike.ofReal ∘
    hpd.isHermitian.eigenvalues = fun _ => (1 : ℝ) from h1, diagonal_one, map_one])

/-- The homogeneous coordinate is indexed by `none`; `u` is the column before
normalization. The spatial coordinates are multiplied by `√k`. -/
@[expose] noncomputable def contactMatrix (z : Option ι → ι → ℝ) (u : Option ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ := Matrix.of fun i j =>
  (match j with
   | none => u i
   | some a => √(Fintype.card ι : ℝ) * z i a) / √((Fintype.card ι : ℝ) + 1)

/-- The normalized augmented contact matrix, without the shear. -/
@[expose] noncomputable def normalizedContact (z : Option ι → ι → ℝ) := contactMatrix z 1

omit [DecidableEq ι] in
theorem contactMatrix_gram (z : Option ι → ι → ℝ) (u : Option ι → ℝ) (i j : Option ι) :
    (contactMatrix z u * (contactMatrix z u)ᵀ) i j =
    (u i * u j + (Fintype.card ι : ℝ) * (z i ⬝ᵥ z j)) / ((Fintype.card ι : ℝ) + 1) := by
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_option, contactMatrix, of_apply,
    dotProduct, div_mul_div_comm, Real.mul_self_sqrt (show 0 ≤ (Fintype.card ι : ℝ) + 1 by positivity)]
  rw [← Finset.sum_div, ← add_div, Finset.mul_sum]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

/-- Relative to the ordinary augmented determinant, the normalization factor is
`√k ^ k / √(k + 1) ^ (k + 1)`. -/
theorem det_normalizedContact (z : Option ι → ι → ℝ) :
    (normalizedContact z).det =
      (√(Fintype.card ι : ℝ) ^ Fintype.card ι /
        √((Fintype.card ι : ℝ) + 1) ^ (Fintype.card ι + 1)) *
      (Matrix.of fun i (j : Option ι) => j.elim 1 (z i)).det := by
  let M := Matrix.of fun i (j : Option ι) => j.elim 1 (z i)
  let c : Option ι → ℝ := fun j => j.elim 1 (fun _ => √(Fintype.card ι : ℝ))
  have h : normalizedContact z = (√((Fintype.card ι : ℝ) + 1))⁻¹ • (M * diagonal c) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_diagonal]
    cases j <;> simp [normalizedContact, contactMatrix, M, c, div_eq_mul_inv, mul_comm]
  rw [h, det_smul, det_mul, det_diagonal, Fintype.prod_option, Fintype.card_option]
  simp only [M, c, Option.elim, one_mul, prod_const, card_univ, inv_pow]
  ring

variable [Nonempty ι]

/-- Preservation of the determinant under the entire column shear at once. -/
theorem det_contactMatrix_shear (z : Option ι → ι → ℝ) (p : ι → ℝ) (r : ℝ) :
    (contactMatrix z (fun i => 1 + r * (p ⬝ᵥ z i))).det = (normalizedContact z).det := by
  let c : Option ι → ℝ := fun j => match j with
    | none => 1
    | some a => r * p a / √(Fintype.card ι : ℝ)
  have h : contactMatrix z (fun i => 1 + r * (p ⬝ᵥ z i)) =
      (normalizedContact z).updateCol none (fun i => ∑ j, c j • normalizedContact z i j) := by
    ext i j
    cases j with
    | some a => simp [normalizedContact, contactMatrix]
    | none =>
      simp only [updateCol_apply, ite_true, Fintype.sum_option, smul_eq_mul, normalizedContact,
        contactMatrix, of_apply, Pi.one_apply, c, one_mul, dotProduct, Finset.mul_sum,
        add_div, Finset.sum_div]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      have hk : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      field_simp
  rw [h, det_updateCol_sum]
  exact one_smul ℝ _

omit [DecidableEq ι] [Nonempty ι] in
theorem contact_abs_dot_lt_one {p z : ι → ℝ} (hp : p ⬝ᵥ p < 1) (hz : z ⬝ᵥ z = 1) :
    |p ⬝ᵥ z| < 1 := by
  have hs : (p ⬝ᵥ z) ^ 2 ≤ (p ⬝ᵥ p) * (z ⬝ᵥ z) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ p z
  rw [hz, mul_one] at hs
  have h := hs.trans_lt hp
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private theorem contact_log_bound {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hdet : (normalizedContact z).det ≠ 0) :
    log |(normalizedContact z).det| +
      r / ((Fintype.card ι : ℝ) + 1) * ∑ i, log (1 - p ⬝ᵥ z i) ≤ 0 ∧
    (log |(normalizedContact z).det| +
      r / ((Fintype.card ι : ℝ) + 1) * ∑ i, log (1 - p ⬝ᵥ z i) = 0 →
      let A := contactMatrix z (fun i => 1 + r * (p ⬝ᵥ z i))
      A * Aᵀ = 1) := by
  let x (i : Option ι) := p ⬝ᵥ z i
  let d := (Fintype.card ι : ℝ) + 1
  let A := contactMatrix z (fun i => 1 + r * x i)
  have hd : 0 < d := by unfold d; positivity
  have hx (i : Option ι) : |x i| < 1 := contact_abs_dot_lt_one hp (hz i)
  have hA : A.det = (normalizedContact z).det := det_contactMatrix_shear z p r
  have hsum : (∑ i, ((A * Aᵀ) i i - 1)) = ∑ i, ((1 + r * x i) ^ 2 - 1) / d := by
    refine sum_congr rfl fun i _ => ?_
    unfold A d
    rw [contactMatrix_gram, hz]
    field_simp
    ring
  have he := log_det_row_energy A (hA ▸ hdet)
  rw [hA, hsum] at he
  have hb := shear_log_sum_le x hx hr hr' hd
  rw [mul_div_assoc, neg_mul, mul_assoc] at hb
  change log |(normalizedContact z).det| + r / d * ∑ i, log (1 - x i) ≤ 0 ∧
    (log |(normalizedContact z).det| + r / d * ∑ i, log (1 - x i) = 0 → A * Aᵀ = 1)
  constructor
  · linarith only [he.1, hb]
  · intro h
    apply he.2
    linarith only [h, he.1, hb]

/-- Logarithmic form of the determinant compensation. -/
theorem log_det_contact_compensation {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hdet : (normalizedContact z).det ≠ 0) :
    log |(normalizedContact z).det| +
      r / ((Fintype.card ι : ℝ) + 1) * ∑ i, log (1 - p ⬝ᵥ z i) ≤ 0 :=
  (contact_log_bound hz hp hr hr' hdet).1

omit [DecidableEq ι] [Nonempty ι] in
private theorem contact_height_prod_pos {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) : 0 < ∏ i, (1 - p ⬝ᵥ z i) :=
  prod_pos fun i _ => sub_pos.mpr (abs_lt.mp (contact_abs_dot_lt_one hp (hz i))).2

omit [Nonempty ι] in
private theorem log_contact_prod {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) (t : ℝ) (hdet : (normalizedContact z).det ≠ 0) :
    log (|(normalizedContact z).det| * (∏ i, (1 - p ⬝ᵥ z i)) ^ t) =
      log |(normalizedContact z).det| + t * ∑ i, log (1 - p ⬝ᵥ z i) := by
  have hh := contact_height_prod_pos hz hp
  rw [Real.log_mul (abs_ne_zero.mpr hdet) (Real.rpow_pos_of_pos hh t).ne',
    Real.log_rpow hh, Real.log_prod (fun i _ =>
      (sub_pos.mpr (abs_lt.mp (contact_abs_dot_lt_one hp (hz i))).2).ne')]

/-- The determinant pays for the geometric mean of the translated heights.
No affine independence is needed, since a singular matrix contributes zero. -/
theorem det_contact_compensation {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    |(normalizedContact z).det| *
      (∏ i, (1 - p ⬝ᵥ z i)) ^ (r / ((Fintype.card ι : ℝ) + 1)) ≤ 1 := by
  by_cases hdet : (normalizedContact z).det = 0
  · simp [hdet]
  apply (Real.log_nonpos_iff (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (contact_height_prod_pos hz hp).le _))).mp
  rw [log_contact_prod hz hp _ hdet]
  exact log_det_contact_compensation hz hp hr hr' hdet

omit [Nonempty ι] in
private theorem contact_perp_zero {z : Option ι → ι → ℝ} {p : ι → ℝ}
    (hdet : (normalizedContact z).det ≠ 0) (h : ∀ i, p ⬝ᵥ z i = 0) : p = 0 := by
  let v : Option ι → ℝ := fun j => match j with
    | none => 0
    | some a => p a
  have hv : normalizedContact z *ᵥ v = 0 := by
    funext i
    simp only [mulVec, dotProduct, Fintype.sum_option, v, normalizedContact, contactMatrix,
      of_apply, mul_zero, zero_add, Pi.zero_apply]
    calc
      _ = (√(Fintype.card ι : ℝ) / √((Fintype.card ι : ℝ) + 1)) * (p ⬝ᵥ z i) := by
        rw [dotProduct, Finset.mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h, mul_zero]
  have hi := Matrix.mulVec_injective_of_isUnit
    ((normalizedContact z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  have hv0 : v = 0 := hi (hv.trans (Matrix.mulVec_zero _).symm)
  exact funext fun a => congrFun hv0 (some a)

/-- Equality is exactly the regular contact Gram matrix and, unless the exponent
vanishes, zero translation. The off-diagonal dot products are `-1/k`. -/
theorem det_contact_compensation_eq_iff {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    |(normalizedContact z).det| *
      (∏ i, (1 - p ⬝ᵥ z i)) ^ (r / ((Fintype.card ι : ℝ) + 1)) = 1 ↔
    (r = 0 ∨ p = 0) ∧ ∀ i j, i ≠ j → z i ⬝ᵥ z j = -1 / (Fintype.card ι : ℝ) := by
  have hk : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  constructor
  · intro heq
    have hdet : (normalizedContact z).det ≠ 0 := by
      intro h
      simp [h] at heq
    have he := congrArg Real.log heq
    rw [log_contact_prod hz hp _ hdet, Real.log_one] at he
    have hg := (contact_log_bound hz hp hr hr' hdet).2 he
    have hgij (i j : Option ι) :
        ((1 + r * (p ⬝ᵥ z i)) * (1 + r * (p ⬝ᵥ z j)) +
          (Fintype.card ι : ℝ) * (z i ⬝ᵥ z j)) / ((Fintype.card ι : ℝ) + 1) =
          if i = j then 1 else 0 := by
      rw [← contactMatrix_gram z (fun a => 1 + r * (p ⬝ᵥ z a)), hg, Matrix.one_apply]
    have hzero (i : Option ι) : r * (p ⬝ᵥ z i) = 0 := by
      have h := hgij i i
      rw [ite_eq_left rfl, hz, div_eq_iff hd.ne'] at h
      have hl := (abs_lt.mp (contact_abs_dot_lt_one hp (hz i))).1
      have hpos : 0 < 2 + r * (p ⬝ᵥ z i) := by
        nlinarith [mul_le_mul_of_nonneg_left hl.le hr]
      exact (mul_eq_zero.mp (show r * (p ⬝ᵥ z i) * (2 + r * (p ⬝ᵥ z i)) = 0 by
        linarith only [h])).resolve_right hpos.ne'
    constructor
    · exact or_iff_not_imp_left.mpr fun hne =>
        contact_perp_zero hdet fun i => (mul_eq_zero.mp (hzero i)).resolve_left hne
    · intro i j hij
      have h := hgij i j
      rw [ite_eq_right hij, hzero, hzero, div_eq_iff hd.ne'] at h
      rw [eq_div_iff hk.ne']
      linarith only [h]
  · rintro ⟨hv, hreg⟩
    have hg : normalizedContact z * (normalizedContact z)ᵀ = 1 := by
      ext i j
      rw [normalizedContact, contactMatrix_gram, Matrix.one_apply, Pi.one_apply, Pi.one_apply]
      split_ifs with h
      · subst j
        rw [hz, div_eq_iff hd.ne']
        ring
      · rw [hreg i j h]
        field_simp
        ring
    have hdet := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    have hone : |(normalizedContact z).det| = 1 := by
      nlinarith [sq_abs (normalizedContact z).det, abs_nonneg (normalizedContact z).det]
    rcases hv with h | h <;> simp [h, hone]

theorem det_contact_compensation_lt {z : Option ι → ι → ℝ} (hz : ∀ i, z i ⬝ᵥ z i = 1)
    {p : ι → ℝ} (hp : p ⬝ᵥ p < 1) (hne : p ≠ 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    |(normalizedContact z).det| *
      (∏ i, (1 - p ⬝ᵥ z i)) ^ (r / ((Fintype.card ι : ℝ) + 1)) < 1 :=
  (det_contact_compensation hz hp hr.le hr').lt_of_ne fun he =>
    ((det_contact_compensation_eq_iff hz hp hr.le hr').mp he).1.elim hr.ne' hne

end PachSelection
