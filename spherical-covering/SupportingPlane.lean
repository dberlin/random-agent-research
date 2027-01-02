module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Angular covers, supporting planes, and the deleted-direction envelope. -/

namespace SphericalCovering

open InnerProductGeometry
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed angular caps with unit sites, covering the unit sphere. -/
def UnitCapCover (v : ι → E) (r : ℝ) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ u ∈ Metric.sphere (0 : E) 1, ∃ i, angle u (v i) ≤ r

/-- Support in an arbitrary direction, including zero for a nonempty family. -/
theorem UnitCapCover.support [Nonempty ι] {v : ι → E} {r : ℝ}
    (hc : UnitCapCover v r) (hr : r ≤ Real.pi) (z : E) :
    ∃ i, Real.cos r * ‖z‖ ≤ ⟪z, v i⟫ := by
  by_cases hz : z = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨i, hi⟩ := hc.2 _ (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hu))
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hr hi
  rw [cos_angle, hu, hc.1, one_mul, div_one, real_inner_smul_left, inv_mul_eq_div] at h
  exact ⟨i, (le_div_iff₀ hp).mp h⟩

/-- A unit supporting normal to a cover has height at least the cap cosine. -/
theorem UnitCapCover.height {v : ι → E} {r h : ℝ} {u : E}
    (hc : UnitCapCover v r) (hr : r ≤ Real.pi) (hu : ‖u‖ = 1)
    (hs : ∀ i, ⟪u, v i⟫ ≤ h) : Real.cos r ≤ h := by
  obtain ⟨i, hi⟩ := hc.2 u (Metric.mem_sphere.mpr (by rw [dist_zero_right, hu]))
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hr hi
  rw [cos_angle, hu, hc.1, one_mul, div_one] at hcos
  exact hcos.trans (hs i)

/-- Lower the common height without increasing the length of the normal.
The zero-height case needs no division. -/
theorem supportingPlane_witness {v : ι → E} {u : E} {h c : ℝ}
    (hu : ‖u‖ = 1) (hv : ∀ i, ⟪u, v i⟫ = h) (hc : 0 ≤ c) (hle : c ≤ h) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ i, ⟪w, v i⟫ = c := by
  rcases hc.eq_or_lt with he | hp
  · exact ⟨0, by simp, by simp [← he]⟩
  have hh := hp.trans_le hle
  refine ⟨(c / h) • u, ?_, fun i => ?_⟩
  · rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hp hh)]
    exact (div_le_one hh).mpr hle
  · rw [real_inner_smul_left, hv, div_mul_cancel₀ _ hh.ne']

private theorem inner_sq_bound (a b : E) : ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← mul_pow, sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ← Real.norm_eq_abs]
  exact norm_inner_le_norm a b

variable [Fintype ι]

/-- The Gram form of a real signed linear combination of the sites. -/
theorem siteGram_sum (v : ι → E) (y : ι → ℝ) :
    ‖∑ i, y i • v i‖ ^ 2 = ∑ i, ∑ j, y i * (y j * ⟪v i, v j⟫) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left]
  simp only [inner_sum, Finset.mul_sum, real_inner_smul_right]

private theorem inner_combination {v : ι → E} {w : E} {c : ℝ}
    (hw : ∀ i, ⟪w, v i⟫ = c) (y : ι → ℝ) :
    ⟪w, ∑ i, y i • v i⟫ = (∑ i, y i) * c := by
  simp only [inner_sum, real_inner_smul_right, hw, Finset.sum_mul]

/-- Signed Gram condition (M), with `k = K / n`. No sign condition on the
coefficients and no independence or full-dimensionality assumption is needed. -/
theorem supportingPlane_signedGram {v : ι → E} {u : E} {h k : ℝ}
    (hu : ‖u‖ = 1) (hv : ∀ i, ⟪u, v i⟫ = h) (hle : Real.sqrt k ≤ h) (y : ι → ℝ) :
    k * (∑ i, y i) ^ 2 ≤ ∑ i, ∑ j, y i * (y j * ⟪v i, v j⟫) := by
  have hs := (Real.sqrt_le_iff.mp hle).2
  have hb := inner_sq_bound u (∑ i, y i • v i)
  rw [inner_combination hv, hu, one_pow, one_mul, mul_pow, mul_comm, siteGram_sum] at hb
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans hb

/-- Restrict to any collection of tight sites of a covering support plane. -/
theorem UnitCapCover.face_signedGram {α : Type*} {v : α → E} {r h : ℝ} {u : E}
    (hc : UnitCapCover v r) (hr : r ∈ Set.Icc 0 (Real.pi / 2)) (hu : ‖u‖ = 1)
    (hs : ∀ i, ⟪u, v i⟫ ≤ h) (f : ι → α) (hf : ∀ i, ⟪u, v (f i)⟫ = h) (y : ι → ℝ) :
    Real.cos r ^ 2 * (∑ i, y i) ^ 2 ≤
      ∑ i, ∑ j, y i * (y j * ⟪v (f i), v (f j)⟫) := by
  apply supportingPlane_signedGram (v := v ∘ f) hu hf _ y
  have hp := Real.pi_pos
  rw [Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1], hr.2⟩)]
  exact hc.height (by linarith [hr.2]) hu hs

private theorem residual_sq {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖w - ⟪w, v⟫ • v‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
    sq_abs]
  ring

/-- Apply Cauchy–Schwarz after subtracting both projections onto the site. -/
theorem projection_bound {w v d : E} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ = 1) (hd : ‖d‖ = 1) :
    ⟪w, d⟫ ≤ Real.sqrt ((1 - ⟪w, v⟫ ^ 2) * (1 - ⟪d, v⟫ ^ 2)) + ⟪w, v⟫ * ⟪d, v⟫ := by
  have h := inner_sq_bound (w - ⟪w, v⟫ • v) (d - ⟪d, v⟫ • v)
  have hi : ⟪w - ⟪w, v⟫ • v, d - ⟪d, v⟫ • v⟫ = ⟪w, d⟫ - ⟪w, v⟫ * ⟪d, v⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, real_inner_comm d v]
    ring
  rw [hi, residual_sq hv, residual_sq hv, hd, one_pow] at h
  have hn := sq_nonneg ‖d - ⟪d, v⟫ • v‖
  rw [residual_sq hv, hd, one_pow] at hn
  have hl := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [one_pow] at hl
  exact sub_le_iff_le_add.mp (Real.le_sqrt_of_sq_le (h.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub hl le_rfl) hn)))

/-- Coupled bound and its AM–GM envelope, in the coordinates `t = 1/n`.
The inequality holds also on the boundary where either residual vanishes. -/
theorem deleted_projection {w v d : E} {K t x : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hw : ‖w‖ ≤ 1) (hv : ‖v‖ = 1) (hd : ‖d‖ = 1)
    (ha : ⟪w, v⟫ = Real.sqrt (K * t)) (hb : ⟪d, v⟫ = x * Real.sqrt t) :
    ⟪w, d⟫ ≤ Real.sqrt ((1 - K * t) * (1 - x ^ 2 * t)) + Real.sqrt K * x * t ∧
    ⟪w, d⟫ ≤ 1 - t * (Real.sqrt K - x) ^ 2 / 2 := by
  have h := projection_bound hw hv hd
  rw [ha, hb, Real.sq_sqrt (mul_nonneg hK ht), mul_pow, Real.sq_sqrt ht,
    Real.sqrt_mul hK, show Real.sqrt K * Real.sqrt t * (x * Real.sqrt t) =
      Real.sqrt K * x * t by rw [← mul_assoc, mul_right_comm _ (Real.sqrt t) x,
        mul_assoc, Real.mul_self_sqrt ht]] at h
  refine ⟨h, h.trans ?_⟩
  have ha' := inner_sq_bound w v
  have hb' := inner_sq_bound d v
  rw [ha, Real.sq_sqrt (mul_nonneg hK ht), hv, one_pow, mul_one] at ha'
  rw [hb, mul_pow, Real.sq_sqrt ht, hd, hv, one_pow, one_mul] at hb'
  have hl := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [one_pow] at hl
  have ham : Real.sqrt ((1 - K * t) * (1 - x ^ 2 * t)) ≤
      ((1 - K * t) + (1 - x ^ 2 * t)) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith only [sq_nonneg ((1 - K * t) - (1 - x ^ 2 * t))]
  linarith only [ham, congrArg (fun a : ℝ => t * a) (Real.sq_sqrt hK)]

/-- The deleted vector is represented by `W` with a zero at its deleted site.
In fact the calculation needs only the quadratic normalization, so it also
applies without deletion. Here `T = t ∑ W` and `x = (G W)ᵢ / √K`. -/
theorem supportingPlane_deleted {v : ι → E} {u : E} {h K t : ℝ}
    (hu : ‖u‖ = 1) (hv : ∀ j, ⟪u, v j⟫ = h) (hle : Real.sqrt (K * t) ≤ h)
    (hK : 0 < K) (ht : 0 < t) (i : ι) (hi : ‖v i‖ = 1) (W : ι → ℝ)
    (hW : (∑ j, ∑ k, W j * (W k * ⟪v j, v k⟫)) = K / t) :
    let T := t * ∑ j, W j
    let x := (∑ j, W j * ⟪v i, v j⟫) / Real.sqrt K
    T ≤ Real.sqrt ((1 - K * t) * (1 - x ^ 2 * t)) + Real.sqrt K * x * t ∧
    T ≤ 1 - t * (Real.sqrt K - x) ^ 2 / 2 := by
  intro T x
  obtain ⟨w, hw, hwv⟩ := supportingPlane_witness hu hv (Real.sqrt_nonneg _) hle
  let a := ∑ j, W j • v j
  let d := (Real.sqrt t / Real.sqrt K) • a
  have hR := Real.sqrt_pos_of_pos hK
  have hτ := Real.sqrt_pos_of_pos ht
  have ha : ‖a‖ = Real.sqrt K / Real.sqrt t := by
    rw [← Real.sqrt_div hK.le, ← hW, ← siteGram_sum, Real.sqrt_sq (norm_nonneg _)]
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hτ hR), ha]
    field_simp
  have hx : ⟪d, v i⟫ = x * Real.sqrt t := by
    unfold d
    rw [real_inner_comm, real_inner_smul_right]
    simp only [a, x, inner_sum, real_inner_smul_right]
    ring
  have hT : ⟪w, d⟫ = T := by
    dsimp only [d, a, T]
    rw [real_inner_smul_right, inner_combination hwv, Real.sqrt_mul hK.le]
    field_simp
    rw [Real.sq_sqrt ht.le, mul_comm]
  exact hT ▸ deleted_projection hK.le ht.le hw hi hd (hwv i) hx

/-- Upper edge of a nonpositive `x` cell, uniform in the other two parameters. -/
theorem deleted_cell_upper {K Klo t tlo x h T : ℝ}
    (hK : Klo ≤ K) (ht : tlo ≤ t) (ht₀ : 0 ≤ tlo) (hx : x ≤ h) (hh : h ≤ 0)
    (hT : T ≤ 1 - t * (Real.sqrt K - x) ^ 2 / 2) :
    T ≤ 1 - tlo * (Real.sqrt Klo - h) ^ 2 / 2 := by
  have hs := Real.sqrt_le_sqrt hK
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (hh.trans (Real.sqrt_nonneg Klo)))
    (sub_le_sub hs hx) 2
  exact hT.trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul ht hsq (sq_nonneg _) (ht₀.trans ht)) (by norm_num)) 1)

/-- The tangent majorant of `(K - 1) / √K` at a positive center `k`.
After clearing the denominator the difference factors as a square times
a positive linear function of `√K`. -/
theorem deleted_tangent {K k : ℝ} (hK : 0 < K) (hk : 0 < k) :
    (K - 1) / Real.sqrt K ≤
      (k - 1) / Real.sqrt k + (k + 1) * (K - k) / (2 * Real.sqrt k ^ 3) := by
  have hR := Real.sqrt_pos_of_pos hK
  have hr := Real.sqrt_pos_of_pos hk
  have aux (y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
      (y ^ 2 - 1) / y ≤
        (z ^ 2 - 1) / z + (z ^ 2 + 1) * (y ^ 2 - z ^ 2) / (2 * z ^ 3) := by
    have hp : 0 ≤ (y - z) ^ 2 * ((z ^ 2 + 1) * y + 2 * z) := by positivity
    field_simp
    linarith only [hp]
  have h := aux _ _ hR hr
  rw [Real.sq_sqrt hK.le, Real.sq_sqrt hk.le] at h
  exact h

/-- Affine upper boundary in `K` for the scaled transverse argument `q`.
Take `U = 1` on general cells, or the bound from `deleted_cell_upper` on
nonpositive cells. -/
theorem deleted_scaled_upper {K k t thi R T U : ℝ} (hK : 1 ≤ K) (hk : 0 < k)
    (ht : t ≤ thi) (hthi : thi < 1) (hR : 0 < R) (hT : 0 ≤ T) (hU : T ≤ U) :
    let q := (K - 1) / ((1 - t) * Real.sqrt K) * T / R
    0 ≤ q ∧ q ≤ ((k - 1) / Real.sqrt k + (k + 1) * (K - k) / (2 * Real.sqrt k ^ 3)) /
      (R * (1 - thi)) * U := by
  intro q
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hn : 0 ≤ (K - 1) / Real.sqrt K :=
    div_nonneg (sub_nonneg.mpr hK) (Real.sqrt_nonneg _)
  have hd := mul_pos hR (sub_pos.mpr hthi)
  have hd' := mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hR.le
  have hm := deleted_tangent hK' hk
  have he : q = (K - 1) / Real.sqrt K / (R * (1 - t)) * T := by
    unfold q
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact ⟨mul_nonneg (div_nonneg hn (hd.le.trans hd')) hT,
    mul_le_mul (div_le_div₀ (hn.trans hm) hm hd hd') hU hT (div_nonneg (hn.trans hm) hd.le)⟩

end SphericalCovering
