module

public import PachWeakRows

/-! Simultaneous projections in §7.3: from traces to the finite row law. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp
open scoped InnerProductSpace

variable {N R I : Type*} [Fintype N] [Fintype R] [Fintype I]
variable {L T D : Matrix N N ℝ}

private theorem projection_trace_nonneg (hD : D.PosSemidef) (hL : IsStarProjection L) :
    0 ≤ (L * D).trace := by
  have h := (hD.mul_mul_conjTranspose_same L).trace_nonneg
  rwa [trace_mul_cycle, ← star_eq_conjTranspose, hL.isSelfAdjoint.star_eq,
    hL.isIdempotentElem.eq] at h

/-- No commutation is needed. The traces of `L T D` and `T L D` agree by
transposition and cyclicity. Expand the positive sandwiches by `L ± T`. -/
theorem projection_trace_loss_abs_le [DecidableEq N] (hD : D.PosSemidef)
    (hL : IsStarProjection L) (hT : IsStarProjection T) :
    |(L * T * D).trace| ≤ D.trace := by
  have hflip : (T * L * D).trace = (L * T * D).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, hD.isHermitian.isSymm.eq,
      ← conjTranspose_eq_transpose_of_trivial L, ← conjTranspose_eq_transpose_of_trivial T,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, hL.isSelfAdjoint.star_eq,
      hT.isSelfAdjoint.star_eq, trace_mul_comm]
  have h₁ := projection_trace_nonneg hD hL.one_sub
  have h₂ := projection_trace_nonneg hD hT.one_sub
  rw [sub_mul, one_mul, trace_sub] at h₁ h₂
  have hp := (hD.mul_mul_conjTranspose_same (L + T)).trace_nonneg
  have hm := (hD.mul_mul_conjTranspose_same (L - T)).trace_nonneg
  rw [trace_mul_cycle, ← star_eq_conjTranspose, star_add, hL.isSelfAdjoint.star_eq,
    hT.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add, hL.isIdempotentElem.eq,
    hT.isIdempotentElem.eq] at hp
  rw [trace_mul_cycle, ← star_eq_conjTranspose, star_sub, hL.isSelfAdjoint.star_eq,
    hT.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, hL.isIdempotentElem.eq,
    hT.isIdempotentElem.eq] at hm
  simp only [add_mul, sub_mul, trace_add, trace_sub, hflip] at hp hm
  exact abs_le.mpr ⟨by linarith only [hp, h₁, h₂], by linarith only [hm, h₁, h₂]⟩

variable {w : R → ℝ} {x : R → N → ℝ} {B : Matrix N N ℝ}

/-- The mixed moment keeps the order of the two factors in the trace. -/
theorem projection_mixed_moment (hB : B = ∑ r, w r • vecMulVec (x r) (x r))
    (hL : IsStarProjection L) (T : Matrix N N ℝ) :
    (∑ r, w r * ⟪toLp 2 (L *ᵥ x r), toLp 2 (T *ᵥ x r)⟫_ℝ) = (L * T * B).trace := by
  rw [hB, Finset.mul_sum, trace_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_vecMulVec, trace_vecMulVec,
    ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    hL.isSelfAdjoint.star_eq, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

variable [DecidableEq N] {d : ℝ}

private theorem trace_deficit (M B : Matrix N N ℝ) (d : ℝ) :
    (M * (d⁻¹ • 1 - B)).trace = M.trace / d - (M * B).trace := by
  rw [mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, div_eq_inv_mul]

/-- A positive semidefinite deficit suffices for each squared norm bound. -/
theorem projection_second_moment_le (hB : B = ∑ r, w r • vecMulVec (x r) (x r))
    (hD : (d⁻¹ • 1 - B).PosSemidef) (hL : IsStarProjection L) :
    (∑ r, w r * ‖toLp 2 (L *ᵥ x r)‖ ^ 2) ≤ L.trace / d := by
  have h := projection_trace_nonneg hD hL
  rw [trace_deficit, sub_nonneg] at h
  simpa only [real_inner_self_eq_norm_sq, hL.isIdempotentElem.eq] using
    (projection_mixed_moment hB hL L).trans_le (by rwa [hL.isIdempotentElem.eq])

/-- Two-sided error estimate for the signed cross moment. -/
theorem projection_mixed_moment_error (hB : B = ∑ r, w r • vecMulVec (x r) (x r))
    (hD : (d⁻¹ • 1 - B).PosSemidef) (hL : IsStarProjection L) (hT : IsStarProjection T) :
    |(L * T).trace / d - ∑ r, w r * ⟪toLp 2 (L *ᵥ x r), toLp 2 (T *ᵥ x r)⟫_ℝ| ≤
      (d⁻¹ • 1 - B).trace := by
  rw [projection_mixed_moment hB hL, ← trace_deficit]
  exact projection_trace_loss_abs_le hD hL hT

private theorem weighted_color_average (w : R → ℝ) (f : R → I → ℝ) :
    (∑ r, w r * ((∑ i, f r i) / Fintype.card I)) =
      (∑ i, ∑ r, w r * f r i) / Fintype.card I := by
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [sum_comm]

/-- The geometric row-selection step. `d` is the normalization scale; the
ambient dimension and the number of colors need not coincide. The covariance
is uncentered and the row weights need only form a subprobability law. -/
theorem exists_simultaneous_projection_row_of_trace [Nonempty I] {β δ : ℝ} (hβ : 0 < β)
    (w : R → ℝ) (x : R → N → ℝ) (L : Matrix N N ℝ) (T : I → Matrix N N ℝ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1)
    (hL : IsStarProjection L) (hT : ∀ i, IsStarProjection (T i))
    (hB : B = ∑ r, w r • vecMulVec (x r) (x r))
    (hD : (d⁻¹ • 1 - B).PosSemidef) (hδ : (d⁻¹ • 1 - B).trace ≤ δ)
    (hl : L.trace / d ≤ β) (ht : (∑ i, (T i).trace / d) / Fintype.card I ≤ β)
    (hlt : β / 16 + δ ≤ (∑ i, (L * T i).trace / d) / Fintype.card I) :
    ∃ r, 0 < w r ∧ Fintype.card I <
      1024 * (univ.filter fun i => √β / 32 ≤ ‖toLp 2 (T i *ᵥ x r)‖).card := by
  have hi : (0 : ℝ) < Fintype.card I := by positivity
  refine exists_simultaneous_projection_row hβ w (fun r => ‖toLp 2 (L *ᵥ x r)‖)
    (fun r i => ‖toLp 2 (T i *ᵥ x r)‖)
    (fun r i => ⟪toLp 2 (L *ᵥ x r), toLp 2 (T i *ᵥ x r)⟫_ℝ)
    hw hmass (fun _ => norm_nonneg _) (fun _ _ => real_inner_le_norm _ _)
    ?_ ((projection_second_moment_le hB hD hL).trans hl) ?_
  · rw [weighted_color_average]
    have he (i : I) := (le_abs_self _).trans
      ((projection_mixed_moment_error hB hD hL (hT i)).trans hδ)
    have hs := sum_le_sum (s := univ) fun i _ => he i
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
    rw [le_div_iff₀ hi] at hlt ⊢
    linarith only [hs, hlt]
  · rw [weighted_color_average]
    exact (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      projection_second_moment_le hB hD (hT i)) hi.le).trans ht

end PachSelection

end
