module

public import PachLift
public import PachSurplus

/-! # The enlarged-hull determinant bound from the original masked row law -/

@[expose] public section
namespace PachSelection

open Matrix Finset Real WithLp
open scoped Pointwise

variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

private theorem moment_representation (K : Set (EuclideanSpace ℝ (Fin d)))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (h : H ∈ convexHull ℝ ((fun y : EuclideanSpace ℝ (Fin d) => vecMulVec y.ofLp y.ofLp) '' K)) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (r : κ → Fin d → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ 1 ∧ (∀ j, toLp 2 (r j) ∈ K) ∧
      H = ∑ j, w j • vecMulVec (r j) (r j) := by
  obtain ⟨κ, hκ, w, z, hw, hm, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose y hy hy' using hz
  refine ⟨κ, hκ, w, fun j => (y j).ofLp, hw, hm.le, hy, ?_⟩
  rw [← he]
  exact sum_congr rfl fun j _ => congrArg (w j • ·) (hy' j).symm

private theorem small_volume_bound {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
    {M ε : ℝ} (hw : ∀ i j, 0 ≤ w i j) (hmass : ∀ i, ∑ j, w i j ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32)
    (hM : ∀ a : ∀ i, ι i, (∀ i, 0 < w i (a i)) → |(Matrix.of fun i => v i (a i)).det| ≤ M) :
    exp (-(d : ℝ)) ≤ M := by
  obtain ⟨a, ha, hdet⟩ := exists_large_row_determinant w v hw hmass hsum htr htotal
    (by linarith only [hε])
  have hex : exp (-1) ≤ 1 - ε := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith only [add_one_le_exp 1, hε]
  have hp := pow_le_pow_left₀ (exp_pos _).le hex d
  rw [← exp_nat_mul, mul_neg_one] at hp
  refine le_trans ?_ (hM a ha)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq]
  exact (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans hdet

/-- All comparisons are made with the same compact convex hulls and the
    same masked original law. No full-dimensionality is required. -/
theorem enlarged_determinant_bound {x ε M : ℝ} (w : ∀ i, ι i → ℝ)
    (v : ∀ i, ι i → Fin d → ℝ) (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hd : 0 < d) (hx : 10000000000 ≤ x) (hc : ∀ i, IsCompact (K i))
    (hf : ∀ i, Convex ℝ (K i)) (hz : ∀ i, 0 ∈ K i)
    (hk : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1) (hw : ∀ i j, 0 ≤ w i j)
    (hmass : ∀ i, ∑ j, w i j ≤ 1) (hv : ∀ i j, 0 < w i j → toLp 2 (v i j) ∈ K i)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ exp (-(x / 1000000000) / 2) / 2)
    (hM : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, toLp 2 (Y i) ∈ K i) → |Y.det| ≤ M) :
    (∏ i, enlargedRadius (K i) x) * exp (-(10 * d * exp (-(x / 1000000000) / 2))) ≤ M := by
  let s := x / 1000000000
  have h10 : 10 ≤ s := by unfold s; linarith only [hx]
  have hsmall : ε ≤ 1 / 32 := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num) h2 5
    rw [← exp_nat_mul] at h
    norm_num at h
    have he : 32 ≤ exp (s / 2) := h.trans (exp_le_exp.mpr (by linarith only [h10]))
    refine hε.trans ?_
    rw [neg_div, exp_neg]
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) he)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
  have hn : ∀ i, (K i).Nonempty := fun i => ⟨0, hz i⟩
  have hR : 0 < ∏ i, enlargedRadius (K i) x :=
    prod_pos fun i _ => enlargedRadius_pos hd (hc i) (hn i) x
  rw [← exp_log hR, ← exp_add, ← sub_eq_add_neg]
  by_cases hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x)
  · obtain ⟨H, hH, hP, hrep, hroom, S, y, g, hs, hy, hdim, hgram, hg, hpaid, hl⟩ :=
      exists_forcing_gain hd hx K hc hn hk hF hw hmass hv hsum htotal hsmall
    obtain ⟨X, hX, hdet⟩ := exists_lifted_matrix K hc hf hz S y hs hy hdim hgram hl
    obtain ⟨I, z, hz', hG⟩ := exists_retained_gram hn X hX hdet
    choose κ hκ u r hu hu₁ hr he using fun i => moment_representation (K i) (H i) (hrep i)
    let _ : ∀ i, Fintype (κ i) := hκ
    have hB (i) : (rowMoment w v i).PosSemidef := by
      apply posSemidef_sum
      intro j _
      have hvv : (vecMulVec (v i j) (v i j)).PosSemidef := by
        simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i j)
      exact hvv.smul (hw i j)
    exact forced_determinant_bound u r w v (fun i => toLp 2 ⁻¹' K i)
      hu hw hu₁ hmass (fun i j _ => hr i j) hv hM (B := rowMoment w v) (H := H)
      (fun i => congrArg (· + rowMoment w v i) (he i)) (v := z) hz' hd
      (by linarith only [hx]) (s := s) (by linarith only [h10])
      (by unfold s; linarith only [hx]) hB hH hsum htr htotal hε₀ hε I
      (fun i => hk i _ (hz' i)) hg hG hP hroom hpaid
  · refine le_trans (exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans (not_le.mp hF).le)) ?_
    exact small_volume_bound hw hmass hsum htr htotal hsmall fun a ha => hM _ fun i => hv i _ (ha i)

end PachSelection
