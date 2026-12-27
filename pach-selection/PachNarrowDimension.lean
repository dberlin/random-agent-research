module

public import PachRadii

/-! Thin directions, narrow colors and the spectrum of the average projection in §7.3. -/

@[expose] public section

namespace PachSelection

open Matrix Finset Module MeasureTheory Metric Real
open scoped InnerProductSpace Pointwise ENNReal

/-- Fit two balls of arbitrary radii inside their Euclidean product ball.
    This includes either factor of dimension zero. -/
theorem ballKappa_prod_le (m n : ℕ) {r s R : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hR : 0 ≤ R) (h : r ^ 2 + s ^ 2 ≤ R ^ 2) :
    ballKappa m * r ^ m * (ballKappa n * s ^ n) ≤ ballKappa (m + n) * R ^ (m + n) := by
  let U := EuclideanSpace ℝ (Fin m)
  let V := EuclideanSpace ℝ (Fin n)
  let Z := WithLp 2 (U × V)
  have hdim : finrank ℝ Z = m + n := by
    rw [(WithLp.linearEquiv 2 ℝ (U × V)).finrank_eq, finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hvol := (WithLp.volume_preserving_ofLp U V).measure_preimage
    ((measurableSet_closedBall (x := (0 : U)) (ε := r)).prod
      (measurableSet_closedBall (x := (0 : V)) (ε := s))).nullMeasurableSet
  rw [Measure.volume_eq_prod U V, Measure.prod_prod] at hvol
  have hsub : WithLp.ofLp ⁻¹' (closedBall (0 : U) r ×ˢ closedBall (0 : V) s) ⊆
      closedBall (0 : Z) R := by
    intro z hz
    change z.fst ∈ closedBall (0 : U) r ∧ z.snd ∈ closedBall (0 : V) s at hz
    simp only [mem_closedBall, dist_zero_right] at hz ⊢
    apply le_of_sq_le_sq _ hR
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz.1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hz.2 2)).trans h
  have hb := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_def, hvol, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    volume_real_closedBall_eq_kappa _ hr, volume_real_closedBall_eq_kappa _ hs,
    volume_real_closedBall_eq_kappa _ hR, hdim, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hb
  exact hb

variable {d : ℕ} {x : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- The thin spectral multiplicity is exactly the dimension of the first factor
    in an orthogonal rectangle containing `D`. -/
theorem thinProjector_volume_le (hA : A.PosSemidef) (b : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ R ∧ ‖(thinProjector hA.isHermitian b).toEuclideanLin y‖ ≤ ρ) :
    let l := weakCount hA.isHermitian b
    volume.real D ≤ ballKappa l * ρ ^ l * (ballKappa (d - l) * R ^ (d - l)) := by
  intro l
  let E := thinProjector hA.isHermitian b
  let W := LinearMap.range E.toEuclideanLin
  obtain ⟨hp, hi, ht, _⟩ := thinProjector_spec hA b
  have hE : IsStarProjection E := ⟨hi, hp.isHermitian.eq⟩
  have hW : finrank ℝ W = l := by
    exact Nat.cast_injective (R := ℝ) ((projector_trace_eq_finrank hE).symm.trans ht)
  have hperp : finrank ℝ Wᗮ = d - l := by
    have h := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hW] at h
    omega
  have hv : volume D ≤ volume (closedBall (0 : W) ρ) * volume (closedBall (0 : Wᗮ) R) := by
    refine (measure_mono ?_).trans (volume_orthogonal_rectangle_le W _ _)
    intro y hy
    obtain ⟨h, h'⟩ := hD y hy
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin, projector_eq_starProjection hE] at h'
    simp only [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact ⟨h', (Wᗮ.norm_orthogonalProjectionOnto_apply_le y).trans h⟩
  have hv' := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_closedBall_lt_top.ne
    measure_closedBall_lt_top.ne) hv
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    volume_real_closedBall_eq_kappa _ hρ, volume_real_closedBall_eq_kappa _ hR,
    hW, hperp] at hv'
  exact hv'

/-- Volume radius after the prescribed thickening. -/
noncomputable def enlargedRadius (K : Set (EuclideanSpace ℝ (Fin d))) (x : ℝ) : ℝ :=
  (volume.real (K + closedBall 0 (exp (-x))) / ballKappa d) ^ (1 / (d : ℝ))

private theorem enlargedVolume_pos (hd : 0 < d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : IsCompact K) (hn : K.Nonempty) (x : ℝ) :
    0 < volume.real (K + closedBall 0 (exp (-x))) / ballKappa d := by
  obtain ⟨y, hy⟩ := hn
  refine div_pos (ENNReal.toReal_pos ?_ (hc.add (isCompact_closedBall _ _)).measure_lt_top.ne)
    (ballKappa_pos hd)
  refine ((measure_closedBall_pos volume y (exp_pos (-x))).trans_le (measure_mono ?_)).ne'
  intro z hz
  exact ⟨y, hy, z - y, by rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm],
    add_sub_cancel _ _⟩

theorem enlargedRadius_pos (hd : 0 < d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : IsCompact K) (hn : K.Nonempty) (x : ℝ) : 0 < enlargedRadius K x :=
  Real.rpow_pos_of_pos (enlargedVolume_pos hd hc hn x) _

/-- Keep the exponential saving in the thin factor. The other two radii,
    `3` and `1 + exp (-x)`, fit together inside a ball of radius `4`. -/
theorem thin_log_radius_le (hd : 0 < d) (hx : 0 ≤ x) (hA : A.PosSemidef)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hc : IsCompact K) (hn : K.Nonempty)
    (hD : ∀ y ∈ K + closedBall 0 (exp (-x)), ‖y‖ ≤ 1 + exp (-x) ∧
      ‖(thinProjector hA.isHermitian (exp (-x / 8) / d)).toEuclideanLin y‖ ≤
        3 * exp (-x / 16)) :
    let l := weakCount hA.isHermitian (exp (-x / 8) / d)
    (d : ℝ) * log (enlargedRadius K x) ≤ 2 * d - x * l / 16 := by
  intro l
  have hl : l ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have h : 1 + exp (-x) ≤ 2 := by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  have hk := ballKappa_prod_le l (d - l) (r := 3) (s := 1 + exp (-x)) (R := 4)
    (by norm_num) (by positivity) (by norm_num) (by
      linarith only [pow_le_pow_left₀ (show 0 ≤ 1 + exp (-x) by positivity) h 2])
  rw [Nat.add_sub_of_le hl] at hk
  have hv : volume.real (K + closedBall 0 (exp (-x))) / ballKappa d ≤
      4 ^ d * exp (-x / 16) ^ l := by
    rw [div_le_iff₀ (ballKappa_pos hd)]
    refine (thinProjector_volume_le hA _ _ (by positivity) (by positivity) hD).trans ?_
    rw [mul_pow, ← mul_assoc _ (3 ^ _), mul_right_comm _ (exp _ ^ _),
      mul_comm _ (ballKappa d), ← mul_assoc (ballKappa d)]
    exact mul_le_mul_of_nonneg_right hk (pow_nonneg (exp_pos _).le l)
  have hp := enlargedVolume_pos hd hc hn x
  have hv' := Real.log_le_log hp hv
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp] at hv'
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [enlargedRadius, log_rpow hp, ← mul_assoc, mul_one_div_cancel hd'.ne', one_mul]
  linarith only [hv', mul_le_mul_of_nonneg_left h4 hd'.le]

/-- The sorted eigenvalue count for the average is bounded by its trace.
    No simultaneous diagonalization of the individual projectors is needed. -/
theorem average_thin_dimension_le (hd : 0 < d)
    {H : Fin d → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ i, (H i).PosSemidef) (b : ℝ) :
    let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian b
    ∃ hP : P.IsHermitian,
      let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
      (d : ℝ) * ℓ ≤ 8 * ∑ i, (weakCount (hH i).isHermitian b : ℝ) := by
  intro P
  obtain ⟨hP, hL, _, ht, havg⟩ := largeProjector_average H hH b
  refine ⟨hP, ?_⟩
  intro ℓ
  let L := largeProjector hP (1 / 8)
  have h (i : Fin d) : (L * thinProjector (hH i).isHermitian b).trace ≤
      (weakCount (hH i).isHermitian b : ℝ) := by
    obtain ⟨hp, _, he, _⟩ := thinProjector_spec (hH i) b
    have hu := (le_abs_self _).trans (projection_trace_loss_abs_le hp hL hL)
    rw [hL.isIdempotentElem.eq, he] at hu
    exact hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ht, le_div_iff₀ hd'] at havg
  change (ℓ : ℝ) / 8 * d ≤ ∑ i, (L * thinProjector (hH i).isHermitian b).trace at havg
  linarith only [havg.trans (sum_le_sum fun i _ => h i)]

/-- The hypotheses on each enlargement are exactly the third conclusion of
    `exists_thin_moments`. The same spectral counts and clipping room appear
    in `forced_pencil_capacity`. -/
theorem thin_dimension_bounds (hd : 0 < d) (hx : 0 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    {H : Fin d → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ i, (H i).PosSemidef)
    (hD : ∀ i, ∀ y ∈ K i + closedBall 0 (exp (-x)), ‖y‖ ≤ 1 + exp (-x) ∧
      ‖(thinProjector (hH i).isHermitian (exp (-x / 8) / d)).toEuclideanLin y‖ ≤
        3 * exp (-x / 16))
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x)) :
    let b := exp (-x / 8) / d
    let l := fun i => weakCount (hH i).isHermitian b
    let E := univ.filter fun i => (d : ℝ) / 16 < l i
    let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian b
    ∃ hP : P.IsHermitian,
      let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
      let p := max E.card ℓ
      (∀ i ∈ E, log (enlargedRadius (K i) x) ≤ 2 - x / 256) ∧
      x * (∑ i, (l i : ℝ)) ≤ 48 * d ^ 2 ∧
      x * E.card ≤ 768 * d ∧ x * ℓ ≤ 384 * d ∧ x * p ≤ 768 * d ∧
      (1536 ≤ x → ∀ s : ℝ, 1 ≤ s → (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card) := by
  intro b l E P
  obtain ⟨hP, hℓ⟩ := average_thin_dimension_le hd hH b
  refine ⟨hP, ?_⟩
  intro ℓ p
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi (i : Fin d) : (d : ℝ) * log (enlargedRadius (K i) x) ≤ 2 * d - x * l i / 16 :=
    thin_log_radius_le hd hx (hH i) (hc i) (hn i) (hD i)
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at hs
  rw [Real.log_prod (fun i _ => (enlargedRadius_pos hd (hc i) (hn i) x).ne')] at hF
  have hsum : x * (∑ i, (l i : ℝ)) ≤ 48 * d ^ 2 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hF hd'.le]
  have hnarrow (i) (hi : i ∈ E) : (d : ℝ) / 16 ≤ l i := (mem_filter.mp hi).2.le
  have hm : (E.card : ℝ) * (d / 16 : ℝ) ≤ ∑ i, (l i : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hnarrow).trans (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun _ _ _ => by positivity))
  have he : x * E.card ≤ 768 * d := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [hsum, mul_le_mul_of_nonneg_left hm hx]
  have hl : x * ℓ ≤ 384 * d := by
    apply le_of_mul_le_mul_right _ hd'
    change (d : ℝ) * ℓ ≤ 8 * ∑ i, (l i : ℝ) at hℓ
    linarith only [hsum, mul_le_mul_of_nonneg_left hℓ hx]
  refine ⟨?_, hsum, he, hl, ?_, ?_⟩
  · intro i h
    apply le_of_mul_le_mul_left _ hd'
    linarith only [hi i, mul_le_mul_of_nonneg_left (hnarrow i h) hx]
  · unfold p
    rcases le_total E.card ℓ with h | h
    · rw [max_eq_right h]; linarith only [hl, hd']
    · rwa [max_eq_left h]
  · intro hx' s hs'
    have hγ : exp (-s) ≤ 1 / 2 := by
      rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos s) (by norm_num : (0 : ℝ) < 2)]
      linarith only [hs', add_one_le_exp s]
    linarith only [he, mul_le_mul_of_nonneg_left hγ hd'.le,
      mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α := ℝ) E.card)]

open WithLp

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {ε : ℝ}

/-- A subfamily of `j` colors retains at least `j - ε - dim W` units of
    squared residual length. The deficit is charged once, not per color. -/
theorem residual_trace_lower (hw : ∀ i r, 0 ≤ w i r)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace)
    (J : Finset (Fin d)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (J.card : ℝ) - ε - finrank ℝ W ≤
      ∑ i ∈ J, ∑ r, w i r * ‖Wᗮ.starProjection (toLp 2 (v i r))‖ ^ 2 := by
  let L := subspaceProjector Wᗮ
  let B := ∑ i ∈ J, rowMoment w v i
  have hL := subspaceProjector_isStarProjection Wᗮ
  have hpart : (∑ i ∈ univ \ J, rowMoment w v i) + B = ∑ i, rowMoment w v i :=
    sum_sdiff (subset_univ J)
  have hcut : (∑ i ∈ univ \ J, rowMoment w v i).PosSemidef := by
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun r _ => ?_
    have hp : (vecMulVec (v i r) (v i r)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i r)
    exact hp.smul (hw i r)
  have hD : (1 - B).PosSemidef := by
    rw [← hpart, add_comm, ← sub_sub] at hsum
    simpa only [sub_add_cancel] using hsum.add hcut
  have hu : ∑ i ∈ univ \ J, (rowMoment w v i).trace ≤ (d : ℝ) - J.card := by
    have h := sum_le_sum (s := univ \ J) fun i _ => htr i
    have hj : J.card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (subset_univ J),
      card_univ, Fintype.card_fin, Nat.cast_sub hj] using h
  rw [← trace_sum, ← hpart, trace_add, trace_sum] at htotal
  have h := (le_abs_self _).trans (projection_trace_loss_abs_le hD hL hL)
  rw [hL.isIdempotentElem.eq, mul_sub, mul_one, trace_sub, trace_sub, trace_one,
    Fintype.card_fin, trace_subspaceProjector] at h
  have he : (L * B).trace =
      ∑ i ∈ J, ∑ r, w i r * ‖Wᗮ.starProjection (toLp 2 (v i r))‖ ^ 2 := by
    unfold B
    rw [Finset.mul_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    have hm := projection_mixed_moment (w := w i) (x := v i)
      (B := rowMoment w v i) rfl hL (subspaceProjector Wᗮ)
    simp only [real_inner_self_eq_norm_sq, hL.isIdempotentElem.eq] at hm
    rw [← hm]
    refine sum_congr rfl fun r _ => ?_
    rw [← toEuclideanCLM_subspaceProjector]
    rfl
  have hdim : (finrank ℝ W : ℝ) + finrank ℝ Wᗮ = d := by
    exact_mod_cast W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  rw [← he]
  unfold L
  linarith only [hu, htotal, h, hdim]

/-- The narrow branch only needs the chosen colors to lie in a prescribed
    subfamily `E`. All selected indices have positive original mass. -/
theorem exists_narrow_rows (hw : ∀ i r, 0 ≤ w i r) (hmass : ∀ i, ∑ r, w i r ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32)
    (E : Finset (Fin d)) :
    let q := ⌈(E.card : ℝ) / 64⌉₊
    ∃ S ⊆ E, S.card = q ∧ ∃ y : Fin d → EuclideanSpace ℝ (Fin d),
      (∀ i ∈ S, ∃ r, 0 < w i r ∧ y i = toLp 2 (v i r)) ∧
      finrank ℝ (sp y S) = q ∧ ((1 / 2 : ℝ) ^ q) ^ 2 ≤ (gramOn y S).det := by
  intro q
  have dim (S : Finset (Fin d)) (y : Fin d → EuclideanSpace ℝ (Fin d)) (n : ℕ)
      (hg : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (gramOn y S).det) :
      finrank ℝ (sp y S) = S.card := by
    have hne := (lt_of_lt_of_le (by positivity : 0 < ((1 / 2 : ℝ) ^ n) ^ 2) hg).ne'
    exact (finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero hne)).trans
      (Fintype.card_coe S)
  suffices build : ∀ n : ℕ, n ≤ q → ∃ S ⊆ E, S.card = n ∧
      ∃ y : Fin d → EuclideanSpace ℝ (Fin d),
        (∀ i ∈ S, ∃ r, 0 < w i r ∧ y i = toLp 2 (v i r)) ∧
        ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (gramOn y S).det by
    obtain ⟨S, hS, hs, y, hy, hg⟩ := build q le_rfl
    exact ⟨S, hS, hs, y, hy, (dim S y q hg).trans hs, hg⟩
  intro n hn
  induction n with
  | zero => exact ⟨∅, empty_subset _, rfl, 0, by simp, by simp [Matrix.det_isEmpty]⟩
  | succ n ih =>
    obtain ⟨S, hS, hs, y, hy, hg⟩ := ih (Nat.le_of_succ_le hn)
    let J := E \ S
    let W := sp y S
    have hn' : (n : ℝ) < E.card / 64 := Nat.lt_ceil.mp hn
    have hJ : (J.card : ℝ) = E.card - (n : ℝ) := by
      rw [show J = E \ S from rfl, card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS), hs]
    have hW : finrank ℝ W = n := (dim S y n hg).trans hs
    have hstep : ∃ i ∈ J, ∃ r, 0 < w i r ∧
        1 / 2 ≤ ‖Wᗮ.starProjection (toLp 2 (v i r))‖ := by
      by_contra! hbad
      have hlow := residual_trace_lower hw hsum htr htotal J W
      have hh (i) (hi : i ∈ J) :
          ∑ r, w i r * ‖Wᗮ.starProjection (toLp 2 (v i r))‖ ^ 2 ≤ 1 / 4 := by
        calc
          _ ≤ ∑ r, w i r * (1 / 2 : ℝ) ^ 2 := by
            refine sum_le_sum fun r _ => ?_
            rcases (hw i r).eq_or_lt with hr | hr
            · simp only [← hr, zero_mul, le_refl]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hbad i hi r hr).le _) hr.le
          _ ≤ 1 * (1 / 2 : ℝ) ^ 2 := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hmass i) (sq_nonneg _)
          _ = 1 / 4 := by norm_num
      have h := hlow.trans (sum_le_sum hh)
      rw [sum_const, nsmul_eq_mul, hW, hJ] at h
      have he : (1 : ℝ) ≤ E.card := by
        have he' : (0 : ℝ) < E.card := by linarith only [hn', Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp he')
      linarith only [h, hn', hε, he]
    obtain ⟨i, hi, r, hr, hres⟩ := hstep
    obtain ⟨hiE, fresh⟩ := mem_sdiff.mp hi
    let Y := Function.update y i (toLp 2 (v i r))
    have hold (j) (hj : j ∈ S) : Y j = y j :=
      Function.update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj)) _ _
    have hfun : (fun j : S => Y j.val) = (fun j : S => y j.val) :=
      funext fun j => hold j j.property
    refine ⟨insert i S, insert_subset hiE hS, by rw [card_insert_of_notMem fresh, hs], Y, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨r, hr, Function.update_self _ _ _⟩
      · rw [hold j hj]; exact hy j hj
    · have hsp : sp Y S = W := by unfold W sp; rw [hfun]
      have hgram : gramOn Y S = gramOn y S := by unfold gramOn; rw [hfun]
      rw [det_gramOn_insert Y fresh, hsp, hgram, show Y i = _ from Function.update_self _ _ _,
        pow_succ' _ n, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hres _) hg (sq_nonneg _) (sq_nonneg _)

/-- The optimizers, dimension budget and selected positive-mass rows belong
    to the same configuration. The final inequality is the log-radius credit
    for the deleted colors. -/
def HasNarrowData (x : ℝ) (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
    let b := exp (-x / 8) / d
    ∃ H : Fin d → Matrix (Fin d) (Fin d) ℝ, ∃ hH : ∀ i, (H i).PosSemidef,
      let l := fun i => weakCount (hH i).isHermitian b
      let E := univ.filter fun i => (d : ℝ) / 16 < l i
      let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian b
      ∃ hP : P.IsHermitian,
        let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
        let q := ⌈(E.card : ℝ) / 64⌉₊
        (∀ i, let T := (fun y : EuclideanSpace ℝ (Fin d) => vecMulVec y.ofLp y.ofLp) '' K i
              H i ∈ convexHull ℝ T ∧
              IsMaxOn (fun B => log (B + b • 1).det) (convexHull ℝ T) (H i) ∧
              ∀ y ∈ K i + closedBall 0 (exp (-x)), ‖y‖ ≤ 1 + exp (-x) ∧
                ‖(thinProjector (hH i).isHermitian b).toEuclideanLin y‖ ≤ 3 * exp (-x / 16)) ∧
        x * (∑ i, (l i : ℝ)) ≤ 48 * d ^ 2 ∧
        x * max E.card ℓ ≤ 768 * d ∧
        (1536 ≤ x → ∀ s : ℝ, 1 ≤ s → (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card) ∧
        ∃ S ⊆ E, S.card = q ∧ ∃ y : Fin d → EuclideanSpace ℝ (Fin d),
          (∀ i ∈ S, ∃ r, 0 < w i r ∧ y i = toLp 2 (v i r)) ∧
          finrank ℝ (sp y S) = q ∧ ((1 / 2 : ℝ) ^ q) ^ 2 ≤ (gramOn y S).det ∧
          ∑ i ∈ S, log (enlargedRadius (K i) x) ≤ q * (2 - x / 256)

/-- Starting with compact colors and the unchanged row laws, choose the moments,
    count both exceptional sets and fix the narrow rows for those same moments. -/
theorem exists_narrow_data (hd : 0 < d) (hx : 0 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (hw : ∀ i r, 0 ≤ w i r) (hmass : ∀ i, ∑ r, w i r ≤ 1)
    (hv : ∀ i r, 0 < w i r → toLp 2 (v i r) ∈ K i)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32) :
    HasNarrowData x w v K := by
  unfold HasNarrowData
  intro b
  obtain ⟨H, hH, h⟩ := exists_thin_moments (w := w) (v := v) hx K hc hn hK
  obtain ⟨hP, hsmall, hl, _, _, hp, hroom⟩ :=
    thin_dimension_bounds hd hx K hc hn hH (fun i => (h i).2.2.1) hF
  let E := univ.filter fun i => (d : ℝ) / 16 < weakCount (hH i).isHermitian b
  have htr (i) : (rowMoment w v i).trace ≤ 1 := by
    rw [rowMoment, trace_sum]
    refine (sum_le_sum fun r _ => ?_).trans (hmass i)
    rw [trace_smul, smul_eq_mul, trace_vecMulVec]
    rcases (hw i r).eq_or_lt with hr | hr
    · rw [← hr, zero_mul]
    have hnorm := real_inner_self_eq_norm_sq (toLp 2 (v i r))
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at hnorm
    rw [hnorm]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _) (hK i _ (hv i r hr)))
  obtain ⟨S, hS, hs, y, hy, hdim, hg⟩ := exists_narrow_rows hw hmass hsum htr htotal hε E
  refine ⟨H, hH, hP, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩, hl, hp, hroom,
    S, hS, hs, y, hy, hdim, hg, ?_⟩
  have hb := sum_le_sum (s := S) fun i hi => hsmall i (hS hi)
  rw [sum_const, nsmul_eq_mul, hs] at hb
  exact hb

end PachSelection

end
