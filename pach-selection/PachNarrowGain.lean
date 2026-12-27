module

public import PachNarrowDimension

/-! Slicing and the forcing bonus for narrow colors in §7.3. -/

@[expose] public section

namespace PachSelection

open Matrix Finset Module MeasureTheory Metric Real WithLp
open scoped InnerProductSpace Pointwise ENNReal

variable {d q p : ℕ} {x s : ℝ}

/-- Fit the product with radii `√(q/d)` and `√((d-q)/d)` inside the unit ball.
    The complementary factor costs at most `q/2` on the log scale. -/
theorem log_ballKappa_ratio_le (hq : 0 < q) (hqd : q < d) :
    log (ballKappa q) + log (ballKappa (d - q)) - log (ballKappa d) ≤
      (q : ℝ) / 2 * (1 + log ((d : ℝ) / q)) := by
  let n := d - q
  have hn : 0 < n := Nat.sub_pos_of_lt hqd
  have hd := hq.trans hqd
  have hq' : (0 : ℝ) < q := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have he : q + n = d := Nat.add_sub_of_le hqd.le
  have he' : (q : ℝ) + n = d := by exact_mod_cast he
  have h := ballKappa_prod_le q n (r := √((q : ℝ) / d)) (s := √((n : ℝ) / d))
    (R := 1) (by positivity) (by positivity) zero_le_one (by
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity), ← add_div, he',
        div_self hd'.ne', one_pow])
  rw [he, one_pow, mul_one] at h
  have hkq := ballKappa_pos hq
  have hkn := ballKappa_pos hn
  have hl := Real.log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul hkq.ne' (by positivity),
    log_mul hkn.ne' (by positivity), log_pow, log_pow, log_sqrt (by positivity),
    log_sqrt (by positivity), log_div hq'.ne' hd'.ne', log_div hn'.ne' hd'.ne'] at hl
  have hcost : (n : ℝ) * log ((d : ℝ) / n) ≤ q := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hd' hn')) hn'.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne', mul_one]
    linarith only [he']
  rw [log_div hd'.ne' hn'.ne'] at hcost
  rw [log_div hd'.ne' hq'.ne']
  change log (ballKappa q) + log (ballKappa n) - log (ballKappa d) ≤ _
  linarith only [hl, hcost]

theorem ballKappa_ratio_le (hq : 0 < q) (hqd : q < d) :
    ballKappa q * ballKappa (d - q) / ballKappa d ≤
      (exp 1 * d / q) ^ ((q : ℝ) / 2) := by
  have hd := hq.trans hqd
  have hkq := ballKappa_pos hq
  have hkn := ballKappa_pos (Nat.sub_pos_of_lt hqd)
  have hkd := ballKappa_pos hd
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) hkd.ne', log_mul hkq.ne' hkn.ne', log_rpow (by positivity),
    mul_div_assoc, log_mul (exp_pos _).ne' (by positivity), log_exp]
  exact log_ballKappa_ratio_le hq hqd

/-- The ordinary fiber bound for any bounded body, including its translates. -/
theorem projection_volume_bounds (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : 0 ≤ R) (hD : ∀ y ∈ D, ‖y‖ ≤ R) :
    let B := ballKappa (finrank ℝ W) * R ^ finrank ℝ W
    volume.real D ≤ B * volume.real (Wᗮ.orthogonalProjectionOnto '' D) ∧
      ∀ c : EuclideanSpace ℝ (Fin d), volume.real {u : W | c + (u : EuclideanSpace ℝ (Fin d)) ∈ D} ≤ B := by
  intro B
  let F := closedBall (0 : W) R
  have hF : volume.real F = B := volume_real_closedBall_eq_kappa W hR
  have hb (y) (hy : y ∈ D) : W.orthogonalProjectionOnto y ∈ F := by
    rw [show F = _ from rfl, mem_closedBall, dist_zero_right]
    exact (W.norm_orthogonalProjectionOnto_apply_le y).trans (hD y hy)
  rw [← hF]
  constructor
  · have hp : volume (Wᗮ.orthogonalProjectionOnto '' D) ≠ ∞ := by
      refine ne_of_lt ((measure_mono ?_).trans_lt
        (measure_closedBall_lt_top (x := (0 : Wᗮ)) (r := R)))
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (Wᗮ.norm_orthogonalProjectionOnto_apply_le y).trans (hD y hy)
    have h : volume D ≤ volume F * volume (Wᗮ.orthogonalProjectionOnto '' D) := by
      refine (measure_mono ?_).trans (volume_orthogonal_rectangle_le W F _)
      exact fun y hy => ⟨hb y hy, y, hy, rfl⟩
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top measure_closedBall_lt_top.ne hp) h
  · intro c
    apply ENNReal.toReal_mono measure_closedBall_lt_top.ne
    refine (measure_mono ?_).trans (measure_preimage_add volume (W.orthogonalProjectionOnto c) F).le
    intro u hu
    have h := hb _ hu
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
    exact h

/-- The normalized log volume after removing the colors in `S` and projecting
    off `W`. In applications `finrank ℝ W = S.card`. -/
noncomputable def projectedLog (K : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : ℝ)
    (S : Finset (Fin d)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑ i ∈ univ \ S, log (volume.real (Wᗮ.orthogonalProjectionOnto ''
    (K i + closedBall 0 (exp (-x)))) / ballKappa (d - S.card))) / ((d : ℝ) - S.card)

/-- A per-color slicing estimate, allowing different fiber savings on different
    colors. Positive projected volume follows from the bound, not an assumption. -/
theorem projected_volume_log_lower (hq : 0 < q) (hqd : q < d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hc : IsCompact K) (hn : K.Nonempty) {cost : ℝ}
    (hb : let D := K + closedBall 0 (exp (-x))
          volume.real D ≤ ballKappa q * exp cost * volume.real (Wᗮ.orthogonalProjectionOnto '' D)) :
    let D := K + closedBall 0 (exp (-x))
    let V := volume.real (Wᗮ.orthogonalProjectionOnto '' D)
    0 < V ∧ (d : ℝ) * log (enlargedRadius K x) ≤
      log (V / ballKappa (d - q)) + cost + q / 2 * (1 + log ((d : ℝ) / q)) := by
  intro D V
  have hd := hq.trans hqd
  have hkq := ballKappa_pos hq
  have hkn := ballKappa_pos (Nat.sub_pos_of_lt hqd)
  have hkd := ballKappa_pos hd
  have hd' : (0 : ℝ) < d := by positivity
  have hD : 0 < volume.real D := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro hz
    have h := enlargedRadius_pos hd hc hn x
    change 0 < (volume.real D / ballKappa d) ^ (1 / (d : ℝ)) at h
    rw [← hz, zero_div, Real.zero_rpow (by positivity)] at h
    exact lt_irrefl _ h
  change volume.real D ≤ ballKappa q * exp cost * V at hb
  have hv : 0 < V := pos_of_mul_pos_right (hD.trans_le hb) (by positivity)
  refine ⟨hv, ?_⟩
  have hl := Real.log_le_log hD hb
  rw [log_mul (by positivity) hv.ne', log_mul hkq.ne' (exp_pos _).ne', log_exp] at hl
  change (d : ℝ) * log ((volume.real D / ballKappa d) ^ (1 / (d : ℝ))) ≤ _
  rw [log_rpow (by positivity), ← mul_assoc, mul_one_div_cancel hd'.ne', one_mul,
    log_div hD.ne' hkd.ne', log_div hv.ne' hkn.ne']
  linarith only [hl, log_ballKappa_ratio_le hq hqd]

/-- Sum the slicing estimate before dividing by the surviving dimension.
    The loss from `F ≥ -d` is at most `2q` when at most half the rows are fixed. -/
theorem projectedLog_lower (S : Finset (Fin d)) (hq : 0 < S.card) (hqd : 2 * S.card ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (cost : Fin d → ℝ)
    (hb : ∀ i ∈ univ \ S, let D := K i + closedBall 0 (exp (-x))
          volume.real D ≤ ballKappa S.card * exp (cost i) *
            volume.real (Wᗮ.orthogonalProjectionOnto '' D)) :
    let q := (S.card : ℝ)
    log (∏ i, enlargedRadius (K i) x) -
      d * (∑ i ∈ S, log (enlargedRadius (K i) x)) / (d - q) -
      (∑ i ∈ univ \ S, cost i) / (d - q) - q / 2 * (5 + log (d / q)) ≤
      projectedLog K x S W := by
  intro q
  have hlt : S.card < d := by omega
  have hd := hq.trans hlt
  have hq' : 0 < q := by unfold q; positivity
  have hqd' : 2 * q ≤ d := by unfold q; exact_mod_cast hqd
  have hN : 0 < (d : ℝ) - q := by linarith
  have h := sum_le_sum (s := univ \ S) fun i hi =>
    (projected_volume_log_lower hq hlt W (hc i) (hn i) (hb i hi)).2
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, Nat.cast_sub hlt.le] at h
  have he : (∑ i ∈ univ \ S, log (enlargedRadius (K i) x)) +
      ∑ i ∈ S, log (enlargedRadius (K i) x) = log (∏ i, enlargedRadius (K i) x) := by
    rw [Real.log_prod (fun i _ => (enlargedRadius_pos hd (hc i) (hn i) x).ne')]
    exact sum_sdiff (subset_univ S)
  rw [eq_sub_of_add_eq he] at h
  rw [projectedLog, le_div_iff₀ hN, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hN.ne',
    div_mul_cancel₀ _ hN.ne']
  linarith only [h, mul_le_mul_of_nonneg_left hF hq'.le,
    mul_le_mul_of_nonneg_left hqd' hq'.le]

/-- Ordinary projection costs at most `q` in addition to the ball ratio. -/
theorem projectedLog_lower_of_bounded (S : Finset (Fin d)) (hq : 0 < S.card)
    (hqd : 2 * S.card ≤ d) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : finrank ℝ W = S.card) (hx : 0 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1) (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x)) :
    let q := (S.card : ℝ)
    log (∏ i, enlargedRadius (K i) x) -
      d * (∑ i ∈ S, log (enlargedRadius (K i) x)) / (d - q) -
      q / 2 * (7 + log (d / q)) ≤ projectedLog K x S W := by
  intro q
  have hlt : S.card < d := by omega
  have hN : 0 < (d : ℝ) - q := sub_pos.mpr (by unfold q; exact_mod_cast hlt)
  have hR : 1 + exp (-x) ≤ exp 1 := by
    linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hx), add_one_le_exp 1]
  refine le_trans ?_ (projectedLog_lower S hq hqd W K hc hn hF (fun _ => q) ?_)
  · rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ,
      Fintype.card_fin, Nat.cast_sub hlt.le, mul_comm ((d : ℝ) - S.card),
      mul_div_cancel_right₀ _ hN.ne']
    exact le_of_eq (by ring)
  · intro i _
    let D := K i + closedBall 0 (exp (-x))
    have hb : ∀ y ∈ D, ‖y‖ ≤ 1 + exp (-x) := by
      rintro _ ⟨y, hy, z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hz
      exact (norm_add_le _ _).trans (add_le_add (hK i y hy) hz)
    have h := (projection_volume_bounds W D (by positivity) hb).1
    rw [hW] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (ballKappa_pos hq).le) measureReal_nonneg)
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by positivity) hR S.card

/-- The integer count used in both large-exceptional-set branches. -/
theorem forcing_count_bounds (hd : 0 < d) (hx : 1536 ≤ x)
    (hp : x * p ≤ 768 * d) (hlarge : (d : ℝ) * exp (-s) ≤ p)
    (he : q = ⌈(p : ℝ) / 64⌉₊) :
    0 < q ∧ q ≤ p ∧ 2 * q ≤ d ∧ (p : ℝ) ≤ 64 * q ∧
      log ((d : ℝ) / q) ≤ s + log 64 := by
  have hd' : (0 : ℝ) < d := by positivity
  have hp' : (0 : ℝ) < p := (mul_pos hd' (exp_pos _)).trans_le hlarge
  have hlo : (p : ℝ) ≤ 64 * q := by
    rw [he]
    linarith only [Nat.le_ceil ((p : ℝ) / 64)]
  have hq' : (0 : ℝ) < q := by linarith only [hp', hlo]
  have hq : q ≤ p := by rw [he, Nat.ceil_le]; linarith only [hp']
  have h2p : 2 * (p : ℝ) ≤ d := by
    linarith only [hp, mul_le_mul_of_nonneg_right hx hp'.le]
  refine ⟨Nat.cast_pos.mp hq', hq, (Nat.mul_le_mul_left 2 hq).trans (by exact_mod_cast h2p),
    hlo, ?_⟩
  have hbound : (d : ℝ) / q ≤ exp s * 64 := by
    rw [div_le_iff₀ hq', mul_assoc, mul_comm]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s)] at hlarge
    exact hlarge.trans (mul_le_mul_of_nonneg_right hlo (exp_pos s).le)
  simpa only [log_mul (exp_pos _).ne' (by norm_num : (64 : ℝ) ≠ 0), log_exp] using
    Real.log_le_log (div_pos hd' hq') hbound

/-- For the actual span and Gram determinant, removal of the selected narrow
    colors pays every projection and determinant loss, including the ceiling. -/
theorem narrow_forcing_bonus (hd : 0 < d) (hx : 4096 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (hp : x * p ≤ 768 * d) (hlarge : (d : ℝ) * exp (-(x / 1000000000)) ≤ p)
    (S : Finset (Fin d)) (hs : S.card = ⌈(p : ℝ) / 64⌉₊)
    (y : Fin d → EuclideanSpace ℝ (Fin d)) (hdim : finrank ℝ (sp y S) = S.card)
    (hg : ((1 / 2 : ℝ) ^ S.card) ^ 2 ≤ (gramOn y S).det)
    (hfixed : ∑ i ∈ S, log (enlargedRadius (K i) x) ≤ S.card * (2 - x / 256)) :
    log (∏ i, enlargedRadius (K i) x) + p * x / 10000000 ≤
      log (√(gramOn y S).det) + projectedLog K x S (sp y S) := by
  obtain ⟨hq, _, hqd, hlo, hlog⟩ :=
    forcing_count_bounds hd (by linarith only [hx]) hp hlarge hs
  have hproj := projectedLog_lower_of_bounded S hq hqd _ hdim (by linarith only [hx]) K hc hn hK hF
  let q := (S.card : ℝ)
  have hq' : 0 < q := by unfold q; positivity
  have hN : 0 < (d : ℝ) - q :=
    sub_pos.mpr (by unfold q; exact_mod_cast (show S.card < d by omega))
  have hlog2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlog64 : log 64 ≤ 6 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    push_cast
    linarith only [hlog2]
  have hdet : -q ≤ log (√(gramOn y S).det) := by
    have h := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) ^ S.card)
      (Real.le_sqrt_of_sq_le hg)
    rw [log_pow, one_div, log_inv] at h
    linarith only [h, mul_le_mul_of_nonneg_left hlog2 hq'.le]
  have hcredit : (d : ℝ) * (∑ i ∈ S, log (enlargedRadius (K i) x)) / (d - q) ≤
      q * (2 - x / 256) := by
    rw [div_le_iff₀ hN]
    refine (mul_le_mul_of_nonneg_left hfixed (Nat.cast_nonneg d)).trans ?_
    have hu : q * (2 - x / 256) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq'.le (by linarith only [hx])
    rw [mul_comm (d : ℝ)]
    exact mul_le_mul_of_nonpos_left (sub_le_self _ hq'.le) hu
  have hroom : p * x / 10000000 ≤ q * (x / 256 - (x / 1000000000) / 2 - 10) := by
    linarith only [mul_le_mul_of_nonneg_right hlo (show 0 ≤ x by linarith only [hx]),
      mul_le_mul_of_nonneg_left hx hq'.le, hq']
  linarith only [hdet, hproj, hcredit, hroom, hq',
    mul_le_mul_of_nonneg_left hlog hq'.le, mul_le_mul_of_nonneg_left hlog64 hq'.le]

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {ε : ℝ}

/-- The branch test uses the chosen optimizers, and the gain uses the determinant
    and the orthogonal projection of the very same chosen rows. -/
def HasNarrowGain (x : ℝ) (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
    let b := exp (-x / 8) / d
    let s := x / 1000000000
    ∃ H : Fin d → Matrix (Fin d) (Fin d) ℝ, ∃ hH : ∀ i, (H i).PosSemidef,
      let l := fun i => weakCount (hH i).isHermitian b
      let E := univ.filter fun i => (d : ℝ) / 16 < l i
      let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian b
      ∃ hP : P.IsHermitian,
        let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
        let p := max E.card ℓ
        (∀ i, let T := (fun y : EuclideanSpace ℝ (Fin d) => vecMulVec y.ofLp y.ofLp) '' K i
              H i ∈ convexHull ℝ T ∧
              IsMaxOn (fun B => log (B + b • 1).det) (convexHull ℝ T) (H i) ∧
              ∀ y ∈ K i + closedBall 0 (exp (-x)), ‖y‖ ≤ 1 + exp (-x) ∧
                ‖(thinProjector (hH i).isHermitian b).toEuclideanLin y‖ ≤ 3 * exp (-x / 16)) ∧
        x * (∑ i, (l i : ℝ)) ≤ 48 * d ^ 2 ∧ x * p ≤ 768 * d ∧
        (1 ≤ s → (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card) ∧
        (p = E.card → (d : ℝ) * exp (-s) ≤ p →
          let q := ⌈(p : ℝ) / 64⌉₊
          ∃ S ⊆ E, S.card = q ∧ ∃ y : Fin d → EuclideanSpace ℝ (Fin d),
            (∀ i ∈ S, ∃ r, 0 < w i r ∧ y i = toLp 2 (v i r)) ∧
            finrank ℝ (sp y S) = q ∧ ((1 / 2 : ℝ) ^ q) ^ 2 ≤ (gramOn y S).det ∧
            log (∏ i, enlargedRadius (K i) x) + p * x / 10000000 ≤
              log (√(gramOn y S).det) + projectedLog K x S (sp y S))

/-- Choose the optimizers and the positive-mass rows from the original laws. -/
theorem exists_narrow_forcing_gain (hd : 0 < d) (hx : 4096 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (hw : ∀ i r, 0 ≤ w i r) (hmass : ∀ i, ∑ r, w i r ≤ 1)
    (hv : ∀ i r, 0 < w i r → toLp 2 (v i r) ∈ K i)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32) :
    HasNarrowGain x w v K := by
  unfold HasNarrowGain
  intro b scale
  have hx' : 0 ≤ x := by linarith only [hx]
  have hx'' : 1536 ≤ x := by linarith only [hx]
  have hdata := exists_narrow_data hd hx' K hc hn hK hF hw hmass hv hsum htotal hε
  unfold HasNarrowData at hdata
  obtain ⟨H, hH, hP, hopt, hl, hp, hroom, S, hSE, hs, y, hy, hdim, hg, hfixed⟩ := hdata
  refine ⟨H, hH, hP, hopt, hl, hp, hroom hx'' scale, ?_⟩
  intro he
  rw [he]
  intro hlarge
  refine ⟨S, hSE, hs, y, hy, hdim, hg, ?_⟩
  rw [he] at hp
  rw [← hs] at hg hfixed hdim
  exact narrow_forcing_bonus hd hx K hc hn hK hF hp hlarge S hs y hdim hg hfixed

end PachSelection

end
