module

public import PachNarrowGain

/-! # Simultaneous projection gain for the high-overlap branch -/

@[expose] public section
namespace PachSelection

open Matrix Finset Module MeasureTheory Metric Real WithLp
open scoped InnerProductSpace Pointwise ENNReal

variable {d q p : ℕ} {x : ℝ}

/-- The residual bound also controls the reciprocal factor occurring once for
    each good incidence in a translated fiber. -/
theorem forcing_residual_bound (hd : 0 < d) (hx : 10000000000 ≤ x)
    (hlarge : (d : ℝ) * exp (-(x / 1000000000)) ≤ p) :
    exp (-(x / 1000000000)) ≤ √((p : ℝ) / d) / 32 := by
  let s := x / 1000000000
  have h10 : 10 ≤ s := by unfold s; linarith only [hx]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he : 32 ≤ exp (s / 2) := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num) h2 5
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h.trans (exp_le_exp.mpr (by linarith only [h10]))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
  refine le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le) ?_
  apply Real.le_sqrt_of_sq_le
  change (exp (-s) * exp (s / 2)) ^ 2 ≤ _
  rw [sq, ← exp_add, ← exp_add, show -s + s / 2 + (-s + s / 2) = -s by ring,
    le_div_iff₀ hd', mul_comm]
  exact hlarge

/-- Combining the two balls before bounding either volume avoids any
    restrictions on the dimensions, including `a=0` and `a=q`. -/
theorem forcing_fiber_cost (hq : 0 < q) (hx : 0 ≤ x) {a : ℕ} (ha : a ≤ q)
    {t : ℝ} (ht : exp (-(x / 1000000000)) ≤ t) :
    ballKappa (q - a) * (1 + exp (-x)) ^ (q - a) * ballKappa a *
      (3 * exp (-x / 16) / t) ^ a ≤ ballKappa q * exp (2 * q - a * x / 32) := by
  have hR : 1 + exp (-x) ≤ 2 := by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  have h := ballKappa_prod_le (q - a) a (r := 1 + exp (-x)) (s := 3) (R := 4)
    (by positivity) (by norm_num) (by norm_num) (by
      linarith only [pow_le_pow_left₀ (by positivity) hR 2])
  rw [Nat.sub_add_cancel ha, ← mul_assoc] at h
  have ht' := (exp_pos _).trans_le ht
  have hρ : exp (-x / 16) / t ≤ exp (-x / 32) := by
    rw [div_le_iff₀ ht']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith only [hx]
  rw [mul_div_assoc, mul_pow, ← mul_assoc _ (3 ^ a)]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (exp (-x / 16) / t) ^ a)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ballKappa_pos hq).le
  have h4 : 4 ≤ exp 2 := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [h2]
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) h4 q)
    (pow_le_pow_left₀ (by positivity) hρ a) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

variable {ι : Fin d → Type*} {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}

/-- The selected rows and the projected bodies use the very same span. -/
theorem simultaneous_forcing_bonus (hd : 0 < d) (hx : 10000000000 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (hp : x * p ≤ 768 * d) (hlarge : (d : ℝ) * exp (-(x / 1000000000)) ≤ p)
    {H : Fin d → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ i, (H i).PosSemidef)
    (hD : ∀ i, ∀ y ∈ K i + closedBall 0 (exp (-x)), ‖y‖ ≤ 1 + exp (-x) ∧
      ‖(thinProjector (hH i).isHermitian (exp (-x / 8) / d)).toEuclideanLin y‖ ≤
        3 * exp (-x / 16))
    {S : Finset (Fin d)} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {a : Fin d → ℕ}
    (f : ForcedRows w v (fun i => thinProjector (hH i).isHermitian (exp (-x / 8) / d))
      (√((p : ℝ) / d) / 32) S W a) (hs : S.card = ⌈(p : ℝ) / 64⌉₊) :
    ∃ y : Fin d → EuclideanSpace ℝ (Fin d),
      (∀ i ∈ S, ∃ r, 0 < w i r ∧ y i = toLp 2 (v i r)) ∧
      finrank ℝ (sp y S) = S.card ∧ 0 < (gramOn y S).det ∧
      log (∏ i, enlargedRadius (K i) x) + p * x / 10000000 ≤
        log (√(gramOn y S).det) + projectedLog K x S (sp y S) := by
  have hx' : 0 ≤ x := by linarith only [hx]
  obtain ⟨hq, hqp, hqd, hlo, hlog⟩ := forcing_count_bounds hd (by linarith only [hx]) hp hlarge hs
  let q := (S.card : ℝ)
  have hq' : 0 < q := by unfold q; positivity
  have hd' : 0 < (d : ℝ) := by positivity
  have hN : 0 < (d : ℝ) - q := sub_pos.mpr (by unfold q; exact_mod_cast (show S.card < d by omega))
  have h2 : 2 * q ≤ d := by unfold q; exact_mod_cast hqd
  have h2048 : 2048 * S.card ≤ d := by
    have hqp' : q ≤ p := by unfold q; exact_mod_cast hqp
    have hr : 2048 * q ≤ d := by
      linarith only [hp, hqp', mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) p),
        Nat.cast_nonneg (α := ℝ) p]
    unfold q at hr
    exact_mod_cast hr
  have ht := forcing_residual_bound hd hx hlarge
  have ht' := (exp_pos _).trans_le ht
  obtain ⟨y, τ, G, hy⟩ := f.history
  have hgram := (hy.grams ht'.le).1
  refine ⟨y, hy.chosen, hy.span_eq ▸ f.dimension, lt_of_lt_of_le (by positivity) hgram, ?_⟩
  rw [hy.span_eq]
  have hdet : q * (-(x / 1000000000)) ≤ log (√(gramOn y S).det) := by
    have hu := (pow_le_pow_left₀ (exp_pos _).le ht S.card).trans (Real.le_sqrt_of_sq_le hgram)
    simpa only [log_pow, log_exp] using Real.log_le_log (by positivity) hu
  have hproject := projectedLog_lower S hq hqd W K hc hn hF
    (fun i => 2 * q - a i * x / 32) (by
      intro i _
      have ha : a i ≤ S.card := (hy.count i).symm.trans_le (card_filter_le _ _)
      exact (f.volume_bounds ht' i _ (by positivity) (by positivity) (hD i)).1.trans
        (mul_le_mul_of_nonneg_right (forcing_fiber_cost hq hx' ha ht) measureReal_nonneg))
  have hfixed : ∑ i ∈ S, log (enlargedRadius (K i) x) ≤ 2 * q := by
    rw [mul_comm]
    refine le_trans (sum_le_card_nsmul _ _ 2 (fun i _ => ?_)) (by rw [nsmul_eq_mul])
    apply le_of_mul_le_mul_left _ hd'
    exact (thin_log_radius_le hd hx' (hH i) (hc i) (hn i) (hD i)).trans
      (by linarith only [show 0 ≤ x * (weakCount (hH i).isHermitian (exp (-x / 8) / d) : ℝ) by positivity])
  have hcharge : (d : ℝ) * (∑ i ∈ S, log (enlargedRadius (K i) x)) / (d - q) ≤ 4 * q := by
    rw [div_le_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_left hfixed hd'.le, mul_le_mul_of_nonneg_right h2 hq'.le]
  have hinc : q * d ≤ 2048 * ∑ i ∈ univ \ S, (a i : ℝ) := by
    unfold q
    exact_mod_cast f.incidences S h2048
  have hcost : (∑ i ∈ univ \ S, (2 * q - a i * x / 32)) / (d - q) ≤ 2 * q - q * x / 65536 := by
    rw [div_le_iff₀ hN, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
      Nat.cast_sub (show S.card ≤ d by omega), ← sum_div, ← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right hinc hx', mul_nonneg (sq_nonneg q) hx']
  have h64 := log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)
  linarith only [hproject, hcharge, hcost, hdet, mul_le_mul_of_nonneg_left hlog hq'.le,
    mul_le_mul_of_nonneg_left h64 hq'.le, mul_le_mul_of_nonneg_right hlo hx',
    mul_le_mul_of_nonneg_left hx hq'.le, hq']

end PachSelection
