module

public import PachRefineVolumeFiber
public import PachRefineMomentBodies

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric WithLp Finset Module MeasureTheory
open scoped Pointwise
variable {d : ℕ}

lemma shadow_bound (W : Plane d) (D : Set (Space d)) (cap : ∀ z ∈ D, ‖z‖ ≤ 2) :
    volume.real (Wᗮ.orthogonalProjectionOnto '' D) ≤
      ballKappa (d-finrank ℝ W) * 2^(d-finrank ℝ W) := by
  have dim : finrank ℝ Wᗮ = d-finrank ℝ W := by
    have h := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    omega
  have sub : Wᗮ.orthogonalProjectionOnto '' D ⊆ closedBall 0 2 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (Wᗮ.norm_orthogonalProjectionOnto_apply_le z).trans (cap z hz)
  exact (measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne).trans_eq
    (by rw [volume_real_closedBall_eq_kappa _ (by norm_num),dim])

lemma jac_volume (hd : 0 < d) (Y : Fin d → Space d) (S : Finset (Fin d)) (P : Map d)
    (pos : 0 < (gramOn Y S).det) (large : ∀ v, ‖v‖ ≤ ‖P v‖)
    (D : Set (Space d)) (cap : ∀ z ∈ D, ‖z‖ ≤ 2) (bound : ∀ z ∈ D, ‖P z‖ ≤ 3) :
    volume.real D / ballKappa d ≤ 4^d * exp (-(log (jac P Y S)-log (gramOn Y S).det)/2) := by
  have kd := ballKappa_pos hd
  rw [div_le_iff₀ kd]
  rcases S.eq_empty_or_nonempty with rfl | ne
  · have sub : D ⊆ closedBall 0 4 := fun z hz => mem_closedBall.mpr (by
      rw [dist_zero_right]; exact (cap z hz).trans (by norm_num))
    have h := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
    rw [volume_real_closedBall_eq_kappa _ (by norm_num),finrank_euclideanSpace_fin] at h
    simpa [jac,gramOn,mul_comm] using h
  have q := card_pos.mpr ne
  have dim := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have shadow := shadow_bound (sp Y S) D cap
  rw [span_dim Y S pos] at shadow
  have raw := (fiber Y S P q pos large D bound).trans
    (mul_le_mul_of_nonneg_left shadow (mul_nonneg (ballKappa_pos q).le (exp_pos _).le))
  have eq (a b : ℝ) : exp (S.card*log 3-(a-b)/2) = 3^S.card*exp (-(a-b)/2) := by
    rw [sub_eq_add_neg,← neg_div,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 3)]
  rw [eq] at raw
  have k := ballKappa_prod_le S.card (d-S.card) (r := 3) (s := 2) (R := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.add_sub_of_le dim] at k
  have scaled := mul_le_mul_of_nonneg_right k
    (exp_pos (-(log (jac P Y S)-log (gramOn Y S).det)/2)).le
  refine raw.trans (le_trans (le_of_eq ?_) (scaled.trans_eq ?_))
  · ring
  ring

lemma jac_ceiling (hd : 0 < d) (Y : Fin d → Space d) (S : Finset (Fin d)) (P : Map d)
    (pos : 0 < (gramOn Y S).det) (small : (gramOn Y S).det ≤ 1) (large : ∀ v, ‖v‖ ≤ ‖P v‖)
    {K : Set (Space d)} (hc : IsCompact K) (hn : K.Nonempty) (unit : ∀ v ∈ K, ‖v‖ ≤ 1)
    {x : ℝ} (xp : 0 ≤ x) (image : ∀ z ∈ K + closedBall 0 (exp (-x)), ‖P z‖ ≤ 3) :
    log (jac P Y S) ≤ 4*d-2*d*log (enlargedRadius K x) := by
  let D := K + closedBall 0 (exp (-x))
  have cap : ∀ z ∈ D, ‖z‖ ≤ 2 := by
    rintro _ ⟨v,hv,w,hw,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hw
    exact (norm_add_le _ _).trans ((add_le_add (unit v hv)
      (hw.trans (exp_le_one_iff.mpr (neg_nonpos.mpr xp)))).trans_eq (by norm_num))
  have dp : (0:ℝ) < d := by positivity
  have vol : 0 < volume.real D / ballKappa d := by
    refine lt_of_le_of_ne (div_nonneg measureReal_nonneg (ballKappa_pos hd).le) ?_
    intro eq
    have h := enlargedRadius_pos hd hc hn x
    change 0 < (volume.real D / ballKappa d) ^ (1 / (d:ℝ)) at h
    rw [← eq,Real.zero_rpow (by positivity)] at h
    exact lt_irrefl _ h
  have h := log_le_log vol (jac_volume hd Y S P pos large D cap image)
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at h
  have z : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ 4*d-2*d*log ((volume.real D/ballKappa d)^(1/(d:ℝ)))
  rw [log_rpow vol,mul_assoc 2 (d:ℝ),← mul_assoc (d:ℝ),mul_one_div_cancel dp.ne',one_mul]
  linarith only [h,mul_le_mul_of_nonneg_left z dp.le,log_nonpos pos.le small]

end PachSelection.Refine
