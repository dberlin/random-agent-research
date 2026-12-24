module

public import PacketScale

@[expose] public section
namespace GeodesicConsensus
open Finset Real Reference
open scoped Classical
noncomputable section

namespace Growing

/-- Common rate for all real moments; H is the distance between forced layers. -/
def rate (R H p : ℝ) := R ^ ((5:ℝ)/6) * H ^ ((2:ℝ)/3) * (H+p) ^ ((1:ℝ)/6)

lemma sixth {R H p : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ H) (hp : 0 ≤ p) :
    rate R H p ^ 6 = R^5 * H^4 * (p+H) := by
  unfold rate
  rw [mul_pow,mul_pow,← rpow_mul_natCast hr,← rpow_mul_natCast hh,
    ← rpow_mul_natCast (add_nonneg hh hp)]
  norm_num [add_comm p H]

lemma rate_pos {R H p : ℝ} (hr : 0 < R) (hh : 0 < H) (hp : 0 < p) :
    0 < rate R H p := by unfold rate; positivity

lemma mono {R R' H H' p : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ H) (hp : 0 ≤ p)
    (r : R ≤ R') (h : H ≤ H') : rate R H p ≤ rate R' H' p := by
  have hr' := hr.trans r
  have hh' := hh.trans h
  unfold rate; gcongr

variable {K : Type} [Fintype K] {w r s j : ℕ} {p : ℝ}

lemma cap (g : Word K → ℝ) (hw : w ≤ Fintype.card K) (hp : 1 ≤ p) {C : ℝ}
    (hc : 0 ≤ C) (nn : ∀ x, 0 ≤ g x) (ub : ∀ x, g x ≤ C) :
    (layerMean w (fun x => g x ^ p)) ^ (1/p) ≤ C := by
  have pp : 0 < p := by linarith
  have card : (0:ℝ) < (layer K w).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty hw))
  have bound : layerMean w (fun x => g x ^ p) ≤ C^p := by
    rw [layerMean,div_le_iff₀ card,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => rpow_le_rpow (nn x) (ub x) pp.le
  have n : 0 ≤ layerMean w (fun x => g x ^ p) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (nn x) _) card.le
  have out := rpow_le_rpow n bound (show 0 ≤ 1/p by positivity)
  rwa [← rpow_mul hc,mul_one_div_cancel pp.ne',rpow_one] at out

/-- Uniform in the table and in the free layer. No small-scale or rounding
assumptions, and no loss for real exponents above the dimension. -/
theorem free [DecidableEq K] (F : Word K → Bool) (band : Band F r s)
    (size : Fintype.card K = 2*r+s) (hr : 1 ≤ r) (hs : s ≤ r) (offset : j ≤ s) (hp : 1 ≤ p) :
    Moments.lp F (r+j) p ≤ 265 * rate r ((s:ℝ)+2) p := by
  let H := (s:ℝ)+2
  let A := rate r H p
  let t := (r:ℝ)/A
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have pp : 0 < p := by linarith
  have hh : 0 < H := by unfold H; positivity
  have ap : 0 < A := rate_pos rp hh pp
  have tp : 0 < t := div_pos rp ap
  have prod : t*A = r := div_mul_cancel₀ _ ap.ne'
  change Moments.lp F (r+j) p ≤ 265*A
  by_cases ht : 8 ≤ t
  · have scale : (r:ℝ) = ((s:ℝ)+2)^4*(p+(s+2))*t^6 := by
      change (r:ℝ) = H^4*(p+H)*((r:ℝ)/rate r H p)^6
      rw [div_pow,sixth rp.le hh.le pp.le]
      field_simp
    obtain ⟨a,b,P,room,hb,capacity,fit,used,al,bu⟩ := PacketScale.slots hp ht scale
    have cost := PacketScale.optimize hr hs size hp ht scale used al bu
    refine (packet_bound F band size offset room hb capacity fit hp).trans ?_
    apply (mul_le_mul_iff_right₀ tp).mp
    linarith only [cost,prod]
  · have small : (r:ℝ) ≤ 8*A := by linarith [mul_le_mul_of_nonneg_right (le_of_not_ge ht) ap.le]
    have card : (Fintype.card K : ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast (show Fintype.card K ≤ 3*r by omega)
    refine (cap (fun x => (deficit F x : ℝ)) (w := r+j) (by omega) hp (C := Fintype.card K)
      (by positivity) (fun _ => by positivity) (fun _ => Nat.cast_le.mpr (Nat.sub_le _ _))).trans ?_
    linarith

end Growing
end
end GeodesicConsensus
