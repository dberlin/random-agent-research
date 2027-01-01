module

public import PachRefineMomentBodies

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric WithLp Finset Module MeasureTheory
open scoped Pointwise
variable {d : ℕ} {κ : Fin d → Type*} {y : ∀ i, κ i → Vec d} {δ x f l : ℝ}

lemma radius_range {i} (hd : 0 < d) (dp : 0 < δ) (zero : 0 ∈ body y i)
    (unit : ∀ v ∈ body y i, ‖v‖ ≤ 1) [∀ i, Fintype (κ i)] :
    δ ≤ radius y δ i ∧ radius y δ i ≤ 1+δ := by
  let D := body y i + closedBall 0 δ
  have lower : closedBall 0 δ ⊆ D := fun z hz => ⟨0,zero,z,hz,zero_add _⟩
  have upper : D ⊆ closedBall 0 (1+δ) := by
    rintro _ ⟨v,hv,w,hw,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hw ⊢
    exact (norm_add_le _ _).trans (add_le_add (unit v hv) hw)
  have low := measureReal_mono (μ := volume) lower
    ((body_compact y i).add (isCompact_closedBall _ _)).measure_lt_top.ne
  have high := measureReal_mono (μ := volume) upper measure_closedBall_lt_top.ne
  rw [volume_real_closedBall_eq_kappa _ dp.le,finrank_euclideanSpace_fin] at low
  rw [volume_real_closedBall_eq_kappa _ (by positivity),finrank_euclideanSpace_fin] at high
  have p := ballKappa_pos hd
  have lo : δ^d ≤ volume.real D/ballKappa d := (le_div_iff₀ p).mpr ((mul_comm _ _).le.trans low)
  have hi : volume.real D/ballKappa d ≤ (1+δ)^d := (div_le_iff₀ p).mpr (high.trans_eq (mul_comm _ _))
  have eq (t : ℝ) (ht : 0 ≤ t) : (t^d)^(1/(d:ℝ)) = t := by
    rw [← rpow_natCast_mul ht,mul_one_div_cancel (by positivity),Real.rpow_one]
  exact ⟨(eq δ dp.le).symm.le.trans (Real.rpow_le_rpow (by positivity) lo (by positivity)),
    (Real.rpow_le_rpow (div_nonneg measureReal_nonneg p.le) hi (by positivity)).trans_eq
      (eq _ (by positivity))⟩

structure Window (y : ∀ i, κ i → Vec d) (x f l : ℝ) : Prop where
  xp : 0 < x
  fp : 1/8 ≤ f
  fu : f ≤ 1
  lp : 1/16 ≤ l
  lf : l ≤ f
  low : ∀ i, exp (-x) ≤ radius y (exp (-x)) i
  high : ∀ i, radius y (exp (-x)) i ≤ 1+exp (-x)
  pay : -(d:ℝ) ≤ paidLog y (exp (-x)) f

namespace Window
variable (w : Window y x f l)
include w

lemma pos (i) : 0 < radius y (exp (-x)) i := (exp_pos _).trans_le (w.low i)

lemma rad_log (i) : -x ≤ log (radius y (exp (-x)) i) ∧
    log (radius y (exp (-x)) i) ≤ exp (-x) := by
  have h := log_le_log (exp_pos _) (w.low i)
  rw [log_exp] at h
  exact ⟨h,(log_le_sub_one_of_pos (w.pos i)).trans (sub_le_iff_le_add'.mpr (w.high i))⟩

lemma floor_log (i) : log (floorRadius y (exp (-x)) f i) =
    max (log (radius y (exp (-x)) i)) (-f*x) := by
  have eq : log ((exp (-x))^f) = -f*x := by rw [log_rpow (exp_pos _),log_exp]; ring
  have hp : 0 < (exp (-x))^f := by positivity
  unfold floorRadius
  rw [← eq]
  rcases le_total (radius y (exp (-x)) i) ((exp (-x))^f) with h|h
  · rw [max_eq_right h,max_eq_right (log_le_log (w.pos i) h)]
  rw [max_eq_left h,max_eq_left (log_le_log hp h)]

lemma lower_log : -16*(d:ℝ) ≤ ∑ i, log (radius y (exp (-x)) i) := by
  have one (i) : log (floorRadius y (exp (-x)) f i) ≤ f*log (radius y (exp (-x)) i)+1 := by
    obtain ⟨lo,hi⟩ := w.rad_log i
    have fp : 0 ≤ f := by linarith only [w.fp]
    rw [w.floor_log]
    refine max_le ?_ ?_
    · have hi' := hi.trans (exp_le_one_iff.mpr (neg_nonpos.mpr w.xp.le))
      linarith only [fp,mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr w.fu)]
    linarith only [mul_le_mul_of_nonneg_left lo fp]
  have h := w.pay.trans (sum_le_sum (s := univ) (fun i _ => one i))
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by linarith only [w.fp] : 0 < f)
  linarith only [h,mul_le_mul_of_nonneg_right w.fp (Nat.cast_nonneg (α := ℝ) d)]

lemma narrow_count : x*(narrow y (exp (-x)) l).card ≤ 32*d := by
  let δ := exp (-x)
  have le : (narrow y δ l).card * (l*x) ≤ ∑ i, (1-log (floorRadius y δ f i)) := by
    have eq : ((narrow y δ l).card:ℝ)*(l*x) = ∑ _i ∈ narrow y δ l, l*x := by rw [sum_const,nsmul_eq_mul]
    rw [eq]
    refine (sum_le_sum (g := fun i => 1-log (floorRadius y δ f i)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro i hi
      have r := log_le_log (w.pos i) (mem_filter.mp hi).2.le
      rw [log_rpow (exp_pos _),log_exp] at r
      rw [w.floor_log,le_sub_comm]
      exact max_le (by linarith only [r]) (by linarith only [mul_le_mul_of_nonneg_right w.lf w.xp.le])
    intro i _ _
    rw [sub_nonneg,w.floor_log]
    exact max_le ((w.rad_log i).2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr w.xp.le)))
      (by linarith only [mul_nonneg (by linarith only [w.fp] : 0 ≤ f) w.xp.le])
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  have pay := w.pay
  unfold paidLog at pay
  dsimp only [δ] at le
  linarith only [pay,le,mul_le_mul_of_nonneg_right w.lp
    (mul_nonneg w.xp.le (Nat.cast_nonneg (α := ℝ) (narrow y (exp (-x)) l).card))]

end Window
end PachSelection.Refine
