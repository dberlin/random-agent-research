module

public import PachRefineMomentAverage

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {A : Mat d} {H : Fin d → Mat d} {δ : ℝ} {w : Vec d}

def meanDiag (h : A.IsHermitian) (H : Fin d → Mat d) (S : Finset (Fin d)) (w : Vec d)
    (j : Fin d) := ∑ i ∈ S, coords h H j i*w i

lemma sat_log {t : ℝ} (hp : 0 < t) : log t-t ≤ log (min 1 t) := by
  rcases le_total 1 t with h|h
  · rw [min_eq_left h,log_one]
    linarith only [log_le_sub_one_of_pos hp]
  rw [min_eq_right h]
  exact sub_le_self _ hp.le

lemma mean_log (hd : 0 < d) (h : A.IsHermitian) (psd : ∀ i, (H i).PosSemidef)
    (tr : ∀ i, (H i).trace ≤ 1) (dp : 0 < δ) (du : δ ≤ 1) (S : Finset (Fin d))
    (wp : ∀ i, 0 < w i) (mass : ∑ i ∈ S, w i = (d:ℝ))
    {price : ℝ} (low : ∀ i ∈ S, price ≤ log (ridge (H i) δ).det) :
    price-2*d ≤ ∑ j, log (min 1 (meanDiag h H S w j+δ^2)) := by
  let v j i := (d:ℝ)*coords h H j i+δ^2
  let g := meanDiag h H S w
  have dn : (0:ℝ) < d := by positivity
  have vp (j i) : 0 < v j i := add_pos_of_nonneg_of_pos
    (mul_nonneg dn.le (coords_nn h psd _ _)) (sq_pos_of_pos dp)
  have gp (j) : 0 ≤ g j := sum_nonneg fun i _ => mul_nonneg (coords_nn h psd _ _) (wp i).le
  have eq (j) : (∑ i ∈ S, w i/d*v j i) = g j+δ^2 := by
    have one i : w i/d*v j i = coords h H j i*w i+(w i/d)*δ^2 := by
      unfold v
      rw [mul_add,← mul_assoc,div_mul_cancel₀ _ dn.ne',mul_comm (w i)]
    simp_rw [one]
    unfold g meanDiag
    rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,mass,div_self dn.ne',one_mul]
  have lower := sum_log_lower hd S w v wp mass vp (fun i hi => (low i hi).trans (coords_price h H i (psd i) dp))
  simp_rw [eq] at lower
  have trace : ∑ j, g j ≤ d := by
    unfold g meanDiag
    rw [sum_comm]
    refine (sum_le_sum ?_).trans_eq mass
    intro i _
    rw [← Finset.sum_mul,coords_trace]
    exact mul_le_of_le_one_left (wp i).le (tr i)
  have cap : ∑ j, (g j+δ^2) ≤ 2*d := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    have sq : δ^2 ≤ 1 := pow_le_one₀ dp.le du
    linarith only [trace,mul_le_mul_of_nonneg_left sq dn.le]
  have sat := sum_le_sum (s := univ) fun j _ => sat_log (add_pos_of_nonneg_of_pos (gp j) (sq_pos_of_pos dp))
  rw [sum_sub_distrib] at sat
  exact (sub_le_sub lower cap).trans sat

variable {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x l τ : ℝ} {T M : Fin d → Mat d} {P : Fin d → Map d}

lemma Lists.nonnarrow_log (h : Lists Q y L (exp (-x))) (hd : 0 < d) (xp : 0 ≤ x)
    (tiny : 10*exp (-x)^2 < 1)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (a : A.IsHermitian) (wp : ∀ i, 0 < w i)
    (mass : ∑ i ∈ (narrow y (exp (-x)) l)ᶜ, w i = (d:ℝ)) :
    -2*l*d*x-4*d ≤ ∑ j, log (min 1 (meanDiag a H (narrow y (exp (-x)) l)ᶜ w j+exp (-x)^2)) := by
  have tr (i) := (cover_moments (h.dom i) (metric i).moment).trace (h.tr i)
  refine (show -2*l*d*x-4*d = (-2*l*d*x-2*d)-2*d by ring).le.trans
    (mean_log hd a (fun i => (metric i).psd) tr (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr xp))
      _ wp mass ?_)
  intro i hi
  have le : (exp (-x))^l ≤ radius y (exp (-x)) i := le_of_not_gt fun lt =>
    mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,lt⟩)
  have p := log_le_log (by positivity) le
  rw [log_rpow (exp_pos _),log_exp] at p
  refine le_trans ?_ (ridge_logdet hd (body_compact y i) ⟨0,h.body_zero tiny i⟩
    (metric i).psd (metric i).optimal)
  change _ ≤ 2*d*log (radius y (exp (-x)) i)-2*d
  linarith only [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) d)]

end PachSelection.Refine
