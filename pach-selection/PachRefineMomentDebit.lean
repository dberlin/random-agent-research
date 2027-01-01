module

public import PachRefineMomentProject
public import PachRefineMomentOmitted

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x f l τ : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}
  {Y : Fin d → Space d} {I : Finset (Fin d)}

lemma Lists.metric_debit (h : Lists Q y L (exp (-x))) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (pick : chosen y I Y) (pos : 0 < (gramOn Y I).det) (i : Fin d) :
    log (jac (P i) Y I) ≤ I.card*x := by
  have hp := pos.trans_le (jac_lower (P i) (metric i).dual.large Y I)
  have cap : τ⁻¹ ≤ exp x := by
    simpa only [exp_neg,inv_inv] using inv_anti₀ (exp_pos _) tp
  have inj : Set.InjOn Fin.val (↑I : Set (Fin d)) := fun _ _ _ _ e => Fin.ext e
  have upper : jac (P i) Y I ≤ ∏ _j ∈ I, exp x := by
    rw [jac,det_gramOn_eq_prod _ inj]
    refine prod_le_prod₀ (fun j _ => sq_nonneg _) fun j hj => ?_
    obtain ⟨k,e⟩ := pick j hj
    have yn : ‖Y j‖ ≤ 1 := by rw [e]; exact h.unit j k
    have le : ‖Y j‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) yn
    refine (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans ?_
    exact ((metric i).cap (Y j)).trans ((mul_le_of_le_one_right
      (inv_nonneg.mpr ((exp_pos _).le.trans tp)) le).trans cap)
  rw [prod_const,← exp_nat_mul] at upper
  exact (log_le_log hp upper).trans_eq (log_exp _)

lemma Lists.metric_remaining (h : Lists Q y L (exp (-x))) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (pick : chosen y I Y) (pos : 0 < (gramOn Y I).det)
    (size : x*I.card ≤ 344*d) :
    potential P Y I - I.card*(344*d) ≤ ∑ i ∈ univ \ I, log (jac (P i) Y I) := by
  have le := sum_le_sum (s := I) fun i _ => (h.metric_debit tp metric pick pos i).trans
    ((mul_comm _ _).le.trans size)
  rw [sum_const,nsmul_eq_mul] at le
  rw [potential,sub_le_iff_le_add]
  exact (sum_sdiff (subset_univ I) (f := fun i => log (jac (P i) Y I))).symm.le.trans (add_le_add le_rfl le)

omit [∀ i, Fintype (κ i)] in
lemma Window.remaining (w : Window y x f l) (I : Finset (Fin d)) :
    -17*d ≤ ∑ i ∈ univ \ I, log (radius y (exp (-x)) i) := by
  have price := sum_le_sum (s := I) fun i _ => (w.rad_log i).2.trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr w.xp.le))
  rw [sum_const,nsmul_eq_mul,mul_one] at price
  have count : (I.card:ℝ) ≤ d := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  have low := w.lower_log
  rw [← sum_sdiff (subset_univ I)] at low
  linarith only [price,count,low]

end PachSelection.Refine
