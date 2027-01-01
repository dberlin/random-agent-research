module

public import PachRefineMomentPayment

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {H B : Fin d → Mat d} {v : Fin d → Vec d} {q z : Vec d}

lemma undo_scaling {t price : ℝ} (tp : 0 < t) (zp : ∀ i, 0 < z i)
    (paid : let y := fun i => t*z i
            let A := capital H B v q y
            0 < A.det ∧ price ≤ balancePrice A y) :
    exp price*(∏ i, z i) ≤ (capital H B v q z).det := by
  let g := fun i => t*z i
  change 0 < (capital H B v q g).det ∧ price ≤ balancePrice (capital H B v q g) g at paid
  obtain ⟨pos,fee⟩ := paid
  have gp (i) := mul_pos tp (zp i)
  have logpay : price + (∑ i, log (g i)) ≤ log (capital H B v q g).det := le_sub_iff_add_le.mp fee
  have back := (exp_le_exp.mpr logpay).trans_eq (exp_log pos)
  rw [exp_add,exp_sum] at back
  have one (i) : exp (log (g i)) = t*z i := exp_log (gp i)
  simp_rw [one] at back
  have eq : capital H B v q g = t • capital H B v q z := by
    simp only [capital,g,Finset.smul_sum,smul_smul]
  change exp price*(∏ i, t*z i) ≤ (capital H B v q g).det at back
  rw [eq,Matrix.det_smul,Fintype.card_fin,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_left_comm] at back
  exact le_of_mul_le_mul_left back (pow_pos tp _)

variable {κ : Fin d → Type*} [∀ i, Fintype (κ i)] {Q : ∀ i, κ i → Mat d}
  {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {T M : Fin d → Mat d} {P : Fin d → Map d}
  {x f l a b s u c beta τ r : ℝ} {J I : Finset (Fin d)}

lemma Retained.recover (h : Lists Q y L (exp (-x))) (p : Policy d x f l a b s u c beta τ)
    (window : Window y x f l)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (paid : Retained Q y L T x f l a b (a/c) u s J I r v) :
    Comparison Q y (exp (-x)) f l (exp (-a*x)) (u^2/2) 7 := by
  let E := narrow y (exp (-x)) l
  let lam := exp (-a*x)
  let q := rate lam E J I
  let price := 2*(paidLog y (exp (-x)) f+(u^2/2*E.card*x-7*d*lam))
  have cap (z : Vec d) (zp : ∀ i, 0 < z i) :
      exp (price+3*(∑ i, q i))*(∏ i, z i) ≤ (capital H (average Q L) v q z).det := by
    obtain ⟨t,tp,w,cl⟩ := clipping (exp_pos (-a*x)) p.bp (p.bu.trans (by norm_num))
      p.dim E (p.cutoff window.narrow_count) z zp
    exact undo_scaling tp zp (paid.balance h p metric cl)
  have qp := rate_bounds (exp_pos (-a*x)) p.lu E J I
  obtain ⟨w,law,credit⟩ := mixture (fun i => (qp i).1) (fun i => (qp i).2.2)
    (fun i => (metric i).psd) h.base_psd (fun i => cover_hull (h.dom i) (paid.hull i))
    (fun i => cover_moments (h.dom i) (metric i).moment) (h.base_cover p.small) cap
  refine ⟨w,law,?_⟩
  rw [ite_eq_left window.pay,one_div,← exp_neg,neg_neg,log_exp]
  rw [add_sub_cancel_right] at credit
  exact credit

theorem Policy.comparison (p : Policy d x f l a b s u c beta τ) (h : Lists Q y L (exp (-x))) :
    Comparison Q y (exp (-x)) f l (exp (-a*x)) (u^2/2) 7 := by
  by_cases pay : -(d:ℝ) ≤ paidLog y (exp (-x)) f
  · have range := fun i => radius_range p.dim (exp_pos (-x)) (h.body_zero p.small i) (h.body_unit i)
    have w : Window y x f l := ⟨p.xp,p.fp,p.fu,p.lp,p.lf,fun i => (range i).1,fun i => (range i).2,pay⟩
    obtain ⟨H,T,M,P,metrics⟩ := h.metrics p.small p.dim (exp_pos _) p.du ((exp_pos _).trans_le p.tp) p.tu
    obtain ⟨J,I,r,v,paid⟩ := h.retain p.dim w p.tiny p.tp metrics p.sn p.gap p.hx p.cheap p.margin a
    exact paid.recover h p w metrics
  exact h.fallback p.hd p.small (lt_of_not_ge pay) _ _ _ _

end PachSelection.Refine
