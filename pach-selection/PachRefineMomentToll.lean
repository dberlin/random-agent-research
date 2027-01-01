module

public import PachRefineMomentSchedule

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset
variable {d : ℕ} {lam c beta : ℝ} {q z w : Vec d} {E J I R K : Finset (Fin d)}

def clippedRows (E : Finset (Fin d)) (w z : Vec d) := (Eᶜ).filter fun i => w i < z i

lemma Clipping.cap (h : Clipping E lam beta z w) (lp : 0 < lam) :
    lam*(∑ i, w i) ≤ lam*d+E.card := by
  have est := sum_le_sum (s := E) fun i hi =>
    (h.eq i).le.trans ((min_le_right _ _).trans_eq (ite_eq_left hi))
  rw [sum_const,nsmul_eq_mul] at est
  rw [← sum_add_sum_compl E w,add_comm (∑ i ∈ E, w i),h.mass,mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left est lp.le).trans_eq ?_)
  field_simp

lemma Clipping.count (h : Clipping E lam beta z w) (bp : 0 < beta) :
    ((clippedRows E w z).card:ℝ) ≤ d*beta := by
  let S := clippedRows E w z
  have eq (i) (hi : i ∈ S) : w i = 1/beta := by
    obtain ⟨no,lt⟩ := mem_filter.mp hi
    have step := h.eq i
    rw [ite_eq_right (mem_compl.mp no)] at step
    exact step.trans (min_eq_right (le_of_not_gt (fun neg => lt.ne (step.trans (min_eq_left neg.le)))))
  have paid : ∑ i ∈ S, 1/beta ≤ (d:ℝ) := by
    rw [← h.mass]
    exact (sum_congr rfl fun i hi => (eq i hi).symm).le.trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => (h.wp i).le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at paid
  exact (div_le_iff₀ bp).mp paid

lemma toll_floor (cp : 0 < c) (lp : 0 < lam) (zp : ∀ i, 0 < z i) {i} (notR : i ∉ R)
    (qp : 0 < q i) : log c+log lam+2*log (q i) ≤ toll c lam R q z i := by
  have e := log_le_log (mul_pos lp (mul_pos cp (mul_pos (sq_pos_of_pos qp) (zp i))))
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  rw [log_mul lp.ne' (by have := zp i; positivity),log_mul cp.ne' (by have := zp i; positivity),
    log_mul (sq_pos_of_pos qp).ne' (zp i).ne',log_pow] at e
  push_cast at e
  rw [toll,charge,ite_eq_right notR]
  linarith only [e]

lemma Clipping.price (h : Clipping E lam beta z w) (cp : 0 < c) (cu : c ≤ 1) (lp : 0 < lam)
    (lu : lam ≤ 1) (bp : 0 < beta) (bu : beta ≤ 1) (J I : Finset (Fin d))
    (dis : Disjoint R K) :
    (K.card:ℝ)*log c + (d*beta)*(3*log lam) ≤ ∑ i ∈ K, (toll c lam R (rate lam E J I) z i+log (w i)) := by
  let S := clippedRows E w z
  let q := rate lam E J I
  have cn := log_nonpos cp.le cu
  have ln := log_nonpos lp.le lu
  have one (i) (hi : i ∈ K) : log c+(if i ∈ S then 3*log lam else 0) ≤
      toll c lam R q z i+log (w i) := by
    have notR := disjoint_left.mp dis.symm hi
    have qp : 0 < q i := (rate_bounds lp lu E J I i).1
    have low := toll_floor cp lp h.zp notR qp
    by_cases cut : w i < z i
    · have eq : w i = if i ∈ E then 1/lam else 1/beta := (h.eq i).trans
        (min_eq_right (le_of_not_gt (fun neg => cut.ne ((h.eq i).trans (min_eq_left neg.le)))))
      by_cases narrow : i ∈ E
      · have no : i ∉ S := fun e => mem_compl.mp (mem_filter.mp e).1 narrow
        rw [ite_eq_right no,eq,ite_eq_left narrow,one_div,log_inv]
        rw [show q i = 1 from ite_eq_left (mem_union_left _ (mem_union_left _ narrow)),log_one] at low
        linarith only [low]
      have yes : i ∈ S := mem_filter.mpr ⟨mem_compl.mpr narrow,cut⟩
      rw [ite_eq_left yes,eq,ite_eq_right narrow,one_div,log_inv]
      have compare : log lam ≤ log (q i) := log_le_log lp (rate_bounds lp lu E J I i).2.1
      linarith only [low,compare,log_nonpos bp.le bu]
    have no : i ∉ S := fun e => cut (mem_filter.mp e).2
    rw [ite_eq_right no,toll,charge,ite_eq_right notR,le_antisymm (h.le i) (not_lt.mp cut)]
    have nonneg := log_nonneg (le_add_of_nonneg_right (mul_nonneg lp.le
      (mul_nonneg cp.le (mul_nonneg (sq_nonneg (q i)) (h.zp i).le))))
    linarith only [nonneg,cn]
  have sum := sum_le_sum (s := K) one
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at sum
  have count : ((K.filter fun i => i ∈ S).card:ℝ) ≤ d*beta := by
    refine le_trans ?_ (h.count bp)
    exact Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)
  exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right count (by linarith only [ln]))).trans sum

end PachSelection.Refine
