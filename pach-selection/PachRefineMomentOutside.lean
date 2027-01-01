module

public import PachRefineMomentToll
public import PachRefineMomentDeficit

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset
variable {d : ℕ} {lam c τ : ℝ} {z : Vec d} {E J I R : Finset (Fin d)}

lemma bottom_toll (lp : 0 < lam) (lu : lam ≤ 1) (cp : 0 < c) (zp : ∀ i, 0 < z i)
    (R E J I : Finset (Fin d)) :
    (R.card:ℝ)*log c+((R \ J).card:ℝ)*(2*log lam) ≤ ∑ i ∈ R, toll c lam R (rate lam E J I) z i := by
  let q := rate lam E J I
  have price (i) (hi : i ∈ R) : log c+(if i ∉ J then 2*log lam else 0) ≤ toll c lam R q z i := by
    have qp : 0 < q i := (rate_bounds lp lu E J I i).1
    rw [toll,charge,ite_eq_left hi,log_mul cp.ne' (mul_pos (sq_pos_of_pos qp) (zp i)).ne',
      log_mul (sq_pos_of_pos qp).ne' (zp i).ne',log_pow]
    push_cast
    by_cases yes : i ∈ J
    · rw [ite_eq_right (not_not.mpr yes),show q i = 1 from ite_eq_left (mem_union_left _ (mem_union_right _ yes)),log_one]
      linarith
    rw [ite_eq_left yes]
    linarith only [log_le_log lp (rate_bounds lp lu E J I i).2.1]
  have h := sum_le_sum (s := R) price
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
    show R.filter (fun i => i ∉ J) = R \ J by ext; simp,sum_const,nsmul_eq_mul] at h
  exact h

lemma missing_toll (lp : 0 < lam) (cp : 0 < c) (zp : ∀ i, 0 < z i)
    (R E J I : Finset (Fin d)) :
    ((remnant R (I \ R)).card:ℝ)*(log c+log lam) ≤
      ∑ i ∈ remnant R (I \ R), toll c lam R (rate lam E J I) z i := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have no := (mem_sdiff.mp hi).2
  have nr : i ∉ R := fun e => no (mem_union_left _ e)
  have miss : i ∉ I := fun e => no (mem_union_right _ (mem_sdiff.mpr ⟨e,nr⟩))
  have eq : rate lam E J I i = 1 := ite_eq_left (mem_union_right _ (mem_compl.mpr miss))
  have h := toll_floor cp lp zp nr (show 0 < rate lam E J I i by rw [eq]; exact zero_lt_one)
  rwa [eq,log_one,mul_zero,add_zero] at h

def strong (lam : ℝ) (z : Vec d) (R I : Finset (Fin d)) := (I \ R).filter fun i => lam^2 ≤ z i

lemma outside_price (lp : 0 < lam) (lu : lam ≤ 1) (cp : 0 < c) (cu : c ≤ 1) (zp : ∀ i, 0 < z i)
    (tu : τ ≤ 1) (R E J I : Finset (Fin d)) :
    let K := strong lam z R I
    let S := remnant R K
    (S.card:ℝ)*log c+(∑ i ∈ S, deficit τ (lam^2) (z i))+(d-I.card:ℕ)*(3*log lam) ≤
      (∑ i ∈ S, toll c lam R (rate lam E J I) z i)+S.card*log (lam^2) := by
  intro K S
  let q := rate lam E J I
  have ln := log_nonpos lp.le lu
  have one (i) (hi : i ∈ S) : log c+deficit τ (lam^2) (z i)+(if i ∉ I then 3*log lam else 0) ≤
      toll c lam R q z i+log (lam^2) := by
    have no := (mem_sdiff.mp hi).2
    have nr : i ∉ R := fun e => no (mem_union_left _ e)
    by_cases small : z i < lam^2
    · have debt := deficit_small (sq_pos_of_pos lp) (zp i) small.le τ
      have nn := log_nonneg (le_add_of_nonneg_right (mul_nonneg lp.le
        (mul_nonneg cp.le (mul_nonneg (sq_nonneg (q i)) (zp i).le))))
      rw [toll,charge,ite_eq_right nr]
      split <;> linarith only [debt,log_nonpos cp.le cu,nn,ln]
    have big := not_lt.mp small
    have miss : i ∉ I := fun e => no (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,nr⟩,big⟩))
    have eq : q i = 1 := ite_eq_left (mem_union_right _ (mem_compl.mpr miss))
    have h := toll_floor cp lp zp nr (show 0 < q i by rw [eq]; exact zero_lt_one)
    rw [eq,log_one] at h
    rw [ite_eq_left miss,deficit_large tu (sq_pos_of_pos lp) big,log_pow]
    push_cast
    linarith only [h]
  have count : ((S.filter fun i => i ∉ I).card:ℝ) ≤ ((d-I.card:ℕ):ℝ) := by
    have sub : S.filter (fun i => i ∉ I) ⊆ Iᶜ := fun _ e => mem_compl.mpr (mem_filter.mp e).2
    have h := card_le_card sub
    rw [card_compl,Fintype.card_fin] at h
    exact Nat.cast_le.mpr h
  have h := sum_le_sum (s := S) one
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,
    sum_add_distrib,sum_const,nsmul_eq_mul] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right count (by linarith only [ln]))).trans h

end PachSelection.Refine
