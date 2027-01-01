module

public import PachRefineFill

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real
variable {d : ℕ}

lemma factorial_growth (r b : ℕ) (small : b ≤ r) :
    ((r+b).factorial:ℝ) ≤ (2*r:ℝ)^b * (r.factorial:ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,pow_succ',mul_assoc]
    refine mul_le_mul ?_ (ih (by omega)) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast (show r+b+1 ≤ 2*r by omega)

lemma factorial_aux {r b : ℕ} (rp : 0 < r) (small : b ≤ r) (x : ℝ) :
    (exp (-x)/(2*r))^b * ((r+b).factorial:ℝ) ≤ exp (-x*b)*(r.factorial:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (factorial_growth r b small) (by positivity : 0 ≤ (exp (-x)/(2*r))^b)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by positivity),mul_comm (-x),exp_nat_mul]

lemma priced_slots {S J : Finset (Fin d)} (sub : J ⊆ S) (small : 2*S.card ≤ d)
    (less : S.card < d) {A : Fin d → Mat d} (pos : ∀ i, (A i).PosSemidef)
    {v : Fin d → Vec d} {x : ℝ} (good : ∀ i ∈ J, A i = vecMulVec (v i) (v i))
    (free : ∀ i ∉ S, A i = 1)
    (bad : ∀ i ∈ S \ J, ((exp (-x)/(2*((d-S.card:ℕ):ℝ))) • (1 : Mat d) - A i).PosSemidef) :
    mixed A ≤ exp (-x*(S.card-J.card:ℕ))*((d-S.card).factorial:ℝ)*(rowGram v J).det := by
  let r := d-S.card
  let b := S.card-J.card
  let w (i) := if i ∈ S \ J then exp (-x)/(2*(r:ℝ)) else 1
  have dom (i) : (w i • fixed v J i - A i).PosSemidef := by
    by_cases h : i ∈ J
    · have no : i ∉ S \ J := fun e => (mem_sdiff.mp e).2 h
      simp only [w,ite_eq_right no,one_smul,fixed,ite_eq_left h,good i h,sub_self]
      exact PosSemidef.zero
    by_cases e : i ∈ S
    · have both := mem_sdiff.mpr ⟨e,h⟩
      simpa only [w,ite_eq_left both,fixed,ite_eq_right h,r] using bad i both
    have no : i ∉ S \ J := fun p => e (mem_sdiff.mp p).1
    simp only [w,ite_eq_right no,one_smul,fixed,ite_eq_right h,free i e,sub_self]
    exact PosSemidef.zero
  have jle := card_le_card sub
  have prod : ∏ i, w i = (exp (-x)/(2*(r:ℝ)))^b := by
    rw [show (∏ i, w i) = ∏ i ∈ S \ J, exp (-x)/(2*(r:ℝ)) from Fintype.prod_ite_mem _ _,
      prod_const,card_sdiff_of_subset sub]
  refine (mixed_mono pos (B := fun i => w i • fixed v J i) dom).trans ?_
  rw [mixed_smul (fixed_psd v J) w,prod,mixed_fixed,← mul_assoc,
    show d-J.card = r+b by unfold r b; omega]
  exact mul_le_mul_of_nonneg_right (factorial_aux (Nat.sub_pos_of_lt less)
    (show b ≤ d-S.card by unfold b; omega) x) (rowGram_posSemidef v J).det_nonneg

end PachSelection.Refine
