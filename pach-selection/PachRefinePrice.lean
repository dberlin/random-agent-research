module

public import PachGurvits
public import PachRefineFree

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset Matrix

lemma floor_step (d : ℕ) : exp (-1)*determinantFloor d ≤ determinantFloor (d+1) := by
  rw [ExactFloor.floor_succ,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold determinantFloor; positivity)
  by_cases zero : d = 0
  · subst d; simp
  have pos : 0 < (d:ℝ) := by positivity
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)⁻¹+1) (add_one_le_exp _) d
  rw [← exp_nat_mul,mul_inv_cancel₀ pos.ne'] at pow
  rw [exp_neg,show (d:ℝ)/(d+1) = ((d:ℝ)⁻¹+1)⁻¹ by field_simp; exact add_comm _ _,inv_pow]
  exact inv_anti₀ (by positivity) pow

lemma floor_iter (r n : ℕ) : exp (-(n:ℝ))*determinantFloor r ≤ determinantFloor (r+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_comm (n:ℝ) 1,neg_add,exp_add,mul_assoc,Nat.add_succ]
    exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (floor_step _)

lemma factorial_price {d n : ℕ} (h : n ≤ d) :
    exp (-(n:ℝ))*((d-n).factorial:ℝ) ≤ ((d-n:ℕ):ℝ)^(d-n) * determinantFloor d := by
  have price := floor_iter (d-n) n
  rw [Nat.sub_add_cancel h] at price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ ((d-n:ℕ):ℝ)^(d-n)))
  have nz : ((d-n:ℕ):ℝ)^(d-n) ≠ 0 := by
    by_cases e : d-n = 0
    · simp [e]
    positivity
  rw [determinantFloor,mul_left_comm,mul_div_cancel₀ _ nz]

variable {d : ℕ}

lemma free_product (S : Finset (Fin d)) (a : ℝ) :
    (∏ i, if i ∈ S then (1:ℝ) else a) = a^(d-S.card) := by
  have eq (i) : (if i ∈ S then (1:ℝ) else a) = if i ∈ univ \ S then a else 1 := by
    by_cases h : i ∈ S <;> simp [h]
  simp only [eq,Fintype.prod_ite_mem,prod_const,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

lemma seed_price (hd : 0 < d) (S : Finset (Fin d)) (A B : Fin d → Mat d)
    (pa : ∀ i, (A i).PosSemidef) (tr : ∀ i, (A i).trace = 1) (total : ∑ i, A i = 1)
    (dom : ∀ i, (B i-(if i ∈ S then (1:ℝ) else (d-S.card:ℕ)) • A i).PosSemidef) :
    exp (-(S.card:ℝ))*((d-S.card).factorial:ℝ) ≤ mixed B := by
  let w (i : Fin d) := if i ∈ S then (1:ℝ) else (d-S.card:ℕ)
  have nn (i) : 0 ≤ w i := by unfold w; split <;> positivity
  have bound : determinantFloor d ≤ mixed A := ExactFloor.gurvits d hd A pa tr total
  have size := (card_le_univ S).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (mixed_mono (A := fun i => w i • A i) (fun i => (pa i).smul (nn i)) dom)
  rw [mixed_smul pa w,show (∏ i, w i) = ((d-S.card:ℕ):ℝ)^(d-S.card) from free_product S _]
  exact (factorial_price size).trans (mul_le_mul_of_nonneg_left bound (by positivity))

end PachSelection.Refine
