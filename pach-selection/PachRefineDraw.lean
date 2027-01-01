module

public import PachRefineAuxPrice

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]

namespace Mark
variable (S : Finset (Fin d)) (x : ℝ) (R : Mat d) (L : ∀ i, κ i → ℝ) (y : ∀ i, κ i → Vec d)

def draw (i : Fin d) : Option (κ i) → Mat d
  | none => if i ∈ S then (exp (-x)/2) • R else 1
  | some j => if i ∈ S then vecMulVec (y i j) (y i j) else 1

def price (i : Fin d) : Option (κ i) → ℝ
  | none => if i ∈ S then 2*(1-(rowMoment L y i).trace)/exp (-x) else 1
  | some j => if i ∈ S then L i j else 0

omit [∀ i, Fintype (κ i)] in
lemma draw_psd (pr : R.PosSemidef) (i) (j : Option (κ i)) : (draw S x R y i j).PosSemidef := by
  cases j with
  | none =>
    rw [draw]; split
    · exact pr.smul (by positivity)
    exact PosSemidef.one
  | some j =>
    rw [draw]; split
    · exact outer_psd _
    exact PosSemidef.one

lemma price_nn (nn : ∀ i j, 0 ≤ L i j) (tr : ∀ i, (rowMoment L y i).trace ≤ 1)
    (i) (j : Option (κ i)) : 0 ≤ price S x L y i j := by
  cases j with
  | none =>
    rw [price]; split
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (tr i))) (exp_pos _).le
    exact zero_le_one
  | some j =>
    rw [price]; split
    · exact nn i j
    exact le_rfl

lemma restore : average (draw S x R y) (price S x L y) = fill (rowMoment L y) S R := by
  funext i
  rw [average,Fintype.sum_option,fill]
  by_cases h : i ∈ S
  · simp only [draw,price,ite_eq_left h,smul_smul]
    rw [show 2*(1-(rowMoment L y i).trace)/exp (-x)*(exp (-x)/2) = 1-(rowMoment L y i).trace
      by field_simp,add_comm]
    rfl
  simp [draw,price,h]

lemma total_price (nn : ∀ i j, 0 ≤ L i j) (budget : ∀ i, ∑ j, L i j ≤ 1)
    (tr : ∀ i, (rowMoment L y i).trace ≤ 1) (mass : ∀ i, 1-10*exp (-x)^2 ≤ (rowMoment L y i).trace)
    (tiny : 20*exp (-x) ≤ 1) :
    ∑ J : ∀ i, Option (κ i), ∏ i, price S x L y i (J i) ≤ exp S.card := by
  let w (i) := if i ∈ S then exp 1 else 1
  have cap (i) : ∑ j, price S x L y i j ≤ w i := by
    rw [Fintype.sum_option]
    by_cases h : i ∈ S
    · simp only [price,w,ite_eq_left h]
      have aux : 2*(1-(rowMoment L y i).trace)/exp (-x) ≤ 1 := by
        rw [div_le_iff₀ (exp_pos _)]
        linarith only [mass i,mul_le_mul_of_nonneg_right tiny (exp_pos (-x)).le]
      linarith only [aux,budget i,add_one_le_exp 1]
    simp [w,price,h]
  have prod := prod_le_prod₀ (s := univ)
    (fun i _ => sum_nonneg fun j _ => price_nn S x L y nn tr i j) (fun i _ => cap i)
  rw [prod_univ_sum,Fintype.piFinset_univ] at prod
  refine prod.trans_eq ?_
  unfold w
  rw [Fintype.prod_ite_mem,prod_const,← exp_nat_mul,mul_one]

lemma select (Rpos : R.PosSemidef) (nn : ∀ i j, 0 ≤ L i j) (budget : ∀ i, ∑ j, L i j ≤ 1)
    (tr : ∀ i, (rowMoment L y i).trace ≤ 1) (mass : ∀ i, 1-10*exp (-x)^2 ≤ (rowMoment L y i).trace)
    (tiny : 20*exp (-x) ≤ 1)
    (lower : exp (-(S.card:ℝ))*((d-S.card).factorial:ℝ) ≤ mixed (fill (rowMoment L y) S R)) :
    ∃ J : ∀ i, Option (κ i), exp (-3*S.card)*((d-S.card).factorial:ℝ) ≤
      mixed (fun i => draw S x R y i (J i)) := by
  let a := exp (-3*S.card)*((d-S.card).factorial:ℝ)
  have initial := lower
  rw [← restore S x R L y,expand (draw_psd S x R y Rpos)] at lower
  by_contra! all
  have upper := sum_le_sum (s := univ) fun J _ => mul_le_mul_of_nonneg_left (all J).le
    (prod_nonneg (s := univ) fun i _ => price_nn S x L y nn tr i (J i))
  rw [← sum_mul] at upper
  have cap := lower.trans (upper.trans (mul_le_mul_of_nonneg_right (total_price S x L y nn budget tr mass tiny)
    (by unfold a; positivity : 0 ≤ a)))
  by_cases zero : S.card = 0
  · have strict := all (fun _ => none)
    have unit : (fun i => draw S x R y i none) = fill (rowMoment L y) S R := by
      funext i
      simp [draw,fill,card_eq_zero.mp zero]
    rw [unit] at strict
    norm_num [zero] at strict initial
    exact initial.not_gt strict
  rw [← mul_assoc,← exp_add] at cap
  have cost := (mul_le_mul_iff_left₀ (by positivity : 0 < ((d-S.card).factorial:ℝ))).mp cap
  rw [exp_le_exp] at cost
  linarith only [cost,show (0:ℝ) < S.card by exact_mod_cast Nat.pos_of_ne_zero zero]

end Mark
end PachSelection.Refine
