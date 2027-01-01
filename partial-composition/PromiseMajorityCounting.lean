module

public import PromiseMajorityCharacters
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open ProductLaw Unbounded.PromiseCode
variable {I : Type} {m : ℕ}

variable [Fintype I]

def cheapSets (w : I → ℕ) (H : ℕ) := univ.filter fun S : Finset I => ∑ i ∈ S, w i ≤ H

def ticket (B v : ℕ) := (1/2:ℝ)^(2*B*v)

lemma ticket_pos (B v : ℕ) : 0 < ticket B v := by unfold ticket; positivity

lemma price_series (w : I → ℕ) (B : ℕ) :
    ∑ S : Finset I, ticket B (∑ i ∈ S, w i) ≤ Real.exp (∑ i, ticket B (w i)) := by
  have split (S : Finset I) : ticket B (∑ i ∈ S, w i) = ∏ i ∈ S, ticket B (w i) := by
    unfold ticket
    rw [mul_sum,prod_pow_eq_pow_sum]
  simp_rw [split]
  rw [show (univ : Finset (Finset I)) = (univ : Finset I).powerset by ext; simp,
    ← prod_one_add (f:=fun i => ticket B (w i)),Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (ticket_pos ..).le) ?_
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma cheap_count (w : I → ℕ) (B H G : ℕ) (charge : ∑ i, ticket B (w i) ≤ G) :
    (cheapSets w H).card ≤ 2^(2*G+2*B*H) := by
  have cap : ((cheapSets w H).card:ℝ)*ticket B H ≤ Real.exp G := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ ((price_series w B).trans (Real.exp_le_exp.mpr charge))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (cheapSets w H))
      (fun S _ _ => (ticket_pos B (∑ i ∈ S, w i)).le))
    apply sum_le_sum
    intro S h
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_left (2*B) (mem_filter.mp h).2)
  have e : Real.exp G ≤ (2:ℝ)^(2*G) := by
    rw [pow_mul]
    have l : Real.exp 1 ≤ (2:ℝ)^2 := Real.exp_one_lt_three.le.trans (by norm_num)
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (Real.exp_pos _).le l G
  have a := cap.trans e
  rw [ticket,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add] at a
  exact_mod_cast a

theorem hidden_exists (A : I → Column m) (v : I → ℕ) (B H G : ℕ)
    (charge : ∑ i, ticket B (v i) ≤ G) (room : 2*G+2*B*H < m) :
    ∃ b : Column m, Separated A b v H := by
  have size : ((cheapSets v H).image (freq A)).card < Fintype.card (Column m) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    exact (card_image_le.trans (cheap_count v B H G charge)).trans_lt
      (pow_lt_pow_right₀ (by decide) room)
  have notAll : (cheapSets v H).image (freq A) ≠ univ := by
    intro e
    rw [e,card_univ] at size
    exact (lt_irrefl _ size)
  obtain ⟨b,h⟩ := not_forall.mp (mt Finset.eq_univ_of_forall notAll)
  exact ⟨b,fun S low e => h (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,low⟩,e⟩)⟩

end PartialComposition.MajoritySeed
