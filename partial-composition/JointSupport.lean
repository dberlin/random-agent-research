module

public import JointProfile
public import PackingOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.JointProfile
open Finset Weighted ProductLaw FractionalPacking RoundingProfile
open scoped Classical
variable {I : Type} [Fintype I] {w : I → ℕ} {d : ℕ} {p : Cube I → ℝ}

private def vanishing (w : I → ℕ) (d : ℕ) (p : Cube I → ℝ) :=
  ∀ J : Finset I, d < ∑ i ∈ J, w i → ∑ x, p x * walsh J x = 0

private lemma weighted_product (hp : Budget w bit d p) {k : ℕ} {q : Cube I → ℝ}
    (hq : vanishing w k q) : vanishing w (d+k) (fun x => p x*q x) := by
  induction hp generalizing q k with
  | const a =>
    intro S h
    rw [zero_add] at h
    simp only [mul_assoc,← Finset.mul_sum,hq S h,mul_zero]
  | add _ _ left right =>
    intro S h
    simp only [add_mul,sum_add_distrib,left hq S h,right hq S h,add_zero]
  | mul _ _ left right =>
    simp only [Nat.add_assoc,mul_assoc]
    exact left (right hq)
  | mono _ le ih =>
    exact fun S h => ih hq S (by omega)
  | var i =>
    intro S h
    by_cases hi : i ∈ S
    · have e (x : Cube I) : bit i x*q x*walsh S x = q x*walsh (S.erase i) x := by
        have f : walsh S x = bit i x * walsh (S.erase i) x :=
          (mul_prod_erase S (fun j => bit j x) hi).symm
        rw [f]
        calc
          _ = bit i x ^ 2 * (q x * walsh (S.erase i) x) := by ring
          _ = _ := by rw [show bit i x ^ 2 = 1 from sgn_sq _,one_mul]
      simp_rw [e]
      exact hq _ (by have := add_sum_erase S w hi; omega)
    · have e (x : Cube I) : bit i x*q x*walsh S x = q x*walsh (insert i S) x := by
        unfold walsh; rw [prod_insert hi]; ring
      simp_rw [e]
      exact hq _ (by rw [sum_insert hi]; omega)

lemma support_cost (hp : Budget w bit d p) {S : Finset I} (hS : S ∈ active p) :
    (∑ i ∈ S, w i) ≤ d := by
  have zero : vanishing w 0 (fun _ => 1) := by
    intro J h
    have ne : J ≠ ∅ := by rintro rfl; simp at h
    have z := unifAvg_walsh J
    rw [ite_eq_right ne,unifAvg,smul_eq_mul,mul_eq_zero] at z
    simpa only [one_mul] using z.resolve_left (inv_ne_zero (card_cube_pos I).ne')
  by_contra! bad
  apply (mem_filter.mp hS).2
  have low := weighted_product hp zero S (by omega)
  simp only [mul_one] at low
  rw [walshCoeff,unifAvg,low,smul_zero]

def exponent (S : Finset I) (i : I) : ℕ := if i ∈ S then 1 else 0

lemma active_price (hp : Budget w bit d p) (S : Finset I) (h : S ∈ active p) :
    weight (fun i => (w i:ℝ)) (exponent S) ≤ d := by
  have a := support_cost hp h
  have l : (∑ i ∈ S, (w i:ℝ)) ≤ d := by exact_mod_cast a
  simp only [weight,exponent,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  exact l

end PartialComposition.JointProfile
