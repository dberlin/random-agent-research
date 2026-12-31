module

public import TermTransfer
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {K J : Type} [_root_.Field K]

def affineAt (a : K) (r : K × K) := r.1*a + r.2

def coordinate (a : K) : K × K ≃ K × K where
  toFun r := (affineAt a r,r.1)
  invFun r := (r.2,r.1-r.2*a)
  left_inv r := by ext <;> simp [affineAt]
  right_inv r := by ext <;> simp [affineAt]

def independent {a b : K} (h : a ≠ b) : K × K ≃ K × K where
  toFun r := (affineAt a r,affineAt b r)
  invFun r := ((r.1-r.2)/(a-b),r.1-(r.1-r.2)/(a-b)*a)
  left_inv r := by
    have e : (affineAt a r-affineAt b r)/(a-b) = r.1 := by
      rw [div_eq_iff (sub_ne_zero.mpr h),affineAt,affineAt]; ring
    simp only [e]
    simp [affineAt]
  right_inv r := by
    have e : (r.1-r.2)/(a-b)*(a-b) = r.1-r.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    apply Prod.ext
    · simp [affineAt]
    · simp only [affineAt]
      linear_combination -e

variable [Fintype K]

def weight (_r : K × K) : ℝ := ((Fintype.card K : ℝ)^2)⁻¹

omit [_root_.Field K] in
lemma nn (r : K × K) : 0 ≤ weight r := by unfold weight; positivity

lemma total (K : Type) [_root_.Field K] [Fintype K] : ∑ r : K × K, weight r = 1 := by
  simp only [weight,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  rw [← sq]
  exact mul_inv_cancel₀ (show (Fintype.card K:ℝ)^2 ≠ 0 by positivity)

def draws (a : J → K) (S : Finset K) (r : K × K) : Cube J := fun i => decide (affineAt (a i) r ∈ S)

private def test (S : Finset K) (x : K) : ℝ := if x ∈ S then 1 else 0

omit [_root_.Field K] in
private lemma test_mass (S : Finset K) : (∑ x, test S x) = S.card := by
  simp [test]

lemma first (a : J → K) (S : Finset K) (i : J) :
    ∑ r, weight r * mark i (draws a S r) = (S.card:ℝ)/Fintype.card K := by
  have e (r : K × K) : mark i (draws a S r) = test S ((coordinate (a i) r).1) := by
    by_cases h : affineAt (a i) r ∈ S <;> simp [mark,draws,test,coordinate,h]
  simp_rw [e,weight,← Finset.mul_sum]
  rw [Equiv.sum_comp (coordinate (a i)) (fun r => test S r.1),Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,test_mass]
  field_simp

lemma second (a : J ↪ K) (S : Finset K) {i j : J} (h : i ≠ j) :
    ∑ r, weight r * (mark i (draws a S r) * mark j (draws a S r)) =
      ((S.card:ℝ)/Fintype.card K)^2 := by
  let e := independent (a.injective.ne h)
  have m (r : K × K) : mark i (draws a S r)*mark j (draws a S r) =
      test S (e r).1 * test S (e r).2 := by simp [mark,draws,e,independent,test]
  simp_rw [m,weight,← Finset.mul_sum]
  rw [Equiv.sum_comp e (fun r => test S r.1 * test S r.2),Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,test_mass]
  ring

end PartialComposition.Isolation.Seed
