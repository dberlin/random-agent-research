module

public import PromiseMajorityMoment
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open ProductLaw Unbounded.PromiseCode
variable {I : Type} {m : ℕ}

variable [Fintype I]

def Coherent (A : I → Column m) (δ : ℝ) :=
  ∀ x y, x ≠ y → |corr (word (encode A) x) (word (encode A) y)| ≤ δ

def charge (δ : ℝ) (x y : Message m) (A : I → Column m) :=
  if x = y then 0 else Real.exp (δ*score x y A) + Real.exp (-δ*score x y A)

lemma charge_nonneg (δ : ℝ) (x y : Message m) (A : I → Column m) : 0 ≤ charge δ x y A := by
  unfold charge
  split <;> positivity

lemma charge_sum (δ : ℝ) (x y : Message m) :
    ∑ A : I → Column m, charge δ x y A ≤
      2*(Fintype.card (I → Column m)*Real.exp (Fintype.card I*(δ^2/2))) := by
  by_cases e : x = y
  · simp only [charge,ite_eq_left e,sum_const_zero]; positivity
  simp only [charge,ite_eq_right e,sum_add_distrib,two_mul]
  have a := family_mgf (I:=I) e (-δ)
  rw [neg_sq] at a
  exact add_le_add (family_mgf e δ) a

lemma charge_bad [Nonempty I] {A : I → Column m} {δ : ℝ} (p : 0 < δ) (bad : ¬Coherent A δ) :
    Real.exp (Fintype.card I*δ^2) ≤ ∑ x, ∑ y, charge δ x y A := by
  unfold Coherent at bad
  push Not at bad
  obtain ⟨x,y,ne,h⟩ := bad
  rw [score_corr,abs_div,abs_of_pos (by positivity : (0:ℝ) < Fintype.card I),
    lt_div_iff₀ (by positivity)] at h
  apply le_trans _ (single_le_sum (f:=fun i => ∑ j, charge δ i j A)
    (fun _ _ => sum_nonneg fun _ _ => charge_nonneg ..) (mem_univ x))
  apply le_trans _ (single_le_sum (f:=fun j => charge δ x j A)
    (fun _ _ => charge_nonneg ..) (mem_univ y))
  rw [charge,ite_eq_right ne]
  have a := mul_lt_mul_of_pos_left h p
  rcases le_total 0 (score x y A) with l|l
  · rw [abs_of_nonneg l] at a
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
  rw [abs_of_nonpos l] at a
  exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))

lemma exp_cost {t : ℝ} (big : 2*(m:ℝ)+2 ≤ t/2) :
    Fintype.card (Message m)*(Fintype.card (Message m)*(2*Real.exp (t/2))) < Real.exp t := by
  have e : Fintype.card (Message m) = 2^m := by simp [Message,Cube]
  rw [e,Nat.cast_pow,Nat.cast_ofNat]
  have a : (2:ℝ)^m ≤ Real.exp m := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le m
  calc
    _ ≤ Real.exp m * (Real.exp m * (Real.exp 1 * Real.exp (t/2))) := by
      gcongr
      exact Real.exp_one_gt_two.le
    _ < _ := by simp only [← Real.exp_add,Real.exp_lt_exp]; linarith

theorem coherent_exists (I : Type) [Fintype I] [Nonempty I] {δ : ℝ} (p : 0 < δ)
    (big : 2*(m:ℝ)+2 ≤ Fintype.card I*δ^2/2) : ∃ A : I → Column m, Coherent A δ := by
  by_contra! bad
  let K := Fintype.card (I → Column m)
  have avg := mul_lt_mul_of_pos_left (exp_cost big) (show (0:ℝ) < K by unfold K; positivity)
  apply avg.not_ge
  rw [show (K:ℝ)*Real.exp (Fintype.card I*δ^2) =
    ∑ _ : I → Column m, Real.exp (Fintype.card I*δ^2) by rw [sum_const,card_univ,nsmul_eq_mul]]
  apply (sum_le_sum fun A _ => charge_bad p (bad A)).trans
  rw [sum_comm]
  have cap (x : Message m) : ∑ A : I → Column m, ∑ y, charge δ x y A ≤
      ∑ _y : Message m, 2*((K:ℝ)*Real.exp (Fintype.card I*(δ^2/2))) := by
    rw [sum_comm]
    exact sum_le_sum fun y _ => charge_sum δ x y
  apply (sum_le_sum fun x _ => cap x).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_div_assoc]
  exact le_of_eq (by ring)

end PartialComposition.MajoritySeed
