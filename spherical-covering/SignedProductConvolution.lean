module

public import SignedProductMoments
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open Finset

/-! Factorial coordinates for the bivariate exponential generating function.
`coeff f n` represents `(1+A)^n` and `powers f r` represents `A^r`. -/

def coeff (f : ℕ → ℕ → ℝ) (n j h : ℕ) :=
  ∑ r ∈ Finset.range (n+1), (n.choose r:ℝ)*powers f r j h

variable {n j h r : ℕ} {f : ℕ → ℕ → ℝ}

lemma coeff_zero (f : ℕ → ℕ → ℝ) (j h : ℕ) :
    coeff f 0 j h = if j = 0 ∧ h = 0 then 1 else 0 := by simp [coeff,powers]

lemma powers_vanish (f : ℕ → ℕ → ℝ) (ht : j+h < 2*r) : powers f r j h = 0 := by
  induction r generalizing j h with
  | zero => omega
  | succ r ih =>
    rw [powers]
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    rw [mem_range] at ha hb
    by_cases he : a+b < 2*r
    · rw [ih he,zero_mul]
    rw [fields,ite_eq_right (by omega),mul_zero]

private lemma pascal (n : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ Finset.range (n+1+1), ((n+1).choose r:ℝ)*g r) =
      (∑ r ∈ Finset.range (n+1), (n.choose r:ℝ)*g r) +
      (∑ r ∈ Finset.range (n+1), (n.choose r:ℝ)*g (r+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    show (n+1).choose 0 = 1 from rfl,Nat.cast_one,one_mul]
  have he : (∑ r ∈ Finset.range (n+1), (n.choose (r+1):ℝ)*g (r+1)) + g 0 =
      ∑ r ∈ Finset.range (n+1), (n.choose r:ℝ)*g r := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
      zero_mul,add_zero]
    simpa using (sum_range_succ' (fun r => (n.choose r:ℝ)*g r) n).symm
  linarith only [he]

lemma coeff_succ (f : ℕ → ℕ → ℝ) (n j h : ℕ) :
    coeff f (n+1) j h = coeff f n j h +
      ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
        coeff f n a b * fields f (j-a) (h-b) := by
  unfold coeff
  rw [pascal n (fun r => powers f r j h)]
  congr 1
  simp only [powers,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem coeff_add (hf : f 0 0 = 1) (hy : f 1 0 = 0) (hu : f 0 1 = 0) (n j h : ℕ) :
    coeff f (n+1) j h = ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
      coeff f n a b * (f (j-a) (h-b) / (((j-a).factorial:ℝ)*(h-b).factorial)) := by
  rw [coeff_succ]
  have he (a : ℕ) (ha : a ∈ Finset.range (j+1)) (b : ℕ) (hb : b ∈ Finset.range (h+1)) :
      f (j-a) (h-b) / (((j-a).factorial:ℝ)*(h-b).factorial) =
        (if a = j then if b = h then 1 else 0 else 0) + fields f (j-a) (h-b) := by
    rw [mem_range] at ha hb
    rw [fields]
    by_cases hl : 1 < j-a+(h-b)
    · rw [ite_eq_left hl]
      split_ifs <;> first | omega | ring
    rw [ite_eq_right hl]
    rcases (show (j-a = 0 ∧ h-b = 0) ∨ (j-a = 0 ∧ h-b = 1) ∨
      (j-a = 1 ∧ h-b = 0) by omega) with ⟨hx,hz⟩|⟨hx,hz⟩|⟨hx,hz⟩
    · rw [hx,hz,hf,ite_eq_left (by omega : a = j),ite_eq_left (by omega : b = h)]
      norm_num
    · rw [hx,hz,hu,ite_eq_right (by omega : b ≠ h)]
      simp
    rw [hx,hz,hy,ite_eq_right (by omega : a ≠ j)]
    simp
  trans ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
    coeff f n a b * ((if a = j then if b = h then 1 else 0 else 0) + fields f (j-a) (h-b))
  · simp [mul_add,sum_add_distrib,mul_ite]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [he a ha b hb]

lemma factor_eq (hn : 0 < n) (hr : r ≤ n) :
    factor (1/(n:ℝ)) r = (n.choose r:ℝ)*(1/n)^r := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (0:ℝ) < r.factorial := by positivity
  have he : (∏ i ∈ Finset.range r, (1-(i:ℝ)*(1/n))) =
      (n.descFactorial r:ℝ)*(1/n)^r := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,
      show (1/(n:ℝ))^r = ∏ _ ∈ Finset.range r, (1/(n:ℝ)) by rw [prod_const,card_range],
      ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans hr)]
    field_simp
  rw [factor,he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

lemma part_eq (hn : 0 < n) (hdeg : 3 ≤ j+h) (hsize : (j+h)/2 ≤ n) (f : ℕ → ℕ → ℝ) :
    part (1/(n:ℝ)) f j h = (j.factorial:ℝ)*h.factorial * coeff f n j h * (1/n)^(j+h-2) := by
  rw [part,coeff,mul_assoc _ (∑ _ ∈ _, _),sum_mul]
  congr 1
  let F := fun r => (n.choose r:ℝ)*powers f r j h*(1/(n:ℝ))^(j+h-2)
  trans ∑ r ∈ Finset.Icc 1 ((j+h)/2), F r
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    unfold F
    rw [factor_eq hn (hi₂.trans hsize),show (1/(n:ℝ))^(j+h-2) =
      (1/n)^i*(1/n)^(j+h-2-i) by rw [← pow_add,show i+(j+h-2-i) = j+h-2 by omega]]
    ring
  refine sum_subset (fun i hi => mem_range.mpr (by rw [mem_Icc] at hi; omega)) ?_
  intro i hi hi'
  rw [mem_Icc] at hi'
  unfold F
  rcases eq_or_ne i 0 with rfl|h₀
  · rw [powers,ite_eq_right (by omega),mul_zero,zero_mul]
  rw [powers_vanish _ (by omega : j+h < 2*i),mul_zero,zero_mul]

lemma choose_factorial {a j : ℕ} (ha : a ≤ j) :
    (j.choose a:ℝ)*a.factorial*(j-a).factorial = j.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha

end SphericalCovering.SignedProductMoments
