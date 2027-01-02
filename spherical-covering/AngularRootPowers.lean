module

public import AngularRootOffAxis

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
open Finset Real Exterior Exterior.C14 AngularBands.Polynomial

abbrev Grid := ℕ → ℕ → ℝ

/-- Coefficients are stored in y = x/3.5. The unshifted row has 1122
terms; the final slot is reserved for the subsequent multiplication by x. -/
def row (p : ℕ → ℝ) (l : ℕ) := if l < 1122 then p l * (3.5:ℝ)^l else 0

def valueAt (p : ℕ → ℝ) (x : ℝ) := ∑ l ∈ range 1123, p l * (x/3.5)^l

def eval (p : Grid) (T x : ℝ) := ∑ a ∈ range 32, T^a * valueAt (p a) x

lemma row_val (p : ℕ → ℝ) (x : ℝ) : valueAt (row p) x = ∑ l ∈ range 1122, p l * x^l := by
  rw [valueAt,sum_range_succ,show row p 1122 = 0 by simp [row],zero_mul,add_zero]
  refine sum_congr rfl fun l hl => ?_
  rw [row,ite_eq_left (mem_range.mp hl),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (3.5:ℝ) ≠ 0)]

def factorAt (h : ℕ → ℝ) (a j : ℕ) : ℝ :=
  h (a+j) * (((a+j).choose j:ℝ) * (√6.5/((46:ℕ):ℝ))^j)

def powers (h : ℕ → ℝ) (u v : ℕ) : Grid := fun a l =>
  ∑ j ∈ range (31-a), factorAt h a j * row (coef 46 (a+j+u+v) (j+v)) l

lemma powers_zero (h : ℕ → ℝ) (u v a l : ℕ) (ha : 31 ≤ a ∨ 1122 ≤ l) : powers h u v a l = 0 := by
  rcases ha with e|e
  · simp [powers,Nat.sub_eq_zero_of_le e]
  simp [powers,row,not_lt.mpr e]

private lemma triangular (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ range n, ∑ j ∈ range (n-a), f a j =
      ∑ i ∈ range n, ∑ j ∈ range (i+1), f (i-j) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (n := n) (f := fun i => ∑ j ∈ range (i+1), f (i-j) j),← ih]
    have he (a : ℕ) (ha : a ∈ range n) : ∑ j ∈ range (n+1-a), f a j =
        (∑ j ∈ range (n-a), f a j) + f a (n-a) := by
      have := mem_range.mp ha
      rw [show n+1-a=n-a+1 by omega,sum_range_succ]
    rw [sum_congr rfl he,sum_add_distrib,show n+1-n=1 by omega,sum_range_one,add_assoc]
    congr 1
    rw [← sum_range_reflect (fun j => f (n-j) j) (n+1),sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show n-(n-j)=j by omega]

lemma powers_val (h : ℕ → ℝ) (u v : ℕ) (T x : ℝ) :
    eval (powers h u v) T x = expandPoly 46 6.5 T x 30 h u v := by
  have he (a : ℕ) : valueAt (powers h u v a) x =
      ∑ j ∈ range (31-a), factorAt h a j * series 46 (a+j+u+v) (j+v) 1122 x := by
    simp only [valueAt,powers,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_assoc,← mul_sum]
    exact congrArg (factorAt h a j * ·) (row_val _ x)
  rw [eval,sum_range_succ]
  simp only [he,Nat.sub_self,range_zero,sum_empty,mul_zero,add_zero,mul_sum]
  rw [triangular (fun a j => T^a * (factorAt h a j * series 46 (a+j+u+v) (j+v) 1122 x)) 31]
  refine sum_congr rfl fun i _ => ?_
  rw [mixedPoly,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [factorAt,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

end SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
