module

public import AngularFamilyDividedMass

/-! Synthetic division is nonexpanding for this absolute coefficient
budget: each row of Q uses a factor 1/3.5 on the input and 2.33/3.5
on the previous quotient row. This works for every radial prefix. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Finset Division

namespace Tail

def divide (p : Tensor) (l : ℕ) := quotient 2.33 (p l)
def Supported (p : Tensor) := ∀ l a j, 1123 ≤ j → p l a j = 0

variable {p q : Tensor}

theorem Supported.divide (hp : Supported p) : Supported (Tail.divide p) := by
  intro l a j hj
  unfold Tail.divide quotient
  exact sum_eq_zero fun u _ => by rw [hp _ _ _ (by omega),mul_zero]

private def row (p q : Tensor) (l a : ℕ) := ∑ j ∈ range 1123, |p l a j-q l a j|

private lemma shifted_row (hp : Supported p) (hq : Supported q) (l a : ℕ) :
    (∑ j ∈ range 1123, |p l a (j+1)-q l a (j+1)|) ≤ row p q l a := by
  let f := fun j => |p l a j-q l a j|
  have he := (sum_range_succ' f 1123).symm.trans (sum_range_succ f 1123)
  have hz : f 1123 = 0 := by simp [f,hp l a 1123 le_rfl,hq l a 1123 le_rfl]
  rw [hz,add_zero] at he
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans_eq he

private lemma step (p : Tensor) (l a j : ℕ) :
    3.5*divide p l a j = p l a (j+1) + 2.33*(if a = 0 then 0 else divide p l (a-1) (j+1)) := by
  unfold divide
  cases a with
  | zero => rw [quotient_zero,ite_eq_left rfl]; ring
  | succ a => rw [quotient_succ,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]; ring

private lemma row_bound (hp : Supported p) (hq : Supported q) (l a : ℕ) :
    3.5*row (divide p) (divide q) l a ≤ row p q l a +
      2.33*(if a = 0 then 0 else row (divide p) (divide q) l (a-1)) := by
  have h₀ (j : ℕ) : 3.5*|divide p l a j-divide q l a j| ≤ |p l a (j+1)-q l a (j+1)| +
      2.33*(if a = 0 then 0 else |divide p l (a-1) (j+1)-divide q l (a-1) (j+1)|) := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 3.5),← abs_mul,mul_sub,step,step,add_sub_add_comm,
      ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2.33)]
    split <;> simp
  rw [row,mul_sum]
  refine (sum_le_sum (fun j _ => h₀ j)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add (shifted_row hp hq l a) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  · simp
  · exact shifted_row hp.divide hq.divide _ _

private lemma previous (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (∑ a ∈ range n, if a = 0 then 0 else f (a-1)) ≤ ∑ a ∈ range n, f a := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [sum_range_succ',sum_range_succ f]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,add_zero]
    exact le_add_of_nonneg_right (hf n)

theorem contraction (hp : Supported p) (hq : Supported q) (n : ℕ) :
    distance n (divide p) (divide q) ≤ distance n p q := by
  refine sum_le_sum fun l _ => ?_
  have h := sum_le_sum (s := range n) (fun a _ => row_bound hp hq l a)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  have h₀ (a : ℕ) : 0 ≤ row (divide p) (divide q) l a := sum_nonneg fun _ _ => abs_nonneg _
  have hs := previous _ h₀ n
  change (∑ a ∈ range n, row (divide p) (divide q) l a) ≤ ∑ a ∈ range n, row p q l a
  linarith only [h,hs,sum_nonneg (s := range n) (fun a _ => h₀ a)]

theorem restrict (p q : Tensor) (n : ℕ) : distance n (rect p) (rect q) ≤ distance n p q := by
  refine sum_le_sum fun l _ => sum_le_sum fun a _ => sum_le_sum fun i _ => ?_
  simp only [rect]
  split <;> simp

end Tail
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
