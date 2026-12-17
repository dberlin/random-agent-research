module
public import SharedSummaries.Fourier

/-! One binary digit, expressed by two ternary convolution masks. -/
@[expose] public section
namespace SharedSummaries.Cell
open Finset
noncomputable section

def plus : Fin 3 → ℝ := fun j => if j = 1 then 2/3 else 1/6
def minus : Fin 3 → ℝ := fun j => if j = 1 then 0 else if j = 0 then -1/6 else 1/6

def mask (u : Fin 3 → ℝ) (z : ℂ) : ℂ := ∑ j, (u j : ℂ) * z^j.val

def twist {n : ℕ} (i : Fin n) (f : Word n → ℝ) (x : Word n) : ℝ := f x * sign (x i)

private def flipAt {n : ℕ} (i : Fin n) (x : Word n) : Word n := Function.update x i (1 - x i)

private theorem flip_value {n : ℕ} (i : Fin n) (x : Word n) (h : x i = 0) :
    value (flipAt i x) = value x + 2^i.val := by
  unfold value
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => (x j).val * 2^j.val) (mem_univ i)]
  have e : ∀ j ∈ univ.erase i, flipAt i x j = x j := fun j hj =>
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [sum_congr (s₂ := univ.erase i) (g := fun j => (x j).val * 2^j.val) rfl
    (fun j hj => by rw [e j hj])]
  simp [flipAt, h, add_comm, show (1 : Bit).val = 1 by decide]

theorem split_digit {n : ℕ} (f : Word n → ℝ) (i : Fin n)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) (t : ℝ) :
    let z := phase ((2:ℝ)^i.val * t)
    trig f t * z = trig f t * mask plus z + trig (twist i f) t * mask minus z := by
  intro z
  have inv (x : Word n) : flipAt i (flipAt i x) = x := by simp [flipAt]
  have fix (x : Word n) : flipAt i x ≠ x := by
    intro h
    have e := congrFun h i
    rcases bit_cases (x i) with h|h <;> simp [flipAt, h] at e
  let H (x : Word n) := (f x : ℂ) * phase (value x * t) * z -
    ((f x : ℂ) * phase (value x * t) * mask plus z +
    (twist i f x : ℂ) * phase (value x * t) * mask minus z)
  have pair (x : Word n) (hx : x i = 0) : H x + H (flipAt i x) = 0 := by
    have e : f (flipAt i x) = f x := hf _ _ fun j hj => Function.update_of_ne hj _ _
    have e' : phase (value (flipAt i x) * t) = phase (value x * t) * z := by
      rw [flip_value i x hx, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, phase_add]
    have ex : flipAt i x i = 1 := by simp [flipAt, hx]
    unfold H twist
    rw [e, e', ex, hx]
    norm_num [mask, Fin.sum_univ_three, plus, minus, sign]
    ring
  have cancel : ∑ x, H x = 0 := by
    refine sum_involution (fun x _ => flipAt i x) ?_ (fun x _ _ => fix x)
      (fun _ _ => mem_univ _) (fun x _ => inv x)
    intro x _
    rcases bit_cases (x i) with h|h
    · exact pair x h
    · simpa only [inv, add_comm] using pair (flipAt i x) (by simp [flipAt, h])
  simp only [H, sum_sub_distrib, sum_add_distrib, ← sum_mul] at cancel
  unfold trig
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  exact congrArg (· / (2:ℂ)^n) (sub_eq_zero.mp cancel)

end
end SharedSummaries.Cell
