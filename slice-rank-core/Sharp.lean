module

public import Copies
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

@[expose] public section
namespace SliceCore

/-- A finite power comparison. The same hard instance works for common spaces
and for exact restriction, and `Hard.copies` scales the latter by family size. -/
theorem sharp_order (F : Type) [Field F] (r k : ℕ) (hr : 2 ≤ r) (hk : r+1 ≤ k) :
    bound k r ≤ k^r ∧ ∃ b, Hard F r k b ∧ k^r ≤ (4*r)^r * b := by
  constructor
  · unfold bound
    have eq : k+r-1+1-r = k := by omega
    exact (Nat.choose_le_sub_pow _ _).trans_eq (congrArg (· ^ r) eq)
  let n := (k+r-1)/(2*r)
  have pos : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr (by omega)
  have lt : k+r-1 < (n+1)*(2*r) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*r)).mp (Nat.lt_succ_self n)
  refine ⟨n^r, lower F r k hr hk, ?_⟩
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    k ≤ (n+1)*(2*r) := by omega
    _ ≤ (2*n)*(2*r) := Nat.mul_le_mul_right _ (by omega)
    _ = 4*r*n := by ring

/-- The error term is explicit, including ranks too small for a positive
outer block after paying for the inner guards. -/
theorem quadratic (F : Type) [Field F] (k : ℕ) (hk : 3 ≤ k) :
    ∃ b, Hard F 2 k b ∧ k^2 ≤ 4*b + 2*k*(8*Nat.sqrt k + 6) := by
  let t := Nat.sqrt k + 1
  let n := (k-1)/2 - 2*(2*t-1)
  have fit : k ≤ 2*n + (8*Nat.sqrt k + 6) := by unfold n t; omega
  have err : k^2 ≤ 4*n^2 + 2*k*(8*Nat.sqrt k + 6) := by
    have twice := Nat.mul_le_mul_left (2*k) fit
    zify at twice ⊢
    nlinarith only [twice, sq_nonneg ((k : ℤ) - 2*n)]
  by_cases hn : 1 ≤ n
  · have cap : n ≤ t^2 := (show n ≤ k by unfold n; omega).trans (Nat.lt_succ_sqrt' k).le
    exact ⟨n^2, Menu.recursive_lower F 2 t n k le_rfl (Nat.succ_pos _) hn cap
      (by unfold n; omega), err⟩
  · have zero : n = 0 := by omega
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at err
    exact ⟨_, lower F 2 k le_rfl hk, by omega⟩

#print axioms sharp_order
#print axioms quadratic
end SliceCore
