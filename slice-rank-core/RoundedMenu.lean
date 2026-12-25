module

public import Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace SliceCore

/-- Theorem 3's large-rank choice. The two power inequalities specify the
ceiling of the real r-th root without making the construction depend on ℝ. -/
theorem rounded_menu (F : Type) [Field F] (r k : ℕ) (hr : 2 ≤ r)
    (large : (4*r+1)^2 ≤ (k-1)/r) :
    let u := (k-1)/r
    ∃ t : ℕ, 1 ≤ t ∧ (t-1)^r < u ∧ u ≤ t^r ∧
      let n := u - r*(2*t-1)
      1 ≤ n ∧ n ≤ t^r ∧ r*(n+r*(2*t-1))+1 ≤ k ∧ Hard F r k (n^r) := by
  let u := (k-1)/r
  change (4*r+1)^2 ≤ u at large
  have pos : 0 < u := lt_of_lt_of_le (by positivity) large
  have ex : ∃ t : ℕ, u ≤ t^r := ⟨u,Nat.le_self_pow (by omega) _⟩
  let t := Nat.find ex
  have upper : u ≤ t^r := Nat.find_spec ex
  have ht : 1 ≤ t := by
    by_contra! h
    rw [show t = 0 by omega, zero_pow (by omega : r ≠ 0)] at upper
    omega
  have lower : (t-1)^r < u := lt_of_not_ge (Nat.find_min ex (m := t-1) (by change t-1 < t; omega))
  have small : r*(2*t-1) < u := by
    by_cases h : t ≤ 4*r+1
    · have le := Nat.mul_le_mul_left r (show 2*t-1 ≤ 8*r+1 by omega)
      nlinarith
    · have sq : (t-1)^2 < u := (Nat.pow_le_pow_right (by omega : 0 < t-1) hr).trans_lt lower
      have cost : r*(2*t-1) ≤ (t-1)^2 := by
        let a := t-1
        have ha : 4*r ≤ a := by unfold a; omega
        rw [show 2*t-1 = 2*a+1 by unfold a; omega]
        change _ ≤ a^2
        nlinarith [Nat.mul_le_mul_right a ha, Nat.mul_le_mul_left r (show 1 ≤ a by omega)]
      exact cost.trans_lt sq
  let n := u - r*(2*t-1)
  have hn : 1 ≤ n := by unfold n; omega
  have cap : n ≤ t^r := (Nat.sub_le _ _).trans upper
  have room : r*(n+r*(2*t-1))+1 ≤ k := by
    rw [show n+r*(2*t-1) = u from Nat.sub_add_cancel small.le, Nat.mul_comm]
    have budget : u*r ≤ k-1 := Nat.div_mul_le_self _ _
    have nz : 0 < u*r := Nat.mul_pos pos (by omega)
    omega
  exact ⟨t,ht,lower,upper,hn,cap,room,Menu.recursive_lower F r t n k hr ht hn cap room⟩

#check rounded_menu
#print axioms rounded_menu
end SliceCore
