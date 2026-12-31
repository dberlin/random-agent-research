module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace PartialComposition.Quantum.Scale
variable {N s n y B : ℕ}

lemma room (hs : 128 ≤ s) : s^2 ≤ 2^s ∧ 2048*s ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => constructor <;> decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    constructor <;> nlinarith [ih.1,ih.2]

private lemma last_half (y : ℕ) : y^y ≤ (2*y).factorial := by
  have h := Nat.pow_sub_le_descFactorial (2*y) y
  have k : y ≤ 2*y := by omega
  refine (Nat.pow_le_pow_left (show y ≤ 2*y+1-y by omega) _).trans (h.trans ?_)
  rw [← Nat.factorial_mul_descFactorial k]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

lemma factorial (n_eq : n = 2^s) (hi : N < 2*n) (long : n ≤ y^2) (width : 8*n ≤ y*s) :
    2*2^N ≤ (2*y).factorial := by
  refine le_trans ?_ (last_half y)
  have h : (2*2^N)^2 ≤ (y^y)^2 := by
    calc
      _ = 2^((1+N)*2) := by rw [pow_mul,pow_add,pow_one]
      _ ≤ 2^(s*y) := Nat.pow_le_pow_right (by decide) (by rw [mul_comm s]; omega)
      _ = n^y := by rw [pow_mul,← n_eq]
      _ ≤ (y^2)^y := Nat.pow_le_pow_left long _
      _ = _ := by rw [← pow_mul,← pow_mul,mul_comm]
  exact le_of_not_gt (fun bad => h.not_gt (Nat.pow_lt_pow_left bad (by decide)))

def half (n s : ℕ) := 8*n/s+1

def cap (n s : ℕ) := 2*half n s

theorem cap_facts (hs : 128 ≤ s) (n_eq : n = 2^s) (hi : N < 2*n) :
    0 < cap n s ∧ cap n s ≤ 2*n^5 ∧ 2*2^N ≤ (cap n s).factorial ∧ cap n s*s ≤ 18*n := by
  have sq : s^2 ≤ n := by rw [n_eq]; exact (room hs).1
  have le : s ≤ n := by nlinarith
  have low : 8*n ≤ half n s*s := by
    unfold half
    have h := Nat.mod_add_div (8*n) s
    have k := Nat.mod_lt (8*n) (show 0 < s by omega)
    rw [add_mul,one_mul,mul_comm (8*n/s)]
    omega
  have high : half n s*s ≤ 8*n+s := by
    unfold half
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have u : s ≤ half n s := by nlinarith
  have v : n ≤ half n s^2 := by nlinarith
  have w : half n s ≤ n := by nlinarith
  unfold cap
  rw [mul_assoc 2 (half n s) s]
  exact ⟨by omega,Nat.mul_le_mul_left _ (w.trans (Nat.le_self_pow (by decide) _)),
    factorial n_eq hi v low,by omega⟩

lemma ceiling (p : 0 < B) : B ≤ (B.sqrt+1)^2 ∧ (B.sqrt+1)^2 ≤ 4*B := by
  have one : 1 ≤ B.sqrt := Nat.le_sqrt'.mpr (by rw [one_pow]; exact p)
  exact ⟨(Nat.lt_succ_sqrt' B).le,by nlinarith [Nat.sqrt_le' B]⟩

end PartialComposition.Quantum.Scale
