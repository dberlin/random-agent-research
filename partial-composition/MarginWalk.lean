module

public import UpperComposition
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace PartialComposition.MarginWalk
open Finset Interpolate

/-- Sum of the signed votes so far; ties contribute zero. -/
def verdict (z : ℤ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

def vote (b : Bool) : ℤ := if b then 1 else -1

def walk : ℕ → ℤ → ℝ → ℝ
  | 0, z, _ => verdict z
  | n+1, z, t => (1+t)/2 * walk n (z+1) t + (1-t)/2 * walk n (z-1) t

def majority (n : ℕ) := walk n 0

/-- In odd lengths the final sum cannot be zero. The polynomial used
    below is the actual majority expectation for independent signs. -/
lemma expectation (n : ℕ) (z : ℤ) (t : ℝ) : walk n z t =
    ∑ x : Cube (Fin n), prob (fun _ => t) x * verdict (z + ∑ i, vote (x i)) := by
  induction n generalizing z with
  | zero => simp [walk,prob]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Fin.consEquiv_apply,prob,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,vote,ite_true,Bool.false_eq_true,ite_false,sgn,mul_one,mul_neg,
      ← add_assoc,← sub_eq_add_neg]
    rw [walk,ih,ih,mul_sum,mul_sum]
    simp only [prob,sgn,vote,mul_assoc]

lemma no_tie {n : ℕ} (hn : Odd n) (x : Cube (Fin n)) : (∑ i, vote (x i)) ≠ 0 := by
  let a := fun i => if x i then (0:ℤ) else 1
  have eq (i) : vote (x i) = 1 - 2 * a i := by cases h : x i <;> norm_num [vote,a,h]
  simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum]
  obtain ⟨m,hm⟩ := hn
  omega

lemma odd (n : ℕ) (z : ℤ) (t : ℝ) : walk n (-z) (-t) = -walk n z t := by
  induction n generalizing z with
  | zero =>
    simp only [walk,verdict]
    split_ifs <;> first | omega | norm_num
  | succ n ih =>
    rw [walk,walk,show -z+1 = -(z-1) by omega,show -z-1 = -(z+1) by omega,ih,ih]
    ring

lemma monotone {t u : ℝ} (ht : -1 ≤ t) (hu : u ≤ 1) (le : t ≤ u) (n : ℕ) {a b : ℤ} (h : a ≤ b) :
    walk n a t ≤ walk n b u := by
  induction n generalizing t u a b with
  | zero =>
    simp only [walk,verdict]
    split_ifs <;> first | omega | norm_num
  | succ n ih =>
    rw [walk,walk]
    have left := ih ht hu le (show a+1 ≤ b+1 by omega)
    have right := ih ht hu le (show a-1 ≤ b-1 by omega)
    have across := ih (ht.trans le) hu le_rfl (show b-1 ≤ b+1 by omega)
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left left (by linarith : 0 ≤ (1+t)/2))
      (mul_le_mul_of_nonneg_left right (by linarith : 0 ≤ (1-t)/2))) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr across)]

lemma bounded (n : ℕ) (z : ℤ) {t : ℝ} (ht : |t| ≤ 1) : |walk n z t| ≤ 1 := by
  induction n generalizing z with
  | zero => unfold walk verdict; split_ifs <;> norm_num
  | succ n ih =>
    obtain ⟨lo,hi⟩ := abs_le.mp ht
    rw [walk]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (1+t)/2),
      abs_of_nonneg (by linarith : 0 ≤ (1-t)/2)]
    linarith only [mul_le_mul_of_nonneg_left (ih (z+1)) (by linarith : 0 ≤ (1+t)/2),
      mul_le_mul_of_nonneg_left (ih (z-1)) (by linarith : 0 ≤ (1-t)/2)]

lemma degree {I Ω : Type} {x : I → Ω → ℝ} {p : Ω → ℝ} {d : ℕ} (hp : Deg x d p)
    (n : ℕ) (z : ℤ) : Deg x (n*d) (fun y => walk n z (p y)) := by
  induction n generalizing z with
  | zero => simp only [walk]; exact .constant _
  | succ n ih =>
    rw [Nat.succ_mul,add_comm]
    simp only [walk]
    exact (((Deg.constant 1).add hp).div 2 |>.mul (ih _)).add
      (((Deg.constant 1).sub hp).div 2 |>.mul (ih _))

end PartialComposition.MarginWalk
