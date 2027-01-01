module

public import PromiseAnnulusWindow
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Real
variable {N n L : ℕ} {a : ℝ}

lemma split_grid (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n+n+1), f j =
      (∑ j ∈ Finset.range n, f (n-1-j)) + (∑ j ∈ Finset.range n, f (n+(j+1))) + f n := by
  rw [Nat.add_assoc n n 1,sum_range_add f n (n+1),sum_range_succ' (fun j => f (n+j)),
    sum_range_reflect,Nat.add_zero,add_assoc]

def jump (a c : ℝ) (j : ℕ) := 1/(a+j*c) - 1/(a+(j+1:ℕ)*c)

lemma jump_sum (ha : 0 < a) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ j ∈ Finset.range n, jump a c j ≤ 1/a := by
  rw [show (∑ j ∈ Finset.range n, jump a c j) =
      1/(a+(0:ℕ)*c) - 1/(a+n*c) from sum_range_sub' (fun i => 1/(a+i*c)) n]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact sub_le_self _ (by positivity)

lemma jump_pos (ha : 0 < a) {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 ≤ jump a c j := by
  unfold jump
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  omega

lemma jump_majorant (ha : 0 < a) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    c ≤ (a+(j+1:ℕ)*c)^2 * jump a c j := by
  have id : (a+j*c)*(a+(j+1:ℕ)*c)*jump a c j = c := by
    unfold jump
    field_simp
    push_cast
    ring
  nth_rw 1 [← id]
  apply mul_le_mul_of_nonneg_right _ (jump_pos ha hc j)
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr
  omega

def farMass (N L : ℕ) (a : ℝ) (j : ℕ) := if a < |angle N j| then ‖window N L j‖ else 0

lemma point_tail (p : 0 < L) (np : 0 < N) (ha : 0 < a) (i j : ℕ) (hi : i < N)
    (e : |angle N i| = (j+1:ℕ)*mesh N) :
    farMass N L a i ≤ (4/(L:ℝ))*jump a (mesh N) j := by
  have c : 0 < mesh N := by unfold mesh; positivity
  have q := jump_pos ha c j
  unfold farMass
  split
  case isFalse => exact mul_nonneg (by positivity) q
  rename_i h
  have major := jump_majorant ha c j
  rw [← e] at major
  have cap := major.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : a+|angle N i| ≤ 2*|angle N i|) 2) q)
  have small := angle_cap np hi
  have b := mul_le_mul (dir_bound (6*L) small) (dir_bound (2*L) small) (by positivity) pi_pos.le
  have u : π ≤ 4 := Real.pi_le_four
  have x : 0 < |angle N i| := ha.trans h
  have t : (N:ℝ)*mesh N = 2*π := by unfold mesh; field_simp
  rw [norm_window]
  field_simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos x)
  linarith only [b,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) N),t,
    mul_le_mul_of_nonneg_right u pi_pos.le,pi_pos]

theorem grid_tail (p : 0 < L) (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range (n+n+1), farMass (n+n+1) L a i ≤ 8/(L*a) := by
  let N := n+n+1
  have np : 0 < N := by unfold N; omega
  have mid : N/2 = n := by unfold N; omega
  have c : 0 < mesh N := by unfold mesh; positivity
  have vanish : farMass N L a n = 0 := by simp [farMass,angle,mid,ha.not_gt]
  let s := ∑ j ∈ Finset.range n, (4/(L:ℝ))*jump a (mesh N) j
  have cap : s ≤ 4/(L*a) := by
    unfold s
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (jump_sum ha c n) (by positivity : 0 ≤ 4/(L:ℝ))).trans_eq (by ring)
  rw [split_grid,vanish,add_zero]
  refine le_trans ?_ ((add_le_add cap cap).trans_eq (by rw [← add_div]; norm_num))
  apply add_le_add
  · apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply point_tail p np ha _ j (by unfold N; omega)
    rw [angle,mid,abs_mul,abs_of_pos c,
      show ((n-1-j:ℕ):ℝ)-n = -((j+1:ℕ):ℝ) by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  apply point_tail p np ha _ j (by unfold N; omega)
  rw [angle,mid,abs_mul,abs_of_pos c,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]

end PartialComposition.PromiseGuard.Annulus
