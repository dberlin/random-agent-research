module

public import LayerPower
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ}

/-- Finite Krawtchouk kernel with a linear spectral taper. -/
def kernel (m : ℕ) (x y : Cube I) := ∑ r ∈ range m,
  ((m:ℝ) - r) / (Fintype.card I).choose r * homogeneous I r y * homogeneous I r x

def up (m : ℕ) (x y : Cube I) := ∑ r ∈ range m,
  ((r:ℝ)+1) / (Fintype.card I).choose r * homogeneous I (r+1) y * homogeneous I r x

omit [DecidableEq I] in
theorem kernel_sym (m : ℕ) (x y : Cube I) : kernel m x y = kernel m y x :=
  sum_congr rfl fun _ _ => mul_right_comm ..

theorem kernel_poly (m : ℕ) (y : Cube I) : Poly univ m (fun x => kernel m x y) := by
  unfold kernel
  apply polySum
  intro r hr
  apply polyOfCoeff
  intro S hS
  have hl := mem_range.mp hr
  exact ((asDegree (sym_poly (univ : Finset I) r)).scale
    (((m:ℝ) - r) / (Fintype.card I).choose r * homogeneous I r y)).vanish (by omega)

theorem delta_poly (m : ℕ) (x : Cube I) : Poly univ (m+1) (fun y => (signs y - signs x) * kernel m x y) := by
  have h : Poly univ 1 (fun y : Cube I => signs y - signs x) := by
    simp only [sub_eq_add_neg]; exact (signs_poly I).add (.const _ _ _)
  simp only [kernel_sym m x]
  exact (scalarWeight (kernel_poly m x) h).mono (by omega)

private theorem comb (n r : ℕ) :
    ((n.choose r:ℝ)) * (n-r:ℕ) = (n.choose (r+1):ℝ) * ((r:ℝ)+1) := by
  exact_mod_cast (Nat.choose_succ_right_eq n r).symm

private def flux (r : ℕ) (x y : Cube I) := ((r:ℝ)+1) / (Fintype.card I).choose r *
  (homogeneous I (r+1) y * homogeneous I r x - homogeneous I (r+1) x * homogeneous I r y)

private theorem commutator (x y : Cube I) (hr : r < Fintype.card I) :
    (signs y - signs x) * ((1:ℝ) / (Fintype.card I).choose r * homogeneous I r y * homogeneous I r x) =
      flux r x y - (if r = 0 then 0 else flux (r-1) x y) := by
  let n := Fintype.card I
  have he : (signs y - signs x) * ((1:ℝ) / n.choose r * homogeneous I r y * homogeneous I r x) =
      ((signs y * homogeneous I r y) * homogeneous I r x - (signs x * homogeneous I r x) * homogeneous I r y) / n.choose r := by ring
  rw [he,radial_recurrence,radial_recurrence]
  cases r with
  | zero => simp [flux,n]
  | succ r =>
    have ht := comb n r
    have h₀ : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n by unfold n; omega)
    have h₁ : (0:ℝ) < n.choose (r+1) := by exact_mod_cast Nat.choose_pos hr.le
    have hq : ((n-r:ℕ):ℝ) / n.choose (r+1) = ((r:ℝ)+1) / n.choose r := by
      rw [div_eq_div_iff h₁.ne' h₀.ne']; linarith
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,flux,Nat.cast_succ]
    unfold n at hq ⊢
    linear_combination (homogeneous I (r+1) x * homogeneous I r y - homogeneous I (r+1) y * homogeneous I r x) * hq

theorem kernel_diff (x y : Cube I) (hm : m ≤ Fintype.card I) :
    (signs y-signs x) * kernel m x y = up m x y - up m y x := by
  let f (r : ℕ) := if r = 0 then (0:ℝ) else flux (r-1) x y
  have he (r) (hr : r ∈ range m) :
      (signs y-signs x) * (((m:ℝ)-r) / (Fintype.card I).choose r * homogeneous I r y * homogeneous I r x) =
      (((m:ℝ)-(r+1)) * f (r+1) - ((m:ℝ)-r) * f r) + flux r x y := by
    have h := commutator x y ((mem_range.mp hr).trans_le hm)
    simp only [f,Nat.add_sub_cancel,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte]
    linear_combination ((m:ℝ)-r) * h
  unfold kernel
  rw [mul_sum,sum_congr rfl he,sum_add_distrib]
  have ht := sum_range_sub (fun r => ((m:ℝ)-r)*f r) m
  simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,show f 0 = 0 by simp [f],mul_zero] at ht
  rw [ht,zero_add,up,up,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold flux; ring

/-- Trace on the symmetric line in each layer, not the entire cube. -/
theorem diagonal (m : ℕ) (c : ℕ → ℝ) :
    (𝔼 x : Cube I, (∑ r ∈ range m, c r * homogeneous I r x)^2) =
      ∑ r ∈ range m, c r ^ 2 * (Fintype.card I).choose r := by
  have he (s r : ℕ) : (𝔼 x, (c r * homogeneous I r x)*(c s * homogeneous I s x)) =
      if r = s then c r ^ 2 * (Fintype.card I).choose r else 0 := by
    simp only [mul_mul_mul_comm (c r) _ (c s),← mul_expect,orthog]
    split <;> simp_all [sq]
  conv_lhs => arg 2; ext x; rw [sq]
  simp only [sum_mul,mul_sum,expect_sum_comm,he]
  apply sum_congr rfl
  intro r hr
  rw [sum_eq_single_of_mem r hr,ite_eq_left rfl]
  intro s _ hne
  exact ite_eq_right hne

end Layer
#print axioms Layer.kernel_diff
