module

public import PromiseAnnulusMask

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

def order (w : G → ℕ) (x : G → Fin R) := ∑ i, w i * (x i).val

def partialSum (keep : (G → Fin R) → Prop) (y t : G → ℝ) :=
  ∑ x : G → Fin R, if keep x then raw y t x else 0

lemma abs_mass (z : G → ℂ) (R : ℕ) :
    ∑ x : G → Fin R, ‖∏ i, term (z i) (x i).val‖ ≤ Real.exp (∑ i, ‖z i‖) := by
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun i (j : Fin R) => ‖term (z i) j.val‖),Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => mass _ _

lemma total_cut (y t : G → ℝ) (unit : ∀ i, |t i| ≤ 1) {d : ℕ} (budget : ∑ i, |y i| ≤ d) :
    ‖(∑ x : G → Fin R, raw y t x) -
      partialSum (R:=R) (fun x => order (fun _ => 1) x ≤ 8*d) y t‖ ≤ tol (4*d) := by
  let z := fun i => scalar (y i) (t i)
  let f := fun i (j : Fin R) => (2*‖z i‖)^j.val / j.val.factorial
  have mass' : ∑ x : G → Fin R, ∏ i, f i (x i) ≤ Real.exp (2*(d:ℝ)) := by
    rw [← Fintype.prod_sum f]
    calc
      _ ≤ ∏ i, Real.exp (2*‖z i‖) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by unfold f; positivity) ?_
        intro i _
        unfold f
        rw [Fin.sum_univ_eq_sum_range (fun j => (2*‖z i‖)^j / j.factorial)]
        exact Real.sum_le_exp_of_nonneg (by positivity) R
      _ ≤ _ := by
        rw [← Real.exp_sum,← mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((sum_le_sum fun i _ => scalar_norm (unit i) (y i)).trans budget) (by norm_num))
  have tilt' : Real.exp (2*(d:ℝ)) ≤ tol (4*d)*2^(8*d) := by
    have eq : tol (4*d)*2^(8*d) = ((2:ℝ)^4)^d := by
      unfold tol
      rw [pow_mul,pow_mul,← mul_pow]
      norm_num
    rw [eq,mul_comm (2:ℝ),Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    have exp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [exp2]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans (by norm_num)
  unfold partialSum
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<2^(8*d))).mp
  rw [sum_mul]
  apply le_trans _ (mass'.trans tilt')
  apply sum_le_sum
  intro x _
  split
  · rw [sub_self,norm_zero,zero_mul]
    exact prod_nonneg fun _ _ => by unfold f; positivity
  rename_i h
  simp only [order,one_mul] at h
  rw [sub_zero,mul_comm]
  calc
    _ ≤ (2:ℝ)^(∑ i, (x i).val) * ‖raw y t x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (lt_of_not_ge h).le) (norm_nonneg _)
    _ = _ := by
      rw [← prod_pow_eq_pow_sum,raw,norm_prod,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => scaled (z i) (x i).val

/-- A common ordinary cutoff is independent of the phase point. -/
theorem ordinary {d : ℕ} (y t : G → ℝ) (unit : ∀ i, |t i| ≤ 1)
    (budget : ∑ i, |y i| ≤ d) (size : 8*d+K ≤ R) :
    ‖partialSum (R:=R) (fun x => order (fun _ => 1) x ≤ 8*d) y t - phase y t‖ ≤
      tol (4*d) + inflation K (Fintype.card G) := by
  have cut (i) : 8*|y i| + K ≤ (R:ℝ) := by
    have h := (single_le_sum (f:=fun i => |y i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans budget
    have c : 8*(d:ℝ)+K ≤ R := by exact_mod_cast size
    linarith
  have e := mask y t unit (fun _ => R) (fun _ => le_rfl) cut (fun _ => True) trivial
  simp only [ite_true] at e
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ x : G → Fin R, raw y t x) _).trans
  rw [norm_sub_rev]
  exact add_le_add (total_cut y t unit budget) e

end PartialComposition.PromiseGuard.Annulus
