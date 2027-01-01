module

public import PromiseAnnulusBuckets

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

/-- A common parameter for all classwise remainder estimates. -/
def inflation (K n : ℕ) := (1+3*tol K)^n-1

lemma growth {a : ℝ} (an : 0 ≤ a) (n : ℕ) (small : n*a ≤ 1/2) :
    (1+a)^n ≤ 1+2*n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at small ⊢
    have low : n*a ≤ 1/2 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih low) (by positivity : 0 ≤ 1+a)).trans
    linarith only [mul_le_mul_of_nonneg_right low an]

lemma inflation_small {n K : ℕ} (small : n*(3*tol K) ≤ 1/2) : inflation K n ≤ 6*n*tol K := by
  unfold inflation
  linarith only [growth (by unfold tol; positivity) n small]

def scalar (y t : ℝ) := ((y*t:ℝ):ℂ) * Complex.I

lemma scalar_norm {t : ℝ} (b : |t| ≤ 1) (y : ℝ) : ‖scalar y t‖ ≤ |y| := by
  simp only [scalar,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) b

def phase (y t : G → ℝ) := unitPhase (∑ i, y i*t i)

lemma prod_exp (y t : G → ℝ) : (∏ i, Complex.exp (scalar (y i) (t i))) = phase y t := by
  simp only [scalar,phase,unitPhase,← Complex.exp_sum,Complex.ofReal_sum,sum_mul]

def raw (y t : G → ℝ) (x : G → Fin R) := ∏ i, term (scalar (y i) (t i)) (x i).val

theorem mask (y t : G → ℝ) (unit : ∀ i, |t i| ≤ 1) (M : G → ℕ)
    (size : ∀ i, M i ≤ R) (cut : ∀ i, 8*|y i| + K ≤ (M i:ℝ))
    (keep : (G → Option (Fin R)) → Prop) (zero : keep (fun _ => none)) :
    ‖(∑ x : G → Fin R, if keep (fun i => bucket (M i) (x i)) then raw y t x else 0) -
      phase y t‖ ≤ inflation K (Fintype.card G) := by
  let z := fun i => scalar (y i) (t i)
  let v := fun i => piece (R:=R) (M i) (z i)
  let u := fun i => point (R:=R) (z i)
  have close (i) : ∑ j, ‖v i j-u i j‖ ≤ 3*tol K :=
    deviation (size i) ((add_le_add (mul_le_mul_of_nonneg_left (scalar_norm (unit i) (y i))
      (by norm_num : (0:ℝ) ≤ 8)) le_rfl).trans (cut i))
  have one (i) : ∑ j, ‖u i j‖ = 1 := by
    rw [Fintype.sum_option]
    have norm : ‖Complex.exp (z i)‖ = 1 := norm_phase (y i * t i)
    simp [u,point,norm]
  have support (x) (h : ¬keep x) : ∏ i, u i (x i) = 0 := by
    have ne : x ≠ fun _ => none := by rintro rfl; exact h zero
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have total (i) : ∑ j, u i j = Complex.exp (z i) := by
    rw [Fintype.sum_option]
    simp [u,point]
  have e := filtered_product v u keep one close support
  simp_rw [total] at e
  unfold raw
  rw [regroup (fun i => bucket (R:=R) (M i)) (fun i j => term (z i) j.val) keep,← prod_exp]
  refine le_trans (le_of_eq ?_) e
  refine congrArg (fun a : ℂ => ‖a - ∏ i, Complex.exp (z i)‖) ?_
  apply sum_congr rfl
  intro a _
  by_cases h : keep a
  · rw [ite_eq_left h,ite_eq_left h]
    apply prod_congr rfl
    intro i _
    unfold v piece
    apply sum_congr rfl
    intro j _
    by_cases k : bucket (M i) j = a i <;> simp [k]
  rw [ite_eq_right h,ite_eq_right h]

end PartialComposition.PromiseGuard.Annulus
