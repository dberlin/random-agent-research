module

public import PromiseAnnulusWeighted

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] {R : ℕ}

def exponent (x : G → Fin R) (i : G) := (x i).val

omit [Fintype G] in
lemma exponent_inj : Function.Injective (exponent (G:=G) (R:=R)) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

def coeff (y : G → ℝ) (x : G → Fin R) := ∏ i, term ((y i:ℂ)*Complex.I) (x i).val

def joint (σ : Ω → ℂ) (y : Ω → G → ℝ) (keep : Ω → (G → Fin R) → Prop) (x : G → Fin R) :=
  ∑ s, σ s * (if keep s x then coeff (y s) x else 0)

lemma scalar_expand (y t : G → ℝ) (x : G → Fin R) :
    raw y t x = coeff y x * (mon (exponent x) t:ℂ) := by
  simp only [raw,coeff,mon,exponent,Complex.ofReal_prod,Complex.ofReal_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [scalar,Complex.ofReal_mul,term,term,div_mul_eq_mul_div,← mul_pow]
  ring

lemma joint_eval (σ : Ω → ℂ) (y : Ω → G → ℝ) (keep : Ω → (G → Fin R) → Prop) (t : G → ℝ) :
    (∑ x, joint σ y keep x * (mon (exponent x) t:ℂ)) =
      ∑ s, σ s * partialSum (keep s) (y s) t := by
  unfold joint partialSum
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro x _
  by_cases h : keep s x
  · rw [ite_eq_left h,ite_eq_left h,scalar_expand,mul_assoc]
  simp [h]

lemma joint_mass (σ : Ω → ℂ) (y : Ω → G → ℝ) (keep : Ω → (G → Fin R) → Prop)
    {d : ℕ} (tv : ∑ s, ‖σ s‖ ≤ 4) (budget : ∀ s, ∑ i, |y s i| ≤ d) :
    ∑ x, ‖joint σ y keep x‖ ≤ 4*Real.exp d := by
  have each (s) : ∑ x, ‖if keep s x then coeff (y s) x else 0‖ ≤ Real.exp d := by
    calc
      _ ≤ ∑ x : G → Fin R, ‖coeff (y s) x‖ := by
        apply sum_le_sum
        intro x _
        by_cases h : keep s x <;> simp [h]
      _ ≤ _ := by
        apply (abs_mass (fun i => (y s i:ℂ)*Complex.I) R).trans
        exact Real.exp_le_exp.mpr (by simpa using budget s)
  unfold joint
  apply (sum_le_sum (fun x _ => norm_sum_le _ _)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right tv (Real.exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (each s) (norm_nonneg _)

lemma annihilate (σ : Ω → ℂ) (y : Ω → G → ℝ) (keep : Ω → (G → Fin R) → Prop)
    (x : G → Fin R) (fixed : ∃ b : Prop, ∀ s, keep s x ↔ b)
    (vanish : ∑ s, σ s * ∏ i, (y s i:ℂ)^(x i).val = 0) : joint σ y keep x = 0 := by
  obtain ⟨b,same⟩ := fixed
  unfold joint
  by_cases h : b
  · let C := ∏ i, term Complex.I (x i).val
    have e (s) : coeff (y s) x = (∏ i, (y s i:ℂ)^(x i).val)*C := by
      unfold coeff C
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [term,term,mul_pow,mul_div_assoc]
    have eq (s) : σ s * (if keep s x then coeff (y s) x else 0) =
        (σ s * ∏ i, (y s i:ℂ)^(x i).val)*C := by
      rw [ite_eq_left ((same s).mpr h),e,mul_assoc]
    simp_rw [eq]
    rw [← sum_mul,vanish,zero_mul]
  apply sum_eq_zero
  intro s _
  rw [ite_eq_right (mt (same s).mp h),mul_zero]

end PartialComposition.PromiseGuard.Annulus
