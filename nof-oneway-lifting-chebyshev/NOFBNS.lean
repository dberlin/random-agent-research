module

public import NOFCore

@[expose] public section
noncomputable section
open Finset Classical
open scoped ComplexConjugate
namespace NOF

variable {I J A : Type} {k : ℕ}

theorem Cylinder.binary {C : Board k A → ℝ} (h : Cylinder C) (z : Board k A) :
    C z = 0 ∨ C z = 1 := by
  obtain ⟨_,_,e⟩ := h
  rw [e]; split <;> simp

theorem Cylinder.peel {C : Board (k+1) A → ℝ} (h : Cylinder C) [Nonempty A] :
    ∃ (u : Board k A → ℝ) (D : A → Board k A → ℝ), (∀ z, |u z| ≤ 1) ∧
      (∀ a, Cylinder (D a)) ∧ ∀ a z, C (Fin.cons a z) = u z * D a z := by
  obtain ⟨φ,hφ,e⟩ := h
  obtain ⟨o⟩ := ‹Nonempty A›
  let u := fun z : Board k A => if φ 0 (Fin.cons o z) then (1:ℝ) else 0
  let D := fun (a : A) (z : Board k A) =>
    @ite ℝ (∀ j : Fin k, φ j.succ (Fin.cons a z)) (Classical.propDecidable _) 1 0
  refine ⟨u,D,fun z => by unfold u; split <;> norm_num,fun a => ?_,fun a z => ?_⟩
  · refine ⟨fun j z => φ j.succ (Fin.cons a z),fun j x z hx => hφ _ _ _ ?_,fun _ => rfl⟩
    intro i hi
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [hx i (by simpa using hi)]
  · have same (a b : A) : Same 0 (Fin.cons a z) (Fin.cons b z) := by
      intro i hi; cases i using Fin.cases <;> simp_all
    have he : φ 0 (Fin.cons a z) ↔ φ 0 (Fin.cons o z) :=
      ⟨hφ _ _ _ (same a o),hφ _ _ _ (same o a)⟩
    rw [e]
    by_cases hu : φ 0 (Fin.cons o z) <;> simp [Fin.forall_fin_succ, he, hu, u, D]

namespace Law
variable [Fintype I] [Fintype J]

def Z (d : Law I) (f : I → ℂ) := ∑ i, (d.p i : ℂ) * f i

theorem real_Z (d : Law I) (f : I → ℝ) : d.Z (fun i => f i) = (d.E f : ℂ) := by
  simp [Z,E]

theorem Z_le (d : Law I) (f : I → ℂ) : ‖d.Z f‖ ≤ d.E fun i => ‖f i‖ := by
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (d.pos i)]

theorem Z_scale (d : Law I) (a : ℂ) (f : I → ℂ) :
    d.Z (fun i => a * f i) = a * d.Z f := by simp only [Z,mul_sum,mul_left_comm]

theorem Z_comm (d : Law I) (e : Law J) (f : I → J → ℂ) :
    d.Z (fun i => e.Z (f i)) = e.Z fun j => d.Z fun i => f i j := by
  simp only [Z,mul_sum]; rw [sum_comm]; simp only [mul_left_comm]

theorem square (d : Law I) (f : I → ℝ) : d.E f ^ 2 ≤ d.E (fun i => f i ^ 2) := by
  have h := d.mono (f := fun i => 2 * d.E f * f i - (d.E f)^2) (g := fun i => f i ^ 2)
    (fun i => by nlinarith [sq_nonneg (f i - d.E f)])
  rw [sub,scale,const] at h
  linarith

theorem jensen (d : Law I) (f : I → ℝ) (n : ℕ) : d.E f ^ (2^n : ℕ) ≤ d.E (fun i => f i ^ (2^n : ℕ)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (d.square f) _).trans (ih _)

theorem norm_square (d : Law I) (f : I → ℂ) :
    ((‖d.Z f‖^2 : ℝ) : ℂ) = d.Z fun i => d.Z fun j => f i * conj (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [Z, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- One Cauchy–Schwarz elimination, retaining the paired correlations. -/
theorem eliminate (d : Law I) (e : Law J) (u : J → ℝ) (hu : ∀ z, |u z| ≤ 1)
    (F : I → J → ℂ) (n : ℕ) :
    ‖e.Z (fun z => u z * d.Z fun a => F a z)‖ ^ (2^(n+1) : ℕ) ≤
    d.E fun a => d.E fun b => ‖e.Z fun z => F a z * conj (F b z)‖ ^ (2^n : ℕ) := by
  have h₁ : ‖e.Z (fun z => u z * d.Z fun a => F a z)‖ ^ 2 ≤
      e.E fun z => ‖d.Z fun a => F a z‖ ^ 2 := by
    apply le_trans _ (e.square fun z => ‖d.Z fun a => F a z‖)
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (e.Z_le _).trans
    apply e.mono; intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu z)
  have h₂ : e.E (fun z => ‖d.Z fun a => F a z‖ ^ 2) ≤
      d.E fun a => d.E fun b => ‖e.Z fun z => F a z * conj (F b z)‖ := by
    apply le_trans (Real.le_norm_self _)
    rw [← Complex.norm_real, ← real_Z]
    simp_rw [norm_square]
    rw [Z_comm]
    exact (d.Z_le _).trans (d.mono fun a => by rw [Z_comm]; exact d.Z_le _)
  rw [pow_succ' 2 n, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (h₁.trans h₂) _).trans
    ((d.jensen _ n).trans (d.mono fun a => d.jensen _ n))

variable [Nonempty I] [Nonempty J]

theorem Z_reindex (e : I ≃ J) (f : J → ℂ) : (uniform J).Z f = (uniform I).Z (fun i => f (e i)) := by
  simp only [Z, uniform, ← Fintype.card_congr e]
  exact (Equiv.sum_comp e (fun j => (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) * f j)).symm

theorem Z_pair (f : I × J → ℂ) : (uniform (I × J)).Z f =
    (uniform I).Z fun i => (uniform J).Z fun j => f (i,j) := by
  simp only [Z,uniform,Fintype.card_prod,Nat.cast_mul,mul_inv,Complex.ofReal_mul,
    Fintype.sum_prod_type,mul_sum,mul_assoc]

end Law
end NOF
