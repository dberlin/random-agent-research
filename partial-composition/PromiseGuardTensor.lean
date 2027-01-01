module

public import PromiseCodeTensor

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

/-- One independent power in each class, also allowing exponent zero. -/
abbrev Domain (J : G → Type) (α : G → ℕ) := ∀ i, Fin (α i) → J i

def lift (α : G → ℕ) (u : ∀ i, J i → ℝ) (z : Domain J α) :=
  ∏ i, power (α i) (u i) (z i)

lemma lift_corr (α : G → ℕ) (u v : ∀ i, J i → ℝ) :
    corr (lift α u) (lift α v) = ∏ i, corr (u i) (v i) ^ α i := by
  have e (i : G) := power_corr (α i) (u i) (v i)
  simp_rw [← e]
  unfold lift corr Domain
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun i => Fin (α i) → J i)
    (fun i z => power (α i) (u i) z * power (α i) (v i) z),
    prod_div_distrib,Fintype.card_pi,Nat.cast_prod]

variable [∀ i, Nonempty (J i)]

def scores (c : ∀ i, A → Cube (J i)) (y : ∀ i, J i → ℝ) (a : A) (i : G) :=
  corr (word (c i) a) (y i)

def mon (α : G → ℕ) (t : G → ℝ) := ∏ i, t i ^ α i

theorem gram (α : G → ℕ) (c : ∀ i, A → Cube (J i)) (y : ∀ i, J i → ℝ)
    (unit : ∀ i j, |y i j| ≤ 1) {δ : G → ℝ} (nn : ∀ i, 0 ≤ δ i)
    (coh : ∀ i a b, a ≠ b → |corr (word (c i) a) (word (c i) b)| ≤ δ i)
    (paid : Fintype.card A * ∏ i, δ i ^ α i ≤ 1) :
    ∑ a, mon α (scores c y a)^2 ≤ 2 := by
  let v := fun a => lift α (fun i => word (c i) a)
  have norm : corr (lift α y) (lift α y) ≤ 1 := by
    apply unit_square
    intro z
    unfold lift power
    rw [abs_prod]
    refine prod_le_one₀ (fun i _ => abs_nonneg _) ?_
    intro i _
    rw [abs_prod]
    exact prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => unit _ _)
  have rows (a : A) : ∑ b, |corr (v a) (v b)| ≤ 2 := by
    have one : corr (v a) (v a) = 1 := by simp [v,lift_corr,diagonal]
    rw [← sum_erase_add _ _ (mem_univ a),one,abs_one]
    apply add_le_of_le_sub_right
    rw [show (2:ℝ)-1 = 1 by norm_num]
    calc
      _ ≤ ∑ _b ∈ univ.erase a, ∏ i, δ i ^ α i := by
        apply sum_le_sum
        intro b hb
        unfold v
        rw [lift_corr,abs_prod]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
        intro i _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (coh i a b (Ne.symm (mem_erase.mp hb).1)) _
      _ ≤ ∑ _b : A, ∏ i, δ i ^ α i := sum_le_univ_sum_of_nonneg fun _ =>
        prod_nonneg fun i _ => pow_nonneg (nn i) _
      _ ≤ _ := by simpa only [sum_const,card_univ,nsmul_eq_mul] using paid
  simpa only [v,lift_corr,mon,scores] using bessel v (lift α y) norm rows

end PartialComposition.PromiseGuard
