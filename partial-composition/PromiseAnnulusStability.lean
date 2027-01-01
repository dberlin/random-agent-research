module

public import PromiseAnnulusScalar

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

omit [Fintype G] in
lemma product_delta (s : Finset G) (u v : G → ℂ) :
    ‖(∏ i ∈ s, v i) - ∏ i ∈ s, u i‖ ≤
      (∏ i ∈ s, (‖u i‖ + ‖v i-u i‖)) - ∏ i ∈ s, ‖u i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    simp only [prod_insert h]
    have e : v a * (∏ i ∈ s, v i) - u a * (∏ i ∈ s, u i) =
        v a * ((∏ i ∈ s, v i) - ∏ i ∈ s, u i) + (v a-u a) * (∏ i ∈ s, u i) := by ring
    rw [e]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_prod]
    have step : ‖v a‖ ≤ ‖u a‖ + ‖v a-u a‖ := by
      have z := norm_add_le (u a) (v a-u a)
      rwa [show u a + (v a-u a) = v a by ring] at z
    apply (add_le_add (mul_le_mul step ih (norm_nonneg _) (by positivity)) le_rfl).trans
    exact le_of_eq (by ring)

/-- Stability under *any* deletion of joint outcomes that leaves the
central outcome in place; the bound is independent of the outcome count. -/
theorem filtered_product {T : Type} [Fintype T] (v u : G → T → ℂ) (keep : (G → T) → Prop)
    {ε : ℝ} (norm : ∀ i, ∑ j, ‖u i j‖ = 1)
    (err : ∀ i, ∑ j, ‖v i j-u i j‖ ≤ ε)
    (support : ∀ x, ¬keep x → ∏ i, u i (x i) = 0) :
    ‖(∑ x, if keep x then ∏ i, v i (x i) else 0) - ∏ i, ∑ j, u i j‖ ≤
      (1+ε)^Fintype.card G-1 := by
  rw [Fintype.prod_sum u,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  let b := fun i j => ‖u i j‖+‖v i j-u i j‖
  calc
    _ ≤ ∑ x : G → T, ((∏ i, b i (x i)) - ∏ i, ‖u i (x i)‖) := by
      apply sum_le_sum
      intro x _
      have e := product_delta univ (fun i => u i (x i)) (fun i => v i (x i))
      split
      · exact e
      rename_i h
      rw [support x h,sub_zero,norm_zero]
      exact (norm_nonneg _).trans e
    _ ≤ _ := by
      rw [sum_sub_distrib,← Fintype.prod_sum b,← Fintype.prod_sum (fun i j => ‖u i j‖)]
      simp only [norm,prod_const_one]
      apply sub_le_sub _ le_rfl
      calc
        _ ≤ ∏ _i : G, (1+ε) := by
          refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
          intro i _
          unfold b
          rw [sum_add_distrib,norm]
          exact add_le_add le_rfl (err i)
        _ = _ := by simp

end PartialComposition.PromiseGuard.Annulus
