module

public import FormulaComposition.DualExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Smooth

open Finset

variable {k D u : ℕ} {X : Type} [Fintype X] [Nonempty X]

noncomputable def cov (r s : X → Bool) := overlap (centered r) (centered s)

omit [Nonempty X] in
private theorem tensor_product (f g : Fin k → X → ℝ) :
    overlap (fun x : Fin k → X => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) =
      ∏ i, overlap (f i) (g i) := by
  unfold overlap
  simp_rw [← prod_mul_distrib]
  exact expUnif_pi (fun i x => f i x * g i x)

private noncomputable def part (R : Tables k X) (S : Finset (Fin k)) (i : Fin k) (x : X) :=
  if i ∈ S then centered (R i) x else 1

omit [Nonempty X] in
private theorem expand_tensor (R : Tables k X) (S : Finset (Fin k)) (x : Fin k → X) :
    tensor R S x = ∏ i, part R S i (x i) := by
  simp [part, tensor]

/-- Under the input law, different tensor supports are exactly orthogonal,
even for two independently chosen tables with unequal weights. -/
theorem tensor_kernel (R Q : Tables k X) (S T : Finset (Fin k)) :
    overlap (tensor R S) (tensor Q T) = if S = T then ∏ i ∈ S, cov (R i) (Q i) else 0 := by
  rw [show tensor R S = _ from funext (expand_tensor R S),
    show tensor Q T = _ from funext (expand_tensor Q T), tensor_product]
  split
  · next h =>
      subst T
      have he (i) : overlap (part R S i) (part Q S i) = if i ∈ S then cov (R i) (Q i) else 1 := by
        by_cases h : i ∈ S
        · simp [part, h, cov, overlap]
        · simp [part, h, overlap, expUnif_const]
      simp [he]
  · next h =>
      obtain ⟨i, hi⟩ := not_forall.mp (fun e => h (Finset.ext e))
      apply prod_eq_zero (mem_univ i)
      by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
        simp [a, b, overlap, part, centered_zero] at hi ⊢

/-- The correlation kernel of two dual-weighted compositions. -/
theorem density_kernel {R Q : Tables k X} (hr : Full R) (hq : Full Q) (ψ : Bits k → ℝ) :
    overlap (density ψ R) (density ψ Q) = ∑ S : Finset (Fin k),
      coeff ψ R S * coeff ψ Q S * ∏ i ∈ S, cov (R i) (Q i) := by
  rw [show density ψ R = _ from funext (density_expansion hr ψ),
    show density ψ Q = _ from funext (density_expansion hq ψ)]
  rw [overlap_sum_left univ (fun S x => coeff ψ R S * tensor R S x)]
  apply sum_congr rfl
  intro S _
  rw [overlap_scale, overlap_sum_right univ _ (fun T x => coeff ψ Q T * tensor Q T x)]
  have he (T) : overlap (tensor R S) (fun x => coeff ψ Q T * tensor Q T x) =
      coeff ψ Q T * overlap (tensor R S) (tensor Q T) := by
    unfold overlap
    simp_rw [mul_left_comm _ (coeff ψ Q T), expUnif_mul]
  simp [he, tensor_kernel, mul_ite, mul_assoc]

theorem Balanced.cov_eq {R : Tables k X} (h : Balanced R) (i : Fin k) : cov (R i) (R i) = 1 := by
  apply overlap_sign_self
  intro x; simp [centered, h i]

theorem Balanced.parseval {R : Tables k X} (h : Balanced R) (ψ : Bits k → ℝ) :
    ∑ S : Finset (Fin k), fourier ψ S ^ 2 = expUnif (fun z => ψ z ^ 2) := by
  have hh := density_kernel h.full h.full ψ
  have he := change_measure h.full ψ ψ
  have hd : density ψ R = fun x => ψ (output R x) := funext (h.density_eq ψ)
  rw [hd] at hh he
  simp only [h.coeff_eq, h.cov_eq, prod_const_one, mul_one, ← sq] at hh
  rw [← hh, he]
  simp [overlap, sq]

private def localMonomial (T : Finset (Coord k u)) (j : Fin k) (x : Bits u) :=
  ∏ i ∈ T, if i.1 = j then boolSign (x i.2) else 1

private theorem tensor_raw (R : Tables k (Bits u)) (S : Finset (Fin k)) (T : Finset (Coord k u))
    (h : T.card < S.card) :
    overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (tensor R S) = 0 := by
  have he (x : Fin k → Bits u) : (∏ i ∈ T, boolSign (flatten x i)) =
      ∏ j, localMonomial T j (x j) := by
    unfold localMonomial; rw [prod_comm (s := univ) (t := T)]; simp [flatten]
  rw [show (fun x => ∏ i ∈ T, boolSign (flatten x i)) = _ from funext he,
    show tensor R S = _ from funext (expand_tensor R S), tensor_product]
  have hn : ¬ S ⊆ T.image Prod.fst := fun hh => h.not_ge ((card_le_card hh).trans card_image_le)
  obtain ⟨i, hi, hj⟩ := not_subset.mp hn
  apply prod_eq_zero (mem_univ i)
  have hl (x) : localMonomial T i x = 1 := prod_eq_one fun p hp =>
    ite_eq_right (fun e => hj (mem_image.mpr ⟨p, hp, e⟩))
  simp [overlap, hl, part, hi, centered_zero]

theorem raw_zero {ψ : Bits k → ℝ} (hp : ∀ S, S.card < D → fourier ψ S = 0)
    {R : Tables k (Bits u)} (hr : Full R) (T : Finset (Coord k u)) (h : T.card < D) :
    overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (density ψ R) = 0 := by
  rw [show density ψ R = _ from funext (density_expansion hr ψ),
    overlap_sum_right univ _ (fun S x => coeff ψ R S * tensor R S x)]
  apply sum_eq_zero
  intro S _
  by_cases hs : S.card < D
  · simp [coeff_zero hp R S hs, overlap, expUnif]
  have ht := tensor_raw R S T (h.trans_le (le_of_not_gt hs))
  unfold overlap at ht ⊢
  simp_rw [mul_left_comm _ (coeff ψ R S), expUnif_mul, ht, mul_zero]

end FormulaComposition.Smooth
