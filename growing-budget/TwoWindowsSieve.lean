module

public import TwoWindowsSpacing
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-! A finite large sieve via a triangular weight. Each frequency `k < N`
occurs at least `N` times as `i - j` on the square `[0,2N)²`; opening the
square on that larger set produces the summable squared kernel. -/
@[expose] public section
namespace GrowingBudget.Windows
noncomputable section
open Finset
open scoped ComplexConjugate

private def edge (p : ℕ × ℕ) (x : ℝ) := phase (((p.1:ℝ)-p.2)*x)

private theorem edge_gram (N : ℕ) (x y : ℝ) :
    (∑ p ∈ range (2*N) ×ˢ range (2*N), edge p x * conj (edge p y)) =
      kernel N (x-y) * conj (kernel N (x-y)) := by
  rw [sum_product, kernel, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change phase (((i:ℝ)-j)*x) * star (phase (((i:ℝ)-j)*y)) =
    phase (i*(x-y)) * star (phase (j*(x-y)))
  rw [← phase_sub, ← phase_sub]
  congr 1
  ring

private theorem norm_sum_sq {ι : Type} (A : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ A, ‖f i‖^2) = ‖∑ i ∈ A, f i * conj (f i)‖ := by
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

private theorem kernel_even (N : ℕ) (x y : ℝ) :
    ‖kernel N (x-y)‖ = ‖kernel N (y-x)‖ := by
  rw [← Complex.norm_conj (kernel N (y-x)), kernel, kernel, map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  change phase (k*(x-y)) = star (phase (k*(y-x)))
  rw [← phase_neg, ← mul_neg, neg_sub]

private def dual (S : Finset ℚ) (z : ℚ → ℝ) (u : ℚ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ x ∈ S, u x * edge p (z x)

private theorem dual_bound {S : Finset ℚ} {N : ℕ} (z : ℚ → ℝ) (u : ℚ → ℂ)
    (hrow : ∀ t, (∑ x ∈ S, ‖kernel N (z x-t)‖^2) ≤ 16*(N:ℝ)^2) :
    (∑ p ∈ range (2*N) ×ˢ range (2*N), ‖dual S z u p‖^2) ≤
      16*(N:ℝ)^2 * ∑ x ∈ S, ‖u x‖^2 := by
  let R := range (2*N) ×ˢ range (2*N)
  have expand : (∑ p ∈ R, dual S z u p * conj (dual S z u p)) =
      ∑ x ∈ S, ∑ y ∈ S, (u x * conj (u y)) *
        (kernel N (z x-z y) * conj (kernel N (z x-z y))) := by
    conv_rhs => rw [sum_comm]
    unfold dual
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← edge_gram, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let w := fun x y => ‖kernel N (z x-z y)‖^2
  let a := fun x y => ‖u x‖^2 * w x y
  have row : (∑ x ∈ S, ∑ y ∈ S, a x y) ≤ 16*(N:ℝ)^2 * ∑ x ∈ S, ‖u x‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    unfold a w
    simp_rw [kernel_even N (z x)]
    rw [← mul_sum, mul_comm (16*(N:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (hrow _) (sq_nonneg _)
  rw [norm_sum_sq, expand]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (a x y + a y x)/2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
      simp only [norm_mul, Complex.norm_conj, a, w, kernel_even N (z y) (z x)]
      nlinarith only [mul_nonneg (sq_nonneg (‖u x‖-‖u y‖)) (sq_nonneg ‖kernel N (z x-z y)‖)]
    _ = ∑ x ∈ S, ∑ y ∈ S, a x y := by
      simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      rw [sum_comm (f := fun x y => a y x)]
      ring
    _ ≤ _ := row

/-- Sampling a polynomial whose coefficients are one on an arbitrary subset
of `[0,N)` and zero elsewhere. The bound is independent of the left endpoint
of the digit window. -/
theorem large_sieve {n : ℕ} {S : Finset ℚ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^n)
    (s : ℕ) (A : Finset ℕ) (hA : A ⊆ range (2^(2*n))) :
    (∑ x ∈ S, ‖∑ k ∈ A, phase (k*(2^s*(x:ℝ)))‖^2) ≤
      16 * (2:ℝ)^(2*n) * A.card := by
  let N := 2^(2*n)
  let z := fun x : ℚ => 2^s*(x:ℝ)
  let f := fun x => ∑ k ∈ A, phase (k*z x)
  let u := fun x => conj (f x)
  let F := dual S z u
  let E := ∑ x ∈ S, ‖f x‖^2
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hu : (∑ p ∈ range (2*N) ×ˢ range (2*N), ‖F p‖^2) ≤ 16*(N:ℝ)^2 * E := by
    have row (t : ℝ) : (∑ x ∈ S, ‖kernel N (z x-t)‖^2) ≤ 16*(N:ℝ)^2 := by
      simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using kernel_sum hS s t
    simpa only [F, u, Complex.norm_conj] using dual_bound z u row
  let shift := fun p : ℕ × ℕ => (p.1+p.2,p.2)
  let D := A ×ˢ range N
  have inj : Set.InjOn shift D := by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ e
    simp [shift] at e ⊢
    omega
  have sub : D.image shift ⊆ range (2*N) ×ˢ range (2*N) := by
    intro p hp
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have hi' : i < N := mem_range.mp (hA hi)
    have hj' := mem_range.mp hj
    simp [shift]; omega
  have energy : (∑ p ∈ D, ‖F (shift p)‖^2) ≤ 16*(N:ℝ)^2 * E := by
    rw [← sum_image (f := fun p => ‖F p‖^2) inj]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans hu
  have main : ‖∑ p ∈ D, F (shift p)‖ = N * E := by
    have one (j : ℕ) : (∑ i ∈ A, F (shift (i,j))) = ∑ x ∈ S, f x * conj (f x) := by
      unfold F dual
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, mul_comm]
      simp [shift, edge, f, u]
    unfold D
    rw [sum_product, sum_comm, sum_congr rfl (fun j _ => one j), sum_const, card_range,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast, ← norm_sum_sq]
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun p => ‖F (shift p)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have bound := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le D (fun p => F (shift p))) 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)))
  rw [main, show D.card = A.card * N by simp [D], Nat.cast_mul] at bound
  have res : E ≤ 16 * (N:ℝ) * A.card := by
    rcases hE.eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 * E by positivity)
    linarith only [bound]
  simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using res

#print axioms large_sieve
end
end GrowingBudget.Windows
