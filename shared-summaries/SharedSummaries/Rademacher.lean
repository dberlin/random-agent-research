module

public import SharedSummaries.Basic
public import SharedSummaries.MomentCore

@[expose] public section
noncomputable section
namespace SharedSummaries

private def flipAt {b : ℕ} (i : Fin b) (x : Word b) : Word b :=
  fun j => if j = i then x j + 1 else x j

private theorem flipAt_inv {b : ℕ} (i : Fin b) : Function.Involutive (flipAt i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipAt,h,add_assoc,show (1:Bit) + 1 = 0 by decide]

/-- Even moment of a sum of independent signs, including zero coefficients
and allowing arbitrary real weights of absolute value at most one. -/
theorem rademacher_moment {b : ℕ} (c : Fin b → ℝ) (hc : ∀ i, |c i| ≤ 1) (h : ℕ) :
    (∑ x : Word b, (∑ i, c i * sign (x i))^(2*h)) ≤ (2:ℝ)^b * (2*(h:ℝ)*b)^h := by
  let flip := fun i : Fin b => Equiv.mk (flipAt i) (flipAt i) (flipAt_inv i) (flipAt_inv i)
  have eq : ((Fintype.card (Word b)):ℝ) = (2:ℝ)^b := by rw [card_word]; push_cast; rfl
  rw [← eq]
  apply Moment.flip_moment (fun x i => c i * sign (x i)) flip
  · intro x i
    rw [abs_mul,abs_sign,mul_one]
    exact hc i
  · intro x i j
    change c j * sign (flipAt i x j) = _
    by_cases h : j = i
    · simp [h,flipAt,sign_add,show sign 1 = -1 by simp [sign]]
    · simp [h,flipAt]

#print axioms rademacher_moment
end SharedSummaries
