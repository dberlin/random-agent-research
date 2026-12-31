module

public import QueryFourier

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset ProductLaw
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Restricted characters on a row need only be orthogonal up through the
    support of that row's multiplier and the support after a single flip. -/
def Orthogonal (ρ : Cube I → ℝ) (S : Finset I → Prop) :=
  ∀ s t, S s → S t → s ≠ t → ∑ x, ρ x * (walsh s x * walsh t x) = 0

lemma diagonal {ρ : Cube I → ℝ} {S : Finset I → Prop} (mass : ∑ x, ρ x = 1)
    (ortho : Orthogonal ρ S) (e : Equiv.Perm (Finset I)) (a : Finset I → ℝ)
    (supp : ∀ s, a s ≠ 0 → S (e s)) :
    sq ρ (fun x => ∑ s, a s * walsh (e s) x) = ∑ s, a s ^ 2 := by
  let f (s) (x) := a s * walsh (e s) x
  have pair (s t) : (∑ x, ρ x * (f s x * f t x)) = if s = t then a s ^ 2 else 0 := by
    have eq : (∑ x, ρ x * (f s x * f t x)) =
        a s * a t * ∑ x, ρ x * (walsh (e s) x * walsh (e t) x) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold f; ring
    rw [eq]
    by_cases st : s = t
    · subst t
      simp only [← pow_two,walsh_sq,mul_one,mass,ite_true]
    rw [ite_eq_right st]
    by_cases u : a s = 0
    · rw [u,zero_mul,zero_mul]
    by_cases v : a t = 0
    · rw [v,mul_zero,zero_mul]
    rw [ortho _ _ (supp s u) (supp t v) (e.injective.ne st),mul_zero]
  change (∑ x, ρ x * (∑ s, f s x)^2) = _
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp [pair,pow_two]

/-- The row laws already include the input normalization. -/
def joined (ρ : J → Cube I → ℝ) (p : J × Cube I) := (Fintype.card J:ℝ)⁻¹ * ρ p.1 p.2

def table (m : J → Finset I → ℝ) (p : J × Cube I) := kernel (m p.1) p.2

lemma joined_sq (ρ : J → Cube I → ℝ) (g : J × Cube I → ℝ) :
    sq (joined ρ) g = (Fintype.card J:ℝ)⁻¹ * ∑ j, sq (ρ j) (fun x => g (j,x)) := by
  simp only [sq,joined,Fintype.sum_prod_type,mul_sum,mul_assoc]

/-- Averaging over rows changes the multiplier bound to an RMS bound.
    In particular, a few bad rows are allowed at each frequency. -/
lemma averaged {ρ : J → Cube I → ℝ} {S : J → Finset I → Prop}
    (mass : ∀ j, ∑ x, ρ j x = 1) (ortho : ∀ j, Orthogonal (ρ j) (S j))
    (e : Equiv.Perm (Finset I)) (a : J → Finset I → ℝ)
    (supp : ∀ j s, a j s ≠ 0 → S j (e s)) {δ : ℝ}
    (rms : ∀ s, (Fintype.card J:ℝ)⁻¹ * (∑ j, (a j s)^2) ≤ δ) (f : Cube I → ℝ) :
    sq (joined ρ) (fun p => ∑ s, a p.1 s * walshCoeff f s * walsh (e s) p.2) ≤ δ * sq fair f := by
  rw [joined_sq,fair_sq]
  have h (j : J) := diagonal (mass j) (ortho j) e (fun s => a j s * walshCoeff f s)
    (fun s p => supp j s (left_ne_zero_of_mul p))
  simp only [h,mul_pow]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rms s) (sq_nonneg _)

end PartialComposition.Quantum.Comparison
