module

public import SmallComposition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace PartialComposition.SmallError
open Real Finset

/-- In the full error range of the statement, rounding binary precision
    to an integer costs only a constant factor and no additive term. -/
lemma precision_price {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/3) :
    (digits ε : ℝ) ≤ 4 * log (1/ε) := by
  have l : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have lo := l.trans (log_le_log (by norm_num) (show 2 ≤ 1/ε by
    rw [le_div_iff₀ hε]
    linarith))
  cases eq : digits ε with
  | zero => rw [Nat.cast_zero]; linarith
  | succ d =>
    have h : (2:ℝ)^d < 1/ε := by
      by_contra! h
      have z := digits_le h
      omega
    have p := log_le_log (by positivity) h.le
    rw [log_pow] at p
    rw [Nat.cast_succ]
    linarith only [p,lo,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d)]

/-- Proposition 9 with a real logarithm and a single absolute constant
    chosen before the block family and the legal error parameter. -/
theorem small_estimate : ∃ K : ℝ, 0 < K ∧ ∀ (I : Type) [Fintype I] (J : I → Type)
    [∀ i, Fintype (J i)] (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (ε : ℝ), 0 < ε → ε ≤ 1/3 →
    (cost (blocks J) (composition f g) ε : ℝ) ≤ K * ((cost (ordinary I) f ε : ℝ) + log (1/ε)) *
      (univ.sup (fun i => bdeg (g i)) : ℕ) := by
  obtain ⟨C,hC,h⟩ := small_composition
  refine ⟨4*C,by positivity,?_⟩
  intro I inst J fin f g ε hε he
  have p := (Nat.cast_le (α:=ℝ)).mpr (h I J f g ε hε he)
  push_cast at p
  refine p.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_comm 4 (C:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [precision_price hε he,Nat.cast_nonneg (α:=ℝ) (cost (ordinary I) f ε)]

end PartialComposition.SmallError
