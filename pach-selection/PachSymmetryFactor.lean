module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection

/-- The Fu–Li symmetry fraction in Proposition 4. -/
def symmetryFactor (d : ℕ) := ((2*d).choose d:ℝ) / ((3*d).choose d:ℝ)

lemma symmetryFactor_pos (d : ℕ) : 0 < symmetryFactor d := by
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

lemma symmetryFactor_le_one (d : ℕ) : symmetryFactor d ≤ 1 := by
  have h : (0:ℝ) < (3*d).choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [symmetryFactor,div_le_one h]
  exact Nat.cast_le.mpr (Nat.choose_le_choose d (by omega))

lemma symmetryFactor_factorial (d : ℕ) : symmetryFactor d =
    ((2*d).factorial:ℝ)^2 / ((d.factorial:ℝ)*(3*d).factorial) := by
  have h₁ : ((2*d).choose d:ℝ)*d.factorial*d.factorial = (2*d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2*d by omega)
    rw [show 2*d-d = d by omega] at h
    exact_mod_cast h
  have h₂ : ((3*d).choose d:ℝ)*d.factorial*(2*d).factorial = (3*d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 3*d by omega)
    rw [show 3*d-d = 2*d by omega] at h
    exact_mod_cast h
  have h : (0:ℝ) < (3*d).choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [symmetryFactor,div_eq_div_iff h.ne' (by positivity),← h₂,← h₁]
  ring

lemma symmetryFactor_step (d : ℕ) : symmetryFactor (d+1) = symmetryFactor d *
    (4*(2*(d:ℝ)+1)^2 / (3*(3*d+2)*(3*d+1))) := by
  rw [symmetryFactor_factorial,symmetryFactor_factorial,show 2*(d+1) = 2*d+1+1 by omega,
    show 3*(d+1) = 3*d+1+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

lemma symmetryFactor_lower (d : ℕ) : (16/27:ℝ)^d ≤ symmetryFactor d := by
  induction d with
  | zero => simp [symmetryFactor]
  | succ d ih =>
    rw [pow_succ,symmetryFactor_step]
    refine mul_le_mul ih ?_ (by norm_num) (symmetryFactor_pos d).le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

end PachSelection
