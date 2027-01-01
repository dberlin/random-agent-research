module

public import PromiseGuardMarkov

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Polynomial
open scoped Classical
variable {d : ℕ} {A : ℝ}

/-- Both endpoints are allowed. Reflect the input for a negative
location, and reflect the output for the other derivative inequality. -/
lemma derivative_lower (P : ℝ[X]) (deg : P.natDegree ≤ d)
    (bound : ∀ t, |t| ≤ 1 → |P.eval t| ≤ A) (pos : 0 < A)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    -(4*(d:ℝ)^2*A) ≤ P.derivative.eval x := by
  let Q : ℝ[X] := C A⁻¹ * P
  have qd : Q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans deg
  have qb (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |Q.eval t| ≤ 4/3 := by
    rw [show Q = C A⁻¹ * P from rfl,eval_mul,eval_C,abs_mul,abs_of_pos (inv_pos.mpr pos),
      inv_mul_le_iff₀ pos]
    linarith only [pos,bound t (abs_le.mpr ht)]
  have a := PromiseGuard.tangent Q qd qb lo hi
  unfold Q at a
  rw [derivative_C_mul,eval_mul,eval_C,le_inv_mul_iff₀ pos] at a
  linarith

lemma derivative_right (P : ℝ[X]) (deg : P.natDegree ≤ d)
    (bound : ∀ t, |t| ≤ 1 → |P.eval t| ≤ A) (pos : 0 < A)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    |P.derivative.eval x| ≤ 4*(d:ℝ)^2*A := by
  have ne := derivative_lower (d:=d) (-P) (by simpa using deg)
    (fun t h => by simpa using bound t h) pos lo hi
  rw [map_neg,eval_neg] at ne
  exact abs_le.mpr ⟨derivative_lower P deg bound pos lo hi,by linarith⟩

lemma derivative_bound (P : ℝ[X]) (deg : P.natDegree ≤ d)
    (bound : ∀ t, |t| ≤ 1 → |P.eval t| ≤ A) (pos : 0 < A) :
    ∀ x, |x| ≤ 1 → |P.derivative.eval x| ≤ 4*(d:ℝ)^2*A := by
  intro x unit
  rcases le_total 0 x with h|h
  · exact derivative_right P deg bound pos h (abs_le.mp unit).2
  have de : (P.comp (-X)).natDegree ≤ d := natDegree_comp_le.trans (by simpa using deg)
  have cap (y) (hy : |y| ≤ 1) : |(P.comp (-X)).eval y| ≤ A := by
    simpa using bound (-y) (by rwa [abs_neg])
  have a := derivative_right _ de cap pos (neg_nonneg.mpr h) (by linarith [(abs_le.mp unit).1])
  simpa [derivative_comp] using a

/-- Univariate coefficient lemma at any index, including the constant
coefficient. The estimate never charges a factor for index zero. -/
lemma coefficient_bound (P : ℝ[X]) (deg : P.natDegree ≤ d) (dp : 0 < d)
    (bound : ∀ t, |t| ≤ 1 → |P.eval t| ≤ A) (pos : 0 < A) (j : ℕ) :
    |P.coeff j| ≤ (4*(d:ℝ)^2)^j*A := by
  induction j generalizing P A with
  | zero => simpa only [pow_zero,one_mul,coeff_zero_eq_eval_zero] using bound 0 (by simp)
  | succ j ih =>
    have low : P.derivative.natDegree ≤ d := (natDegree_derivative_le P).trans
      ((Nat.sub_le _ _).trans deg)
    have a := ih P.derivative low (derivative_bound P deg bound pos) (by positivity)
    rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((j:ℝ)+1))] at a
    rw [pow_succ,mul_assoc]
    exact le_trans (le_mul_of_one_le_right (abs_nonneg _) (by simp : 1 ≤ (j:ℝ)+1)) a

end PartialComposition.Sharp
