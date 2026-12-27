module

public import MoveMoments
public import MoveLaw

@[expose] public section
noncomputable section
namespace Move
open JumpCharge Finset
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

/-- No positive lower bound on variance or degree is needed for the constant case. -/
theorem constant (hp : Poly univ 0 P) (x : Cube I) (H : Finset I) (ε r : ℝ) :
    localSum P univ x = 0 ∧ cost ε (P x) (P (flip x H)) = 0 ∧
    relativeMove ε (P x) (P (flip x H)) = 0 ∧ liveCost P ε H x = 0 ∧
    liveMove P ε x H = 0 ∧ modal P r x H = 0 ∧ fraction P H x = 0 := by
  have he (z : Cube I) : P z = TransportPin.coeff P ∅ := by
    refine (TransportPin.expansion hp z).symm.trans ?_
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [walsh]
    intro S _ hs
    rw [TransportPin.coeff_degree hp S (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)),smul_zero]
  have hj (z : Cube I) : P (overwrite x H z) = P x := (he _).trans (he x).symm
  have hσ := live_second_moment P x H (P x)
  simp only [hj,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),expect_const univ_nonempty] at hσ
  have hz : liveSigma P x H ^2 = 0 := by nlinarith [sq_nonneg ‖liveMean P x H - P x‖]
  refine ⟨?_,?_,?_,?_,liveMove_of_constant P ε x H _ hj,modal_of_constant P r x H _ hj,?_⟩
  · simp [localSum,detector,he,D]
  · simp [cost,he,D]
  · simp [he]
  · simp [liveCost,hj,cost,D]
  · simp [fraction,hz]

/-- Unit witness specialization of the local movement tail. -/
theorem uniform_tail (hp : Poly univ d P) (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K) :
    (𝔼 x, if K ≤ localSum P univ x then (1 : ℝ) else 0) ≤ 3*C*(d : ℝ)^2 / Real.sqrt K := by
  simpa [weighted,size,Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),div_eq_mul_inv] using
    relative_tail hp hd (Poly.const univ 0 (1 : ℝ)) hK

theorem uniform_threshold {Q : Cube I → ℝ} (hq : Poly univ d Q) (hd : 1 ≤ d) (zero : Bool) :
    (𝔼 x, sensitivity Q zero x) ≤ 6*C*(d : ℝ)^2 * Real.sqrt (Fintype.card I) ∧
    (𝔼 x, Real.sqrt (sensitivity Q zero x)) ≤ 3*C*(d : ℝ)^2 * (1+Real.log (Fintype.card I)) := by
  simpa [weighted,size] using And.intro (threshold_mean hq hd (Poly.const univ 0 (1 : ℝ)) zero)
    (threshold_surface hq hd (Poly.const univ 0 (1 : ℝ)) zero)

end Move
#print axioms Move.constant
#print axioms Move.uniform_tail
#print axioms Move.uniform_threshold
