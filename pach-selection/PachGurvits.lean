module

public import PachSharpRay
public import PachDeterminant
public import PachFloor

@[expose] public section
noncomputable section
namespace PachSelection.ExactFloor
open Finset Matrix
variable {d : ℕ}

lemma floor_succ (d : ℕ) : determinantFloor (d+1) = determinantFloor d * ((d:ℝ)/(d+1))^d := by
  by_cases hz : d = 0
  · subst d; norm_num [determinantFloor]
  have hd : 0 < (d:ℝ) := by positivity
  rw [determinantFloor,determinantFloor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,
    pow_succ,div_pow]
  field_simp

open MvPolynomial in
lemma pencil_degree (A : Fin d → Matrix (Fin d) (Fin d) ℝ) :
    (momentPencil A).totalDegree ≤ d := by
  rw [momentPencil,Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  have he : ∑ _i : Fin d, (1:ℕ) = d := by simp
  refine le_trans (b := ∑ _i : Fin d, (1:ℕ)) ?_ he.le
  apply sum_le_sum
  intro i _
  rw [Matrix.of_apply]
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

lemma next_degree (p : GroupedPolynomial (d+1)) (hd : (groupedDiagonal p).totalDegree ≤ d+1) :
    (groupedDiagonal (groupedStep p)).totalDegree ≤ d := by
  rw [groupedDiagonal_step]
  by_cases h : (MvPolynomial.finSuccEquiv ℝ d (groupedDiagonal p)).coeff 1 = 0
  · rw [h,MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  exact Nat.le_of_succ_le_succ ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le
    (groupedDiagonal p) 1 h).trans hd)

/-- Eliminate the whole pair on its diagonal, using the actual degree
of that slice instead of the exponential envelope for a generic shift. -/
lemma sharp_step {p : GroupedPolynomial (d+1)} {L : ℝ} (hL : 0 < L)
    (hp : UpperStable p ∨ p = 0) (hs : GroupedSlices p)
    (hd : (groupedDiagonal p).totalDegree ≤ d+1)
    (hcap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z z)
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    ((d:ℝ)/(d+1))^d * L * (∏ i, x i) ≤ groupedEval (groupedStep p) x x := by
  rw [GroupedSlices] at hs
  obtain ⟨A,B,he,ha,hb,hc,_,_⟩ := hs.1 x x hx hx
  let P := A + Polynomial.X * B
  have heval (u : ℝ) : P.eval u = groupedEval p (Fin.cons u x) (Fin.cons u x) := by
    rw [he]
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
  have hdeg : P.natDegree ≤ d+1 := by
    have heq : P = (MvPolynomial.finSuccEquiv ℝ d (groupedDiagonal p)).map (MvPolynomial.eval x) := by
      apply Polynomial.funext
      intro u
      rw [← MvPolynomial.eval_eq_eval_mv_eval',groupedDiagonal_eval,heval]
    rw [heq]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hd
  have h₀ : P.coeff 0 = A.coeff 0 := by simp [P]
  have h₁ : P.coeff 1 = B.coeff 0 + A.coeff 1 := by simp [P,add_comm]
  rw [groupedStep_eval he,← h₁,mul_assoc]
  refine sharp_ray hdeg (h₀.symm ▸ ha) ((add_nonneg hb hc).trans_eq h₁.symm)
    (mul_pos hL (prod_pos fun i _ => hx i)) ?_ ?_
  · intro u hu
    rw [heval]
    have h := hcap (Fin.cons u x) (by simp [Fin.forall_fin_succ,hu,hx])
    rw [Fin.prod_univ_succ,Fin.cons_zero] at h
    simpa only [Fin.cons_succ,mul_assoc,mul_comm,mul_left_comm] using h
  · intro ha' z hz
    have h := stable_affine_restriction hp he (ha'.trans_eq h₀) z z hz hz
    simpa only [P,map_add,map_mul,Polynomial.aeval_X] using h

/-- The capacity-times-factorial bound, without an assumption that the
capacity is attained or that any intermediate polynomial is nonsingular. -/
theorem coefficient {p : GroupedPolynomial d} {L : ℝ} (hL : 0 < L)
    (hp : UpperStable p ∨ p = 0) (hs : GroupedSlices p)
    (hd : (groupedDiagonal p).totalDegree ≤ d)
    (hcap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z z) :
    determinantFloor d * L ≤ (groupedDiagonal p).coeff (groupedExponent d) := by
  induction d generalizing L with
  | zero =>
    rw [groupedCoefficient_zero]
    simpa [determinantFloor] using hcap 0 (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [← groupedCoefficient_step,floor_succ,mul_assoc]
    have hfac : 0 < ((d:ℝ)/(d+1))^d := by
      by_cases hz : d = 0
      · subst d; simp
      · positivity
    refine ih (mul_pos hfac hL) ?_ ?_ (next_degree p hd) (sharp_step hL hp hs hd hcap)
    · rcases hp with hp|rfl
      · exact hp.groupedStep_or_zero
      · right; simp [groupedStep,groupedHead]
    · rw [GroupedSlices] at hs
      exact hs.2

/-- Gurvits' mixed-discriminant bound in exactly the normalization of
Proposition 2. The capacity lower bound is the isotropic case of the
weighted determinant comparison used in the sharp selection argument. -/
theorem gurvits (d : ℕ) : Gurvits d := by
  intro _ A hA ht hsum
  have hdiag : groupedDiagonal (pairedDet 0 A) = momentPencil A := by
    apply MvPolynomial.funext
    intro z
    rw [groupedDiagonal_eval,pairedDet_eval,momentPencil_eval]
    simp
  have hcap (z : Fin d → ℝ) (hz : ∀ i, 0 < z i) :
      1 * (∏ i, z i) ≤ groupedEval (pairedDet 0 A) z z := by
    rw [← groupedDiagonal_eval,hdiag,momentPencil_eval]
    have h₀ : (1 - ∑ i, A i).PosSemidef := by rw [hsum,sub_self]; exact PosSemidef.zero
    have hm : (d:ℝ)-0 ≤ ∑ i, (A i).trace := by simp [ht]
    simpa using weighted_det_lower_bound hA h₀ (fun i => (ht i).le) hm zero_lt_one hz
  have hd : (groupedDiagonal (pairedDet 0 A)).totalDegree ≤ d := hdiag.symm ▸ pencil_degree A
  have h := coefficient one_pos (pairedDet_stability 0 hA) (pairedDet_groupedSlices 0 hA) hd hcap
  rwa [hdiag,mul_one] at h

end PachSelection.ExactFloor
