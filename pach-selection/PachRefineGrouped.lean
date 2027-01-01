module

public import PachDeterminant
public import PachRefineData

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real
variable {d : ℕ}

lemma step {p : GroupedPolynomial (d+1)} {q : Vec (d+1)} {L : ℝ}
    (hs : GroupedSlices p) (hq : ∀ i, 0 < q i) (hi : q 0 ≤ 1)
    (cap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z (fun i => q i*z i))
    (x : Vec d) (hx : ∀ i, 0 < x i) :
    exp (-q 0) * L * (∏ i, x i) ≤ groupedEval (groupedStep p) x (fun i => q i.succ*x i) := by
  rw [GroupedSlices] at hs
  obtain ⟨A,B,eq,ha,hb,hc,factor,ratio⟩ := hs.1 x _ hx (fun i => mul_pos (hq i.succ) (hx i))
  rw [groupedStep_eval eq,exp_neg,mul_assoc,inv_mul_le_iff₀ (exp_pos _),mul_comm (exp (q 0))]
  refine grouped_polynomial_elimination ha hb hc (hq 0) hi ?_ factor ratio
  intro u hu
  have h := cap (Fin.cons u x) (by simp [Fin.forall_fin_succ,hu,hx])
  have split : (fun i => q i * (Fin.cons u x : Vec (d+1)) i) =
      Fin.cons (u*q 0) (fun i => q i.succ*x i) := by
    funext i
    cases i using Fin.cases <;> simp [mul_comm]
  rw [split,eq,Fin.prod_univ_succ,Fin.cons_zero] at h
  simpa only [Fin.cons_succ,mul_assoc,mul_comm,mul_left_comm] using h

theorem grouped {p : GroupedPolynomial d} {q : Vec d} {L : ℝ}
    (hs : GroupedSlices p) (hq : ∀ i, 0 < q i) (hi : ∀ i, q i ≤ 1)
    (cap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z (fun i => q i*z i)) :
    exp (-(∑ i, q i)) * L ≤ (groupedDiagonal p).coeff (groupedExponent d) := by
  induction d generalizing L with
  | zero =>
    rw [groupedCoefficient_zero]
    have h := cap 0 (fun i => Fin.elim0 i)
    rw [show (fun i => q i * (0 : Vec 0) i) = 0 from Subsingleton.elim _ _] at h
    simpa using h
  | succ d ih =>
    have next := step hs hq (hi 0) cap
    rw [GroupedSlices] at hs
    rw [← groupedCoefficient_step,Fin.sum_univ_succ,add_comm,neg_add,exp_add,mul_assoc]
    exact ih (q := fun i => q i.succ) hs.2 (fun i => hq i.succ) (fun i => hi i.succ) next

theorem pencil (v : Fin d → Vec d) {G : Fin d → Mat d} {q : Vec d} {L : ℝ}
    (psd : ∀ i, (G i).PosSemidef) (hq : ∀ i, 0 < q i) (hi : ∀ i, q i ≤ 1)
    (cap : ∀ z : Vec d, (∀ i, 0 < z i) → L * (∏ i, z i) ≤
      (∑ i, z i • (vecMulVec (v i) (v i) + q i • G i)).det) :
    exp (-(∑ i, q i))*L ≤ mixed (fun i => vecMulVec (v i) (v i) + G i) := by
  have eq : groupedDiagonal (pairedDet v G) = momentPencil (fun i => vecMulVec (v i) (v i) + G i) := by
    apply MvPolynomial.funext
    intro z
    rw [groupedDiagonal_eval,pairedDet_eval,momentPencil_eval]
    simp only [smul_add]
  rw [mixed,← eq]
  refine grouped (pairedDet_groupedSlices v psd) hq hi ?_
  intro z hz
  rw [pairedDet_eval]
  simpa only [smul_add,mul_smul,mul_comm (q _) (z _)] using cap z hz

end PachSelection.Refine
