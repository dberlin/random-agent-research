module

public import PachRefineMomentOutside

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset WithLp
variable {d : ℕ} {H B : Fin d → Mat d} {v : Fin d → Vec d} {w q z : Vec d}

def capital (H B : Fin d → Mat d) (v : Fin d → Vec d) (q z : Vec d) :=
  ∑ i, z i • (vecMulVec (v i) (v i) + q i^2 • (H i+B i))

def kept (v : Fin d → Vec d) (w : Vec d) := ∑ i, w i • vecMulVec (v i) (v i)

lemma kept_psd (v : Fin d → Vec d) (wp : ∀ i, 0 < w i) : (kept v w).PosSemidef :=
  posSemidef_sum _ fun i _ => (outer_psd _).smul (wp i).le

lemma kept_sub (v : Fin d → Vec d) (wp : ∀ i, 0 < w i) (K : Finset (Fin d)) :
    (kept v w-∑ i ∈ K, w i • vecMulVec (v i) (v i)).PosSemidef := by
  rw [kept,← sum_sdiff (subset_univ K),add_sub_cancel_right]
  exact posSemidef_sum _ fun i _ => (outer_psd _).smul (wp i).le

lemma kept_trace (norm : ∀ i, ‖toLp 2 (v i)‖ ≤ 1) (wp : ∀ i, 0 < w i) :
    (kept v w).trace ≤ ∑ i, w i := by
  rw [kept,trace_sum]
  refine sum_le_sum fun i _ => ?_
  rw [trace_smul,smul_eq_mul,trace_vecMulVec]
  have he := real_inner_self_eq_norm_sq (toLp 2 (v i))
  rw [EuclideanSpace.inner_toLp_toLp,star_trivial] at he
  exact mul_le_of_le_one_right (wp i).le (he.le.trans (pow_le_one₀ (norm_nonneg _) (norm i)))

lemma capital_parts (H B : Fin d → Mat d) (v : Fin d → Vec d) (q z : Vec d) :
    capital H B v q z = kept v z+(∑ i, (q i^2*z i) • H i)+(∑ i, (q i^2*z i) • B i) := by
  have eq (i) : z i*q i^2 = q i^2*z i := mul_comm _ _
  simp only [capital,kept,smul_add,smul_smul,sum_add_distrib,add_assoc,eq]

structure Assets (H B : Fin d → Mat d) (v : Fin d → Vec d) (E I : Finset (Fin d))
    (lam beta c G : ℝ) (z w : Vec d) : Prop where
  hp : ∀ i, (H i).PosSemidef
  bp : ∀ i, (B i).PosSemidef
  iso : (1-∑ i, B i).PosSemidef
  tr : ∀ i, (B i).trace ≤ 1
  deficit : (d:ℝ) - ∑ i, (B i).trace ≤ 1-c
  cp : 0 < c
  cu : c ≤ 1
  lp : 0 < lam
  lu : lam ≤ 1
  sp : 0 < beta
  su : beta ≤ 1
  norm : ∀ i, ‖toLp 2 (v i)‖ ≤ 1
  pos : exp G ≤ (rowGram v I).det
  clip : Clipping E lam beta z w

namespace Assets
variable {E J I : Finset (Fin d)} {lam beta c G : ℝ}
  (a : Assets H B v E I lam beta c G z w)
include a

lemma side (eq : q = rate lam E J I) :
    (capital H B v q z - ∑ i, (q i^2*z i) • B i).PosSemidef ∧
    (capital H B v q z - lam^2 • ∑ i, z i • H i).PosSemidef ∧
    (capital H B v q z - kept v w).PosSemidef := by
  have price i := mul_nonneg (sq_nonneg (q i)) (a.clip.zp i).le
  have hs : (∑ i, (q i^2*z i) • H i).PosSemidef := posSemidef_sum _ fun i _ => (a.hp i).smul (price _)
  have bs : (∑ i, (q i^2*z i) • B i).PosSemidef := posSemidef_sum _ fun i _ => (a.bp i).smul (price _)
  have ps := kept_psd v a.clip.zp
  rw [capital_parts,add_sub_cancel_right]
  refine ⟨ps.add hs,?_,?_⟩
  · have lift : ((∑ i, (q i^2*z i) • H i) - lam^2 • ∑ i, z i • H i).PosSemidef := by
      rw [Finset.smul_sum,← sum_sub_distrib]
      refine posSemidef_sum _ fun i _ => ?_
      rw [smul_smul,← sub_smul]
      exact (a.hp i).smul (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ a.lp.le (by rw [eq]; exact (rate_bounds a.lp a.lu E J I i).2.1) 2) (a.clip.zp i).le))
    rw [add_sub_right_comm,add_sub_assoc]
    exact (ps.add lift).add bs
  have rows : (kept v z-kept v w).PosSemidef := by
    rw [kept,kept,← sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [← sub_smul]
    exact (outer_psd _).smul (sub_nonneg.mpr (a.clip.le i))
  rw [add_sub_right_comm,add_sub_right_comm]
  exact (rows.add hs).add bs

lemma positive (eq : q = rate lam E J I) : (capital H B v q z).PosSemidef := by
  simpa only [sub_add_cancel] using (a.side eq).2.2.add (kept_psd v a.clip.wp)

end Assets
end PachSelection.Refine
