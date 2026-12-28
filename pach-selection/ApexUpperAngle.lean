module

public import ApexUpper
import all PachUpperSimplex

@[expose] public section
namespace PachSelection
open MeasureTheory Finset Real ApexGap ApexSection ApexSlope.Bary

/-- The constant used in the selection bound, in the probability-simplex
coordinates of Theorem 7. The law is ordinary uniform probability on the
`m`-dimensional chart and `coeff u` has `m+1` barycentric coordinates. -/
theorem regularSolidAngle_expectation (m : ℕ) :
    regularSolidAngle (m+1) = √((m:ℝ)+2) / (((m+1).factorial:ℝ) * ballKappa (m+1)) *
      ∫ u, (1 + ∑ j, (coeff u j)^2) ^ (-((m:ℝ)+1)/2) ∂uniform m := by
  let A := regularAngleBody (m+1)
  have sub : A ⊆ body (m+1) 1 := by
    rintro u ⟨hn,h⟩
    exact ⟨hn,by nlinarith [sum_nonneg (s := univ) fun i => fun _ => sq_nonneg (u i)]⟩
  have hc : IsCompact A := by
    have c : Continuous (fun u : Chart (m+1) => (∑ j, u j)^2 + ∑ j, (u j)^2) := by fun_prop
    apply (show IsCompact (body (m+1) 1) from coeffBody_compact _ _).of_isClosed_subset _ sub
    have h : IsClosed {u : Chart (m+1) | ∀ i, 0 ≤ u i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    exact h.inter (isClosed_le c (continuous_const (y := (1:ℝ))))
  let B := fun u : Chart m => 1 + ∑ j, (coeff u j)^2
  let L := fun u => (√(B u))⁻¹
  have hB (u) : 1 ≤ B u := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have pos (u) : 0 < B u := zero_lt_one.trans_le (hB u)
  have hL (u) : L u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr (sqrt_pos_of_pos (pos _))).le,inv_le_one_of_one_le₀ (one_le_sqrt.mpr (hB u))⟩
  have ray (u : Chart m) (hu : u ∈ body m 1) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
      t • coeff u ∈ A ↔ t ≤ L u := by
    have ne := sqrt_pos_of_pos (pos u)
    have hn (j) : 0 ≤ (t • coeff u) j := mul_nonneg ht.1.le (coeff_nonneg hu j)
    unfold A L
    rw [regularAngleBody,Set.mem_ofPred_eq,and_iff_right hn,← one_div,le_div_iff₀ ne,
      ← sq_le_sq₀ (mul_nonneg ht.1.le ne.le) zero_le_one,mul_pow,sq_sqrt (pos u).le,one_pow]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,coeff_sum,mul_one,B,mul_add]
  have r := ApexProfile.radial_volume hc sub L (fun u _ => hL u) ray
  have e (u) : L u ^ (m+1) = (1 + ∑ j, (coeff u j)^2) ^ (-((m:ℝ)+1)/2) := by
    change ((√(B u))⁻¹)^(m+1) = (B u)^(-((m:ℝ)+1)/2)
    rw [inv_pow,sqrt_eq_rpow,← rpow_mul_natCast (pos u).le,← rpow_neg (pos u).le,Nat.cast_succ]
    congr 1
    ring
  simp_rw [e] at r
  unfold A at r
  rw [regularSolidAngle,r,Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring]
  ring

theorem selectionConstant_le_regular_expectation (m : ℕ)
    (pl : 2 ≤ m+1 → PrekopaLeindler (m+1)) (ft : 3 ≤ m+1 → FejesToth m) :
    selectionConstant (m+1) ≤ √((m:ℝ)+2) / (((m+1).factorial:ℝ) * ballKappa (m+1)) *
      ∫ u, (1 + ∑ j, (coeff u j)^2) ^ (-((m:ℝ)+1)/2) ∂uniform m :=
  (selectionConstant_le_regularSolidAngle (Nat.succ_pos m) pl ft).trans_eq
    (regularSolidAngle_expectation m)

/-- No external result is needed for the one-dimensional endpoint. -/
theorem selectionConstant_one_upper : selectionConstant 1 ≤ 1/2 := by
  have e := selectionConstant_le_regular_expectation 0 (by omega) (by omega)
  have hb : ballKappa 1 = 2 := by
    rw [ballKappa_eq (by decide : 0 < 1),pow_one,Nat.cast_one,
      Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
    field_simp
  have f (u : Chart 0) : (1 + ∑ j, (coeff u j)^2) ^ (-((0:ℝ)+1)/2) = (√2)⁻¹ := by
    rw [Fin.sum_univ_succ]
    simp only [coeff,Fin.cons_zero,Finset.univ_eq_empty,Finset.sum_empty,
      sub_zero,one_pow,zero_add,add_zero]
    rw [sqrt_eq_rpow,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp_rw [Nat.cast_zero,f] at e
  rw [integral_const,probReal_univ,one_smul] at e
  norm_num [hb] at e
  refine e.trans_eq ?_
  field_simp

#check selectionConstant_one_upper
#print axioms selectionConstant_one_upper
#check selectionConstant_le_regular_expectation
#print axioms selectionConstant_le_regular_expectation
#check regularSolidAngle_expectation
#print axioms regularSolidAngle_expectation

end PachSelection
