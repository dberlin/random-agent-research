module

public import ApexProductPower

/-! Passing from the exact product estimate to a single translated cone. -/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Real
open scoped RealInnerProductSpace

variable {k : ℕ}

private theorem prod_power {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) (r : ℝ) : (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, mul_rpow (hf i).le (prod_nonneg fun j _ => (hf j).le)]

/-- Any violation of the claimed bound, or attainment away from a centered
regular simplex, produces a single contact row violating the supporting power
at **every** allowed pair of exponents. Here `C` can be any positive target
volume, in particular `κₖ ρₖ`. No regular-angle or envelope estimate is assumed. -/
theorem apexProduct_obstruction (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0)
    {C : ℝ} (hC : 0 < C)
    (hex : C ^ (k+1) < ∏ i, ballConeVolume x i p ∨
      (C ^ (k+1) = ∏ i, ballConeVolume x i p ∧ ¬ (p = 0 ∧ ApexRegular x))) :
    ‖p‖ < 1 ∧ ∃ (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
        (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)),
      (∀ i j, i ≠ j → 0 < t i j) ∧ (∀ i, z i = p + ∑ j, t i j • (x j - x i)) ∧
      (∀ i, ‖z i‖ = 1) ∧
      (∀ i j, i ≠ j → (k : ℝ) * t i j * ⟪z i, x j - x i⟫ = 1 - ⟪p,z i⟫) ∧
      ∀ α r : ℝ, 0 < α → 0 < r → r ≤ 1/2 → ∃ i,
        C * (apexPyramidRatio x t i * (1 - ⟪p,z i⟫) ^ r) ^ α < ballConeVolume x i p := by
  have hc : C ^ (k+1) ≤ ∏ i, ballConeVolume x i p := hex.elim le_of_lt (fun h => h.1.le)
  have hv (i) : 0 < ballConeVolume x i p := by
    refine lt_of_le_of_ne measureReal_nonneg fun he => ?_
    exact (lt_of_lt_of_le (pow_pos hC _) hc).ne' (prod_eq_zero (mem_univ i) he.symm)
  obtain ⟨t,z,ht,hz,hu,hp,hplane⟩ := exists_apex_contacts hk x p hx hv
  refine ⟨hp,t,z,ht,hz,hu,hplane,fun α r hα hr hr' => ?_⟩
  by_contra! h
  let F (i) := apexPyramidRatio x t i
  let H (i) := 1 - ⟪p,z i⟫
  have hF (i) : 0 < F i := by
    have hd := abs_pos.mpr hx
    have ht' : 0 < ∏ j ∈ univ.erase i, t i j := prod_pos fun j hj => ht i j (mem_erase.mp hj).1.symm
    unfold F apexPyramidRatio
    positivity
  have hH (i) : 0 < H i := apexHeight_pos hp (hu i)
  have hm := prod_le_prod₀ (s := univ) (fun i _ => (hv i).le) (fun i _ => h i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_power univ (fun i => F i * H i ^ r) (fun i => mul_pos (hF i) (rpow_pos_of_pos (hH i) r)),
    prod_mul_distrib, prod_power univ H hH] at hm
  let Q := (∏ i, F i) * (∏ i, H i) ^ r
  have hQ : 0 < Q := mul_pos (prod_pos fun i _ => hF i)
    (rpow_pos_of_pos (prod_pos fun i _ => hH i) _)
  have hbound := apexProduct_bound hk x p hx hp t z ht hz hu hr hr'
  have h1 : Q = 1 := by
    refine le_antisymm hbound.1 (le_of_not_gt fun hlt => ?_)
    have hlt' : Q ^ α < 1 := by simpa using rpow_lt_rpow hQ.le hlt hα
    exact (hc.trans hm).not_gt (mul_lt_of_lt_one_right (pow_pos hC _) hlt')
  change _ ≤ C ^ (k+1) * Q ^ α at hm
  rw [h1, one_rpow, mul_one] at hm
  exact hex.elim hm.not_gt fun h => h.2 (hbound.2 h1)

end PachSelection
