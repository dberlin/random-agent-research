module

public import FaceRegular26
public import PachTripleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Conditional on the noisy cut bound, the absence of an angle witness
forces both the maximum edge bound and all the *raw* triangle inequalities. -/
theorem triangle_caps_26 (hN : 26 ≤ n+2)
    (hcut : ∀ I : Finset ι, I.card = 3 → ∃ j ∉ I,
      T.weights.angle (insert j I) ≤ 5/9 * T.weights.angle I)
    (hno : ∀ I : Finset ι, I.card = 4 → regularAngle I ≤ T.weights.angle I) :
    T.weights.M ≤ 0.1575+5.4*s n ∧
    ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
      T.weights.x i j + T.weights.x i k + T.weights.x j k ≤ 0.1575+5.4*s n := by
  let F := T.weights
  have hcap (I : Finset ι) (hc : I.card = 3) :
      4*π*(1/8 - F.angle I) ≤ 0.1575 + 5.4*s n := by
    obtain ⟨j,hj,hj'⟩ := hcut I hc
    have hJ : (insert j I).card = 4 := by rw [card_insert_of_notMem hj,hc]
    have h := regular_deficit_26 hN hJ
    unfold deficit at h
    have hcmp : regularAngle (insert j I) ≤ 5/9 * F.angle I := (hno _ hJ).trans hj'
    linarith only [mul_le_mul_of_nonneg_left hcmp pi_pos.le,h,sq_nonneg (s n),Real.pi_lt_d2]
  have hm : F.M < 1 := T.max_lt_one (by omega)
  have hM : F.M ≤ 0.1575+5.4*s n := by
    obtain ⟨I,hI,h⟩ := T.large_triangle (plackett ι) (by omega)
    change F.angle I ≤ 1/8 - arcsin F.M / (4*π) at h
    rw [le_sub_comm,div_le_iff₀ (by positivity)] at h
    linarith only [h,hcap I hI,arcsin_cubic F.M_pos.le hm,pow_nonneg F.M_pos.le 3]
  refine ⟨hM,?_⟩
  intro i j k hij hki hkj
  have hc : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hki.symm,hkj.symm]
  have ht := Orthant.triple_identity (plackett ι) hij hki hkj (T.gram_positive _ (by omega))
    (by simp [covariance]) F.covariance_symm
  have h₁ := hcap {i,j,k} hc
  change π*(8*probability _ F.covariance-1) =
    2*(arcsin (F.covariance i j)+arcsin (F.covariance i k)+arcsin (F.covariance j k)) at ht
  simp only [covariance,ite_eq_right hij,ite_eq_right hki.symm,ite_eq_right hkj.symm,arcsin_neg] at ht
  simp only [angle] at h₁
  have ha : arcsin (F.x i j) + arcsin (F.x i k) + arcsin (F.x j k) ≤ 0.1575+5.4*s n := by
    linarith only [ht,h₁]
  have hx : F.x i j ≤ F.M := edge_le F.x hij
  have hb : F.x i k ≤ F.M := edge_le F.x hki.symm
  have hd : F.x j k ≤ F.M := edge_le F.x hkj.symm
  change F.x i j+F.x i k+F.x j k ≤ _
  by_contra! hgt
  have h := arc_triple_gap (hx.trans_lt hm) (hb.trans_lt hm) (hd.trans_lt hm)
    (y := (F.x i k+F.x j k)/2) (by linarith) (by linarith) (by linarith)
    (le_refl (0:ℝ)) (by linarith [F.M_pos])
  rw [arcsin_zero] at h
  linarith only [ha,h,hgt]

end PachSelection.FacetSimplex
