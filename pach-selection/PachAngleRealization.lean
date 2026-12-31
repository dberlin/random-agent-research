module

public import PachFacetRegular
public import ApexSectionRegular

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset Real
variable {n : ℕ}
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

/-- In a centered equidistant family the sum of squared distances at any
vertex determines its radius. -/
lemma equal_radii {v : ι → Fin (n+1) → ℝ} (hs : ∑ j, v j = 0) {d : ℝ}
    (he : ∀ i j, i ≠ j → (v i - v j) ⬝ᵥ (v i - v j) = d) (i j : ι) :
    v i ⬝ᵥ v i = v j ⬝ᵥ v j := by
  have h (k : ι) : ((n:ℝ)+1)*d = ((n:ℝ)+2) * (v k ⬝ᵥ v k) + ∑ l, v l ⬝ᵥ v l := by
    have hpoint (l : ι) : (d - if l = k then d else 0) =
        v k ⬝ᵥ v k + v l ⬝ᵥ v l - 2 * (v k ⬝ᵥ v l) := by
      by_cases hl : l = k
      · subst l; simp; ring
      have h₁ := he k l (Ne.symm hl)
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (v l) (v k)] at h₁
      rw [ite_eq_right hl]
      linarith only [h₁]
    have h₁ := sum_congr (rfl : (univ : Finset ι) = univ) (fun l _ => hpoint l)
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, Nat.cast_add, Nat.cast_ofNat,
      ← mul_sum, ← dotProduct_sum, hs, dotProduct_zero] at h₁
    linarith only [h₁]
  apply mul_left_cancel₀ (show (n:ℝ)+2 ≠ 0 by positivity)
  linarith only [h i, h j]

theorem realize_centered {v : ι → Fin (n+1) → ℝ} (hs : ∑ j, v j = 0) {d : ℝ} (hd : 0 < d)
    (he : ∀ i j, i ≠ j → (v i - v j) ⬝ᵥ (v i - v j) = d) :
    ∃ T : FacetSimplex n, T.v = v ∧ T.Regular := by
  let r := v 0 ⬝ᵥ v 0
  have hr (i : ι) : v i ⬝ᵥ v i = r := equal_radii hs he i 0
  have h₁ (i j : ι) (hij : i ≠ j) : v i ⬝ᵥ v j = r - d/2 := by
    have h := he i j hij
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (v j) (v i), hr, hr] at h
    linarith only [h]
  have hp : 0 < r := by
    obtain ⟨j,hj⟩ := exists_ne (0 : ι)
    have hn : v 0 ≠ 0 := by
      intro hv
      have h := h₁ 0 j hj.symm
      unfold r at h
      rw [hv, zero_dotProduct, zero_dotProduct] at h
      linarith
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  let a := (√r)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨v, fun i => (-a) • v i, fun _ => -a * (r-d/2), ?_, ?_, ?_⟩, rfl, d, hd, he⟩
  · intro i
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hr, ← mul_assoc, ← sq, neg_sq]
    unfold a
    rw [inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · intro i j hij
    rw [smul_dotProduct, smul_eq_mul, h₁ i j hij]
  · intro i
    rw [smul_dotProduct, smul_eq_mul, hr]
    exact mul_lt_mul_of_neg_left (sub_lt_self _ (by positivity)) (neg_lt_zero.mpr ha)

/-- Reuse the existing full regular pyramid section, choosing unit dilation.
Its Euclidean vertices yield a regular labelled simplex in every dimension. -/
theorem regular_exists (n : ℕ) : ∃ T : FacetSimplex n, T.Regular := by
  let x := (ApexSection.reference (n+1) 0 0).face 1
  obtain ⟨hs, d, hd, he⟩ := ApexSection.regular (n+1) 0 0 (show (0:ℝ) < 1 by norm_num)
  let v : Fin (n+2) → Fin (n+1) → ℝ := fun i => (x i).ofLp
  have hsum : ∑ i, v i = 0 := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toLinearEquiv
    change ∑ i, L (x i) = 0
    rw [← map_sum, show (∑ i, x i) = 0 from hs, map_zero]
  have hedge (i j : Fin (n+2)) (hij : i ≠ j) : (v i - v j) ⬝ᵥ (v i - v j) = d := by
    have h : dist (x i) (x j) ^ 2 = d := he i j hij
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq] at h
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at h
    simpa only [v, dotProduct, Pi.sub_apply, sq] using h
  obtain ⟨T,_,hreg⟩ := realize_centered hsum hd hedge
  exact ⟨T,hreg⟩

end PachSelection.FacetSimplex
