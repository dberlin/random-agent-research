module

public import PachConeAngle
public import PachConeProjection
public import PachLargeTriangle

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset Matrix MeasureTheory Orthant
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- A triple of incident halfspaces admits a fourth facet cutting its angle
by the four-dimensional centroid fraction. All candidates share the same
model for the first three normals. The last coordinate of the selected
normal may take either sign without changing its Gram matrix. -/
theorem large_extension (hG : GrunbaumFour) (hn : 3 ≤ n) (I : Finset ι) (hc : I.card = 3) :
    ∃ j ∉ I, T.weights.angle (insert j I) ≤ (1-(4/5)^4) * T.weights.angle I := by
  let U : Matrix (↥I) (Fin (n+1)) ℝ := Matrix.of fun i => T.u i.val
  have hU : U * Uᵀ = block I T.weights.covariance := by
    ext i j
    exact (T.gram i.val j.val).symm
  obtain ⟨B,hb,he⟩ := block_factor (T.gram_positive I (by omega))
  obtain ⟨Q,hQ,hB⟩ := orthogonal_frame hb (he.trans hU.symm)
  let W (i : ι) := if hi : i ∈ I then pad (B ⟨i,hi⟩) 0 else 0
  have hW (i : ι) (hi : i ∈ I) : W i = pad (B ⟨i,hi⟩) 0 := dite_eq_left hi
  have hw (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) : W i ⬝ᵥ W j = T.u i ⬝ᵥ T.u j := by
    rw [hW i hi, hW j hj, pad_dot, zero_mul, zero_add]
    exact congrArg (fun M : Matrix (↥I) (↥I) ℝ => M ⟨i,hi⟩ ⟨j,hj⟩) (he.trans hU.symm)
  have hrow (i : ι) (hi : i ∈ I) (p : ↥I → ℝ) :
      B ⟨i,hi⟩ ⬝ᵥ p = T.u i ⬝ᵥ (Qᵀ *ᵥ p) := by
    change B ⟨i,hi⟩ ⬝ᵥ p = (U *ᵥ (Qᵀ *ᵥ p)) ⟨i,hi⟩
    rw [← hB, mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
    rfl
  have hne : (cut W I).Nonempty := by
    let e : ↥I → ℝ := fun _ => -1
    refine ⟨pad (B⁻¹ *ᵥ e) 0, fun i hi => ?_⟩
    rw [hW i hi, pad_dot, zero_mul, zero_add]
    change (B *ᵥ (B⁻¹ *ᵥ e)) ⟨i,hi⟩ < 0
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), one_mulVec]
    exact neg_one_lt_zero
  have hdim : Fintype.card (Option (↥I)) = 4 := by simp [hc]
  obtain ⟨z,hz,hcut⟩ := cone_depth hG hdim hne (cut_open W I) (cut_convex W I) (cut_radial W I)
  let p := fun i : ↥I => z (some i)
  have hin (i : ι) (hi : i ∈ I) : T.u i ⬝ᵥ (Qᵀ *ᵥ p) < 0 := by
    have h := hz i hi
    rw [hW i hi, pad_dot, zero_mul, zero_add, hrow] at h
    exact h
  obtain ⟨j,hj,hj'⟩ := T.separating_facet I (card_pos.mp (by omega)) _ hin
  obtain ⟨v,hv,hvz,hcross⟩ := oriented_pad hQ (T.u j) (T.unit j) z
  have hv' (i : ι) (hi : i ∈ I) : W i ⬝ᵥ v = T.u i ⬝ᵥ T.u j := by
    rw [hW i hi, hcross]
    change (B *ᵥ (Q *ᵥ T.u j)) ⟨i,hi⟩ = _
    rw [mulVec_mulVec, hB]
    rfl
  let V (i : ι) := if i = j then v else W i
  have hV (i : ι) (hi : i ∈ I) : V i = W i := ite_eq_right (show i ≠ j from fun he => hj (he ▸ hi))
  have hVj : V j = v := ite_eq_left rfl
  have hgram : ∀ i ∈ insert j I, ∀ k ∈ insert j I, V i ⬝ᵥ V k = T.u i ⬝ᵥ T.u k := by
    intro i hi k hk
    rcases mem_insert.mp hi with rfl | hiI <;> rcases mem_insert.mp hk with rfl | hkI
    · rw [hVj,hv,T.unit]
    · rw [hVj,hV _ hkI,dotProduct_comm v,dotProduct_comm (T.u _)]
      exact hv' _ hkI
    · rw [hVj,hV _ hiI,hv' _ hiI]
    · rw [hV _ hiI,hV _ hkI,hw _ hiI _ hkI]
  have hset : cut V (insert j I) = cut W I ∩ {x | v ⬝ᵥ x < 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [← hV i hi]; exact hx i (mem_insert_of_mem hi)
      · rw [← hVj]; exact hx j (mem_insert_self _ _)
    · rintro ⟨hx,hv₀⟩ i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [hVj]; exact hv₀
      · rw [hV _ hi]; exact hx _ hi
  refine ⟨j,hj,?_⟩
  rw [← T.cut_probability I (by omega) W hw,
    ← T.cut_probability (insert j I) (by rw [card_insert_of_notMem hj]; omega) V hgram, hset]
  exact hcut v (hj'.trans_le hvz)

end PachSelection.FacetSimplex
