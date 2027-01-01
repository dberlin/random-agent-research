module

public import PachRefineMomentClip
public import PachRadii

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real Metric WithLp
open scoped Pointwise InnerProductSpace
variable {d : ℕ}

def ridge (H : Mat d) (δ : ℝ) := (d:ℝ) • H + δ^2 • (1:Mat d)

lemma ridge_pos {H : Mat d} (psd : H.PosSemidef) {δ : ℝ} (dp : 0 < δ) : (ridge H δ).PosDef := by
  rw [ridge,add_comm]
  exact (PosDef.one.smul (sq_pos_of_pos dp)).add_posSemidef (psd.smul (Nat.cast_nonneg _))

lemma ridge_inv {H : Mat d} (psd : H.PosSemidef) {δ : ℝ} (dp : 0 < δ) (hd : 0 < d) :
    (ridge H δ)⁻¹ = (d:ℝ)⁻¹ • (H + (δ^2/d) • 1)⁻¹ := by
  have base : (H + (δ^2/d) • (1:Mat d)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul (by positivity)).add_posSemidef psd
  have eq : ridge H δ = (d:ℝ) • (H + (δ^2/d) • (1:Mat d)) := by
    rw [ridge,smul_add,smul_smul,mul_div_cancel₀ _ (by positivity)]
  apply Matrix.inv_eq_right_inv
  rw [eq,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr base.det_pos.ne'),
    smul_inv_smul₀ (by positivity : (d:ℝ) ≠ 0)]

lemma inverse_ball {C : Mat d} (pos : C.PosDef) {δ : ℝ} (dp : 0 < δ)
    (lo : (C - δ^2 • 1).PosSemidef) {z : Space d} (hz : ‖z‖ ≤ δ) : quad C⁻¹ z ≤ 1 := by
  let u := toLp 2 (C⁻¹ *ᵥ z.ofLp)
  have price := quad_le lo u
  rw [quad_smul,quad_one] at price
  have cu : C *ᵥ u.ofLp = z.ofLp := by
    change C *ᵥ (C⁻¹ *ᵥ z.ofLp) = z.ofLp
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr pos.det_pos.ne'),one_mulVec]
  have eq : quad C u = ⟪u,z⟫_ℝ := by
    rw [quad,cu]
    change u.ofLp ⬝ᵥ z.ofLp = ⟪toLp 2 u.ofLp,toLp 2 z.ofLp⟫_ℝ
    rw [EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]
  have h := (real_inner_le_norm u z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have rest : ‖u‖*δ ≤ 1 := by
    by_contra! excess
    have un : 0 < ‖u‖ := pos_of_mul_pos_left (zero_lt_one.trans excess) dp.le
    have p := mul_lt_mul_of_pos_left excess (mul_pos un dp)
    rw [eq] at price
    linarith only [h,p,price]
  have same : quad C⁻¹ z = quad C u := by
    rw [quad,quad,cu]
    exact dotProduct_comm _ _
  rw [same,eq]
  exact h.trans rest

lemma ridge_image {H : Mat d} {K : Set (Space d)} {δ : ℝ} (psd : H.PosSemidef)
    (hd : 0 < d) (dp : 0 < δ)
    (opt : ∀ y ∈ K, quad (H + (δ^2/d) • 1)⁻¹ y ≤ (H * (H + (δ^2/d) • 1)⁻¹).trace)
    (z : Space d) (hz : z ∈ K + closedBall 0 δ) : quad (ridge H δ)⁻¹ z ≤ 4 := by
  obtain ⟨v,hv,w,hw,rfl⟩ := hz
  rw [mem_closedBall,dist_zero_right] at hw
  have pos := ridge_pos psd dp
  have lo : (ridge H δ-δ^2 • 1).PosSemidef := by
    rw [ridge,add_sub_cancel_right]; exact psd.smul (Nat.cast_nonneg _)
  have aux := inverse_ball pos dp lo hw
  have main : quad (ridge H δ)⁻¹ v ≤ 1 := by
    rw [ridge_inv psd dp hd,quad_smul,inv_mul_le_iff₀ (by positivity : 0 < (d:ℝ)),mul_one]
    exact (opt v hv).trans (regularized_moment_trace_le psd (by positivity))
  obtain ⟨P,p⟩ := root_map pos.posSemidef.inv
  rw [← p] at aux main ⊢
  rw [map_add]
  have a : ‖P v‖ ≤ 1 := le_of_sq_le_sq (by simpa using main) zero_le_one
  have b : ‖P w‖ ≤ 1 := le_of_sq_le_sq (by simpa using aux) zero_le_one
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add a b)) 2).trans_eq (by norm_num)

end PachSelection.Refine
