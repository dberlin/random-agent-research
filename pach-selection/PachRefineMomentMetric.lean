module

public import PachRefineMomentRidge

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric
open scoped Pointwise InnerProductSpace
variable {d : ℕ}

structure BodyMetric (K : Set (Space d)) (δ τ : ℝ) (H T M : Mat d) (P : Map d) : Prop where
  moment : H ∈ convexHull ℝ ((fun y : Space d => vecMulVec y.ofLp y.ofLp) '' K)
  psd : H.PosSemidef
  optimal : ∀ y ∈ K, quad (H + (δ^2/d) • 1)⁻¹ y ≤ (H * (H + (δ^2/d) • 1)⁻¹).trace
  clip : Clip (ridge H δ) T M τ
  dual : Dual T P
  energy : ∀ v, ‖P v‖^2 = quad M v
  image : ∀ z ∈ K + closedBall 0 δ, ‖P z‖ ≤ 3

lemma body_metric {K : Set (Space d)} (hc : IsCompact K) (hn : K.Nonempty)
    (unit : ∀ v ∈ K, ‖v‖ ≤ 1) (hd : 0 < d) {δ τ : ℝ} (dp : 0 < δ) (du : δ ≤ 1)
    (tp : 0 < τ) (tu : τ ≤ 1) :
    ∃ H T M : Mat d, ∃ P : Map d, BodyMetric K δ τ H T M P := by
  obtain ⟨H,hH,psd,_,opt⟩ := exists_regularized_moment
    (show 0 < δ^2/(d:ℝ) by positivity) K hc hn
  obtain ⟨T,M,clip⟩ := exists_clip (ridge_pos psd dp) tp tu
  obtain ⟨P,dual,energy⟩ := dual_of_inverse clip.pt clip.pm clip.inv clip.lower
  refine ⟨H,T,M,P,hH,psd,opt,clip,dual,energy,?_⟩
  intro z hz
  have ell := ridge_image psd hd dp opt z hz
  have ball : ‖z‖ ≤ 2 := by
    obtain ⟨v,hv,w,hw,rfl⟩ := hz
    rw [mem_closedBall,dist_zero_right] at hw
    exact (norm_add_le _ _).trans ((add_le_add (unit v hv) (hw.trans du)).trans_eq (by norm_num))
  have h := quad_le clip.ellipsoid z
  rw [quad_add,quad_one,← energy] at h
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 3)
  linarith only [h,ell,pow_le_pow_left₀ (norm_nonneg _) ball 2]

lemma BodyMetric.cap {K : Set (Space d)} {δ τ : ℝ} {H T M : Mat d} {P : Map d}
    (m : BodyMetric K δ τ H T M P) (v : Space d) : ‖P v‖^2 ≤ τ⁻¹ * ‖v‖^2 := by
  rw [m.energy,← quad_one,← quad_smul]
  exact quad_le m.clip.cap v

end PachSelection.Refine
