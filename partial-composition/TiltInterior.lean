module

public import TiltUnit

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt.Homogeneous
open Filter Real Topology
variable {r s ρ a : ℝ}

lemma interior (hρ : 0 < ρ) (hrs : ρ < s) (hs : s < 1) (ha : a < level s ρ + ρ*time s ρ) :
    ∃ r, 0 < r ∧ r < ρ ∧ a < level s r + (2*r-ρ)*time s r := by
  have h₁ : ContinuousAt (fun r : ℝ => log ((1+s)/(1+r))) ρ :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith : 1+ρ ≠ 0)).log
      (div_ne_zero (by linarith : 1+s ≠ 0) (by linarith : 1+ρ ≠ 0))
  have h₂ : ContinuousAt (fun r : ℝ => log ((1-s)/(1-r))) ρ :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith : 1-ρ ≠ 0)).log
      (div_ne_zero (by linarith : 1-s ≠ 0) (by linarith : 1-ρ ≠ 0))
  have h : ContinuousAt (fun r => level s r + (2*r-ρ)*time s r) ρ :=
    ((h₁.add h₂).div_const _).add
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul ((h₁.sub h₂).div_const _))
  have big : a < level s ρ + (2*ρ-ρ)*time s ρ := by rwa [show 2*ρ-ρ = ρ by ring]
  have ev : ∀ᶠ r in 𝓝[<] ρ, 0 < r ∧ r < ρ ∧ a < level s r + (2*r-ρ)*time s r := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hρ).filter_mono nhdsWithin_le_nhds,
      (h.eventually (lt_mem_nhds big)).filter_mono nhdsWithin_le_nhds] with r hi lo large
    exact ⟨lo,hi,large⟩
  exact ev.exists

lemma half (v : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1-π^2*(v*n)/(2*(c*n)^2) ≥ 1/2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (π^2*v/c^2)),
    eventually_gt_atTop 0] with n h hn
  have big := (div_le_iff₀ (sq_pos_of_pos hc)).mp h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  suffices π^2*(v*n)/(2*(c*n)^2) ≤ 1/2 by linarith
  apply (div_le_iff₀ (by positivity : 0 < 2*(c*n)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_right big hn'.le]

lemma dominate (ha : a < r) :
    ∀ᶠ n : ℕ in atTop, exp (a*n) < exp (r*n) * (1/2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/(r-a)))] with n h
  have big : 2 < exp ((r-a)*n) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr ha)).mp h,add_one_le_exp ((r-a)*n)]
  rw [show r*n = a*n+(r-a)*n by ring,exp_add,mul_assoc]
  exact lt_mul_of_one_lt_right (exp_pos _) (by linarith only [big])

end PartialComposition.ProductLaw.Tilt.Homogeneous
