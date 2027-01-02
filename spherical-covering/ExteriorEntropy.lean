module

public import ExteriorHigh
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Scalar entropy checks used by `left.cpp`. Passing through zero is
handled by reflection in `t = -1`, rather than differentiating `log 0`. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Entropy
open Real Set

variable {n : ℕ} {K h H x : ℝ}

private lemma increase {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt f (g z) z) (hs : ∀ z ∈ Icc a b,0 ≤ g z) : f a ≤ f b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(hd z (interior_subset hz)).deriv];exact hs z (interior_subset hz))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private def ent (x : ℝ) := x^2*log (x^2)-x^2+1

private lemma ent_deriv (hx : 0 < x) : HasDerivAt ent (4*x*log x) x := by
  have hs := (hasDerivAt_id' x).pow 2
  have hl := hs.log (pow_ne_zero _ hx.ne')
  unfold ent
  convert ((hs.mul hl).sub hs).add_const 1 using 1
  simp only [Pi.pow_apply,Real.log_pow]
  push_cast
  field_simp
  ring

private lemma below_one (hx : 0 ≤ x) (hx' : x ≤ 1) : ent x ≤ 2*(x-1)^2 := by
  rcases hx.eq_or_lt with he|he
  · rw [← he];norm_num [ent]
  let f := fun z : ℝ => ent z-2*(z-1)^2
  have hd (z : ℝ) (hz : z ∈ Icc x 1) : HasDerivAt f (4*z*log z-4*(z-1)) z := by
    unfold f
    convert (ent_deriv (he.trans_le hz.1)).sub
      ((((hasDerivAt_id' z).sub_const 1).pow 2).const_mul 2) using 1
    ring
  have hs (z : ℝ) (hz : z ∈ Icc x 1) : 0 ≤ 4*z*log z-4*(z-1) := by
    have hp := he.trans_le hz.1
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at h
    linarith only [h]
  have h := increase hx' hd hs
  rw [← sub_nonpos]
  exact h.trans (by norm_num [f,ent])

private lemma log_bound (hx : 1 ≤ x) : 2*x*log x ≤ x^2-1 := by
  let f := fun z : ℝ => z^2-1-2*z*log z
  have hd (z : ℝ) (hz : z ∈ Icc 1 x) : HasDerivAt f (2*(z-1-log z)) z := by
    have hp := zero_lt_one.trans_le hz.1
    unfold f
    convert (((hasDerivAt_id' z).pow 2).sub_const 1).sub
      (((hasDerivAt_id' z).const_mul 2).mul (Real.hasDerivAt_log hp.ne')) using 1
    field_simp;ring
  have h := increase hx hd (fun z hz => mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz.1))))
  exact sub_nonneg.mp ((by norm_num [f] : 0 ≤ f 1).trans h)

private lemma above_one (hx : 1 ≤ x) : ent x ≤ (2+2*(x-1)/3)*(x-1)^2 := by
  let f := fun z : ℝ => 2*(z-1)^2+2*(z-1)^3/3-ent z
  have hd (z : ℝ) (hz : z ∈ Icc 1 x) : HasDerivAt f (2*(z^2-1-2*z*log z)) z := by
    have hv := (hasDerivAt_id' z).sub_const 1
    unfold f
    convert ((((hv.pow 2).const_mul 2).add (((hv.pow 3).const_mul 2).div_const 3))).sub
      (ent_deriv (zero_lt_one.trans_le hz.1)) using 1
    ring
  have h := increase hx hd (fun _ hz => mul_nonneg (by norm_num) (sub_nonneg.mpr (log_bound hz.1)))
  have he := (by norm_num [f,ent] : 0 ≤ f 1).trans h
  unfold f at he
  linarith only [he]

private lemma log_case (hx : 1 ≤ x) {j : ℝ} (hj : log x ≤ j) : ent x ≤ (2+2*j)*(x-1)^2 := by
  let f := fun z : ℝ => (2+2*j)*(z-1)^2-ent z
  have hd (z : ℝ) (hz : z ∈ Icc 1 x) : HasDerivAt f (4*(1+j)*(z-1)-4*z*log z) z := by
    unfold f
    convert ((((hasDerivAt_id' z).sub_const 1).pow 2).const_mul (2+2*j)).sub
      (ent_deriv (zero_lt_one.trans_le hz.1)) using 1
    ring
  have hs (z : ℝ) (hz : z ∈ Icc 1 x) : 0 ≤ 4*(1+j)*(z-1)-4*z*log z := by
    have hp := zero_lt_one.trans_le hz.1
    have hl := (Real.log_le_log hp hz.2).trans hj
    linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz.1),log_le_sub_one_of_pos hp]
  exact sub_nonneg.mp ((by norm_num [f,ent] : 0 ≤ f 1).trans (increase hx hd hs))

/-- The two choices for the entropy charge in (L4). -/
structure Test (n : ℕ) (K h H : ℝ) : Prop where
  nonneg : 0 ≤ h
  right : 0 ≤ 1-a n K
  width : 1-a n K ≤ 2*s n K
  charge : h*(2*s n K-(1-a n K)) ≤ 2 ∧ 2+2*h*(1-a n K)/3 ≤ H ∨
    ∃ j : ℕ, 1+2*h*s n K ≤ (27/10:ℝ)^j ∧ 2+2*(j:ℝ) ≤ H

theorem Test.valid (p : Test n K h H) (r : ℝ) : (Trial.entropy h H r).Valid n K := by
  intro v hv
  let t := h*v
  let x := |1+t|
  have h₁ : -2*h*s n K ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hv.1 p.nonneg]
  have h₂ : t ≤ h*(1-a n K) := mul_le_mul_of_nonneg_left hv.2 p.nonneg
  have h₃ : 2 ≤ H := by
    rcases p.charge with ⟨_,hc⟩|⟨j,_,hc⟩
    · linarith only [hc,mul_nonneg p.nonneg p.right]
    · linarith only [hc,Nat.cast_nonneg (α := ℝ) j]
  have hx : (x-1)^2 ≤ t^2 := by
    unfold x
    rcases le_total 0 (1+t) with ht|ht
    · rw [abs_of_nonneg ht];simp
    rw [abs_of_nonpos ht];linarith only [ht]
  change ent (1+t) ≤ H*t^2
  rw [show ent (1+t) = ent x by simp [ent,x]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by linarith only [h₃] : 0 ≤ H))
  rcases le_total x 1 with hx'|hx'
  · exact (below_one (abs_nonneg _) hx').trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
  rcases p.charge with ⟨ha,hb⟩|⟨j,ha,hb⟩
  · have he : x ≤ 1+h*(1-a n K) := abs_le.mpr ⟨by linarith only [ha,h₁],by linarith only [h₂]⟩
    exact (above_one hx').trans (mul_le_mul_of_nonneg_right (by linarith only [he,hb]) (sq_nonneg _))
  have he : x ≤ 1+2*h*s n K := abs_le.mpr ⟨by linarith only [h₁],by
    linarith only [h₂,mul_le_mul_of_nonneg_left p.width p.nonneg]⟩
  have hu : (27/10:ℝ)^j ≤ exp j := by
    rw [← mul_one (j:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  have hl := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hx')).mpr (he.trans (ha.trans hu))
  exact (log_case hx' hl).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end SphericalCovering.ExteriorHigh.Weights.Entropy
