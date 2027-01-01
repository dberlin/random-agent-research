module

public import PachRefineMomentDeficit
public import PachRefineMomentMetric

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {τ γ δ : ℝ} {H T M : Fin d → Mat d} {A : Mat d} {z : Vec d}

lemma quad_nonneg {B : Mat d} (psd : B.PosSemidef) (v : Space d) : 0 ≤ quad B v := by
  have h := psd.dotProduct_mulVec_nonneg v.ofLp
  rwa [star_trivial] at h

lemma quad_total (H : Fin d → Mat d) (z : Vec d) (v : Space d) :
    quad (∑ i, z i • H i) v = ∑ i, z i*quad (H i) v := by
  unfold quad
  rw [sum_mulVec,dotProduct_sum]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma clip_tests (hd : 0 < d) (gp : 0 < γ) (tp : 0 < τ) (ridge_le : δ^2 ≤ τ)
    (clip : ∀ i, Clip (ridge (H i) δ) (T i) (M i) τ) (psd : ∀ i, (H i).PosSemidef)
    (zp : ∀ i, 0 < z i) (v : Space d) (unit : ‖v‖ = 1)
    (cap : γ*quad (∑ i, z i • H i) v ≤ γ^2*τ) :
    (∑ i, clipped τ γ (z i)*quad (T i) v) ≤ d*(4*τ) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have price i : clipped τ γ (z i)*quad (T i) v ≤
      (d:ℝ)/γ*(z i*quad (H i) v)+2*τ := by
    have cost := quad_le (clip i).smooth v
    have bound := quad_le (clip i).upper v
    rw [quad_one,unit,one_pow] at bound
    rw [quad_add,ridge,quad_add,quad_smul,quad_smul,quad_smul,quad_one,unit,one_pow] at cost
    have smooth : quad (T i) v ≤ d*quad (H i) v+2*τ := by linarith only [cost,ridge_le]
    exact (test_one (mul_nonneg dp.le (quad_nonneg (psd i) v)) (zp i).le gp tp bound smooth).trans_eq
      (by ring)
  refine (sum_le_sum (s := univ) (fun i _ => price i)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← quad_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have c : quad (∑ i, z i • H i) v ≤ γ*τ := by
    apply le_of_mul_le_mul_left _ gp
    exact cap.trans_eq (by ring)
  have pay := mul_le_mul_of_nonneg_left c (div_nonneg dp.le gp.le)
  rw [← mul_assoc,div_mul_cancel₀ _ gp.ne'] at pay
  linarith only [pay,mul_pos dp tp]

lemma bottom_admissible (hd : 0 < d) (gp : 0 < γ) (tp : 0 < τ) (ridge_le : δ^2 ≤ τ)
    (clip : ∀ i, Clip (ridge (H i) δ) (T i) (M i) τ) (psd : ∀ i, (H i).PosSemidef)
    (zp : ∀ i, 0 < z i) (ha : A.PosSemidef) (dom : (A - γ • ∑ i, z i • H i).PosSemidef)
    {budget : ℝ} (room : d*log (4*τ)+∑ i, deficit τ γ (z i) ≤ budget) :
    admissible T budget (lowPlane ha.isHermitian (γ^2*τ)) := by
  intro v hv unit
  have cap := (quad_le dom v).trans (low_cap ha _ v hv unit)
  rw [quad_smul] at cap
  have pos (i) : 0 < quad (T i) v := by
    have nz : v.ofLp ≠ 0 := by
      intro zero
      have h : v = 0 := by ext j; exact congrFun zero j
      rw [h,norm_zero] at unit
      exact zero_ne_one unit
    simpa only [quad,star_trivial] using (clip i).pt.dotProduct_mulVec_pos nz
  exact (test_log hd tp pos (clip_tests hd gp tp ridge_le clip psd zp v unit cap)).trans room

end PachSelection.Refine
