module

public import CapRotation

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "F" => PachPoint (k+1)
local notation "B" => ball (0:F) 1

lemma ray_sq {A : Set F} (h : volume A ≠ ⊤) (i : ι) :
    IntegrableOn (fun x => ray x i ^ 2) A := by simpa only [sq] using ray_integrable h i i

lemma trace {A : Set F} (h : volume A ≠ ⊤) : ∑ i, mass A i = volume.real A := by
  unfold mass
  rw [← integral_finsetSum univ (fun i _ => ray_sq h i)]
  calc
    _ = ∫ _x in A, (1:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:F))] with x hx
      have hsq : ‖ray x‖^2 = 1 := by rw [ray_norm (norm_pos_iff.mpr hx),one_pow]
      simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using hsq
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]

lemma ball_volume (k : ℕ) : volume.real (ball (0:PachPoint (k+1)) 1) = ballKappa (k+1) := by
  rw [ballKappa,Measure.addHaar_closedBall_eq_addHaar_ball]
  rfl

lemma ball_mass (i : ι) : ((k:ℝ)+1)*mass B i = ballKappa (k+1) := by
  have he (j : ι) : mass B j = mass B i := equal_mass j i fun U _ => by
    ext x; simp only [Set.mem_preimage,mem_ball,dist_zero_right,U.norm_map]
  have h := trace (A:=B) measure_ball_lt_top.ne
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,ball_volume] at h
  exact h

lemma axial_upper : mass (source k) 0 ≤ mass B 0 :=
  setIntegral_mono_set (ray_sq measure_ball_lt_top.ne 0)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (source_ball k))

private lemma controlled (x : F) (hx : x ∈ B) :
    ray x 0 ^ 2 ≤ (source k).indicator (fun y => ray y 0 ^ 2) x +
      (source k).indicator (fun y => ray y 0 ^ 2) (-x) + (1/((k:ℝ)+1))^2 := by
  have hn (y : F) : 0 ≤ (source k).indicator (fun z => ray z 0 ^ 2) y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [mem_ball,dist_zero_right] at hx
  by_cases hx₀ : x = 0
  · subst x; simp [ray,source]; positivity
  have hp := norm_pos_iff.mpr hx₀
  by_cases ht : ‖x‖/((k:ℝ)+1) ≤ x 0
  · rw [Set.indicator_of_mem (show x ∈ source k from ⟨hp,hx,ht⟩)]
    exact (le_add_of_nonneg_right (hn _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  by_cases ht' : ‖x‖/((k:ℝ)+1) ≤ -x 0
  · have hm : -x ∈ source k := by simpa only [source,Set.mem_ofPred_eq,norm_neg,PiLp.neg_apply]
      using (show 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖/((k:ℝ)+1) ≤ -x 0 from ⟨hp,hx,ht'⟩)
    rw [Set.indicator_of_mem hm]
    have he : ray (-x) 0 ^ 2 = ray x 0 ^ 2 := by simp [ray]
    rw [he]
    exact (le_add_of_nonneg_left (hn _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h : |ray x 0| ≤ 1/((k:ℝ)+1) := by
    change |‖x‖⁻¹*x 0| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one_div]
    exact abs_le.mpr ⟨by linarith,le_of_not_ge ht⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (le_add_of_nonneg_left (add_nonneg (hn _) (hn _)))

lemma axial_lower : mass B 0 ≤ 2*mass (source k) 0 + (1/((k:ℝ)+1))^2*ballKappa (k+1) := by
  let f := (source k).indicator (fun y => ray y 0 ^ 2)
  have hf : Integrable f := (ray_sq (source_finite k) 0).integrable_indicator (source_measurable k)
  have hn : Integrable (fun x => f (-x)) := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf
  have hU : (fun x : F => -x) ⁻¹' B = B := by ext x; simp [mem_ball]
  have he := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg F).measurableEmbedding f B
  rw [hU] at he
  have eq : (∫ x in B, f x) = mass (source k) 0 := by
    unfold f mass
    rw [setIntegral_indicator (source_measurable k),Set.inter_eq_right.mpr (source_ball k)]
  have hc := setIntegral_mono_on (ray_sq measure_ball_lt_top.ne 0)
    ((hf.integrableOn.add hn.integrableOn).add
      (integrableOn_const (C:=(1/((k:ℝ)+1))^2) measure_ball_lt_top.ne)) measurableSet_ball controlled
  rw [integral_add' (hf.integrableOn.add hn.integrableOn)
      (integrableOn_const (C:=(1/((k:ℝ)+1))^2) measure_ball_lt_top.ne),
    integral_add' hf.integrableOn hn.integrableOn,he,eq,setIntegral_const,smul_eq_mul,ball_volume] at hc
  exact hc.trans_eq (by ring)

end PachSelection.LiftBound.Cap
