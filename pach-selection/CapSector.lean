module

public import CapCylinder

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp Finset Real OrthantWitness
variable {k : ℕ}
local notation "F" => PachPoint (k+1)

/-- Open radial interval, closed angular cut; this differs from half
    the ball by exactly the angular band, not by an affine slice. -/
def source (k : ℕ) := {x : PachPoint (k+1) | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖/((k:ℝ)+1) ≤ x 0}

def cut (k : ℕ) := {v : Sphere (k+1) | 1/((k:ℝ)+1) ≤ v.val 0}

lemma source_measurable (k : ℕ) : MeasurableSet (source k) := by
  exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (show Continuous (fun x : PachPoint (k+1) => ‖x‖/((k:ℝ)+1)) by fun_prop)
        (show Continuous (fun x : PachPoint (k+1) => x 0) by fun_prop)).measurableSet)

lemma cut_measurable (k : ℕ) : MeasurableSet (cut k) :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

lemma source_ball (k : ℕ) : source k ⊆ ball 0 1 := fun _ h => by
  rw [mem_ball,dist_zero_right]; exact h.2.1

lemma source_finite (k : ℕ) : volume (source k) ≠ ⊤ :=
  (measure_mono (source_ball k)).trans_lt measure_ball_lt_top |>.ne

lemma source_sector (k : ℕ) : source k = sector (cut k) := by
  ext x
  constructor
  · rintro ⟨hp,ht,hw⟩
    let v : Sphere (k+1) := ⟨‖x‖⁻¹ • x,by rw [mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (norm_pos_iff.mp hp)⟩
    have hv : v ∈ cut k := by
      change 1/((k:ℝ)+1) ≤ ‖x‖⁻¹ * x 0
      rw [le_inv_mul_iff₀ hp,mul_one_div]
      exact hw
    exact ⟨‖x‖,⟨hp,ht⟩,v.val,⟨v,hv,rfl⟩,smul_inv_smul₀ hp.ne' _⟩
  · rintro ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
    have hm : ‖v.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using v.property
    change 0 < ‖t • v.val‖ ∧ ‖t • v.val‖ < 1 ∧ ‖t • v.val‖/((k:ℝ)+1) ≤ t * v.val 0
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hm,mul_one]
    refine ⟨ht.1,ht.2,?_⟩
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (show 1/((k:ℝ)+1) ≤ v.val 0 from hv) ht.1.le

lemma source_large (hk : 63 ≤ k) : ballKappa (k+1) / 3 ≤ volume.real (source k) := by
  let B := ball (0:F) 1
  let T := (fun x : F => -x) ⁻¹' source k
  have hT : volume T = volume (source k) := (Measure.measurePreserving_neg volume).measure_preimage
    (source_measurable k).nullMeasurableSet
  have hs : B ⊆ (source k ∪ T) ∪ belt k := by
    intro x hx
    have hl : ‖x‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hx
    by_cases h : |x 0| ≤ 1/((k:ℝ)+1)
    · exact Or.inr ⟨hl.le,h⟩
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr (by intro he; subst x; simp at h; linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hu := (div_le_div_of_nonneg_right hl.le (by positivity : 0 ≤ (k:ℝ)+1)).trans (le_of_not_ge h)
    refine Or.inl ?_
    rcases le_total 0 (x 0) with ha|ha
    · exact Or.inl ⟨hp,hl,by rwa [abs_of_nonneg ha] at hu⟩
    · right
      change -x ∈ source k
      simp only [source,Set.mem_ofPred_eq,norm_neg,PiLp.neg_apply]
      exact ⟨hp,hl,by rwa [abs_of_nonpos ha] at hu⟩
  have hb : volume (belt k) ≠ ⊤ := measure_ne_top_of_subset
    (show belt k ⊆ closedBall (0:F) 1 from fun _ h => by rw [mem_closedBall,dist_zero_right]; exact h.1)
    measure_closedBall_lt_top.ne
  have a : volume B ≤ volume (source k) + volume T + volume (belt k) :=
    (measure_mono hs).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  rw [hT] at a
  have hs' := source_finite k
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hs',hs'⟩,hb⟩) a
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs',hs'⟩) hb,ENNReal.toReal_add hs' hs'] at h
  have he : volume.real B = ballKappa (k+1) := by
    rw [ballKappa,Measure.addHaar_closedBall_eq_addHaar_ball]
    rfl
  change volume.real B ≤ volume.real (source k) + volume.real (source k) + volume.real (belt k) at h
  linarith only [h,he,belt_small hk]

theorem cut_large (hk : 63 ≤ k) : 1/3 ≤ sphericalMass (cut k) := by
  have h := source_large hk
  rw [source_sector,sector_mass (Nat.succ_pos k) (cut_measurable k)] at h
  exact le_of_mul_le_mul_left (by rw [mul_one_div]; exact h) (ballKappa_pos (Nat.succ_pos k))

end PachSelection.LiftBound.Cap
