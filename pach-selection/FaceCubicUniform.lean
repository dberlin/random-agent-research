module

public import FaceCubicTurn
public import FaceFGAngular

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real _root_.PachSelection.Orthant.Localization

variable {L : Plane →L[ℝ] ℝ} {c u D : ℝ}

def cubicObjective (L : Plane →L[ℝ] ℝ) (c u D : ℝ) : Test :=
  ⟨fun z => weight z*short (0.017*(u*D)^3) u (coordinate L c z),
    by
      have hr : Continuous radius := by unfold radius; fun_prop
      have hn (z : Plane) := (radius_pos z).ne'
      have hc : Continuous (coordinate L c) := (L.continuous.add continuous_const).div hr hn
      exact ((hr.inv₀ hn).pow 3).mul ((short_cont (0.017*(u*D)^3) u).comp hc)⟩

lemma cubic_atoms (hu : 0 ≤ u) (hD : 0 ≤ D) (z : Plane) (h : 0 ≤ cost L c z) :
    cubicObjective L c u D z ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos (weight_pos z).le (short_nonpos (by positivity) hu
    (nonneg_of_mul_nonneg_right h (weight_pos z)))

lemma cubic_segments (hu : 0 ≤ u) (hD : 0 ≤ D) (hd : ∀ z, |coordinate L c z| ≤ D) :
    ZeroSegments L c (cubicObjective L c u D) := by
  intro p q hne a b ha hb hm
  obtain ⟨C⟩ := has_chart hne
  obtain ⟨A,B,hh⟩ := C.density_trig a b
  obtain ⟨α,β,hx⟩ := C.coord_trig L c
  have h₁ : C.turn 1-C.turn 0 < π := by
    unfold Chart.turn
    linarith only [Real.arctan_lt_pi_div_two (C.z 1),Real.neg_pi_div_two_lt_arctan (C.z 0)]
  have h₂ (θ : ℝ) (hθ : θ ∈ Icc (C.turn 0) (C.turn 1)) : 0 ≤ trig A B θ := by
    obtain ⟨t,ht,rfl⟩ := C.turn_surj hθ
    apply nonneg_of_mul_nonneg_left _ (C.speed_pos t)
    rw [← hh]
    exact mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb))
      (weight_pos _).le
  have h₃ := (along_substitution C hh hx (fun x => x)).symm.trans hm
  exact (along_substitution C hh hx (short (0.017*(u*D)^3) u)).trans_le
    (cubic_angular C.turn_lt h₁ hu hD (C.amplitude_le hx hd) h₂ h₃)

theorem uniform_cubic {K : Set Plane} (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (hu : 0 ≤ u) (hD : 0 ≤ D) (hd : ∀ z, |coordinate L c z| ≤ D)
    (hm : 0 ≤ ∫ z in K, moment L c z) :
    (∫ z in K, weight z*short (0.017*(u*D)^3) u (coordinate L c z)) ≤ 0 :=
  uniform_objective hk hv hp (cubicObjective L c u D) (cubic_atoms hu hD) (cubic_segments hu hD hd) hm

end PachSelection.Orthant.NeedleSelection
