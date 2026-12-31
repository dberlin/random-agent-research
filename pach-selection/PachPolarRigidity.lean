module

public import PachPolarCongruence
public import PachPolarDilation

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} {z : V (m+1)} {e : Frame z} {C : Cone m} {L : Change m}
local notation "ι" => Fin (m+1)

/-- Equality in both radius comparisons forces the normalized primal
and dual vertices to coincide. Only the exact diagonal pairing is needed. -/
lemma paired_vectors {u v : V m} {r s a : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hu : ‖u‖ ≤ r*a) (hv : ‖v‖ ≤ s*a) (he : ⟪v,u⟫ = s*r*a^2) : s • u = r • v := by
  have hu' := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hv' := pow_le_pow_left₀ (norm_nonneg v) hv 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h : ‖s • u-r • v‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      abs_of_pos hs,real_inner_smul_left,real_inner_smul_right,real_inner_comm,he]
    linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg s),mul_le_mul_of_nonneg_left hv' (sq_nonneg r)]
  exact sq_eq_zero_iff.mp h

lemma gram_of_paired_bounds (L : Change m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : s*r = (m:ℝ)+1) (hu : ∀ i : ι, ‖shape L i‖ ≤ r*‖w i‖)
    (hv : ∀ i : ι, ‖shape (opposite L) i‖ ≤ s*‖w i‖) (i j : ι) :
    ⟪shape L i,shape L j⟫ = ⟪shape (scale m r hr) i,shape (scale m r hr) j⟫ := by
  have h := paired_vectors hr hs (hu i) (hv i) (by
    rw [shape,shape,opposite_pair,hrs,real_inner_self_eq_norm_sq])
  apply mul_left_cancel₀ hs.ne'
  rw [← real_inner_smul_left,h,real_inner_smul_left,shape,shape,opposite_pair,shape,shape,
    scale_apply,scale_apply,real_inner_smul_left,real_inner_smul_right,← hrs]
  ring

lemma radius_bounds (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) (h : Chart C e L)
    {r : ℝ} (hr : 0 < r) (hv : volume.real (simplex (shape L)) = volume.real (simplex (shape (scale m r hr))))
    (ha : angle C = profile m r) (i : ι) : ‖shape L i‖ ≤ r*‖w i‖ := by
  have h' := standard_chart (scale m r hr)
  rw [← profile_eq h'] at ha
  refine equal_angle_radius hm ft h h' (scale_regular hr) hv ha (by positivity) ?_ i
  intro j
  have he : ‖w j‖ = ‖w i‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [w_norm,w_norm])
  rw [shape,scale_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hr,he]

/-- Both inequalities cannot be equalities for a nonregular section.
The weak comparison alone yields full rigidity after dualizing. -/
theorem paired_rigidity (hm : 0 < m) (ft : 2 ≤ m → FejesToth m)
    (h : Chart C e L) (hd : Chart (dual C) e (opposite L)) {r : ℝ} (hr : 0 < r)
    (hv : volume.real (simplex (shape L)) = volume.real (simplex (shape (scale m r hr))))
    (ha : angle C = profile m r) (hb : angle (dual C) = profile m (((m:ℝ)+1)/r)) :
    Congruent C (generated (flat m) (scale m r hr)) := by
  have hv' := opposite_volume_eq hv
  rw [opposite_scale] at hv'
  apply chart_congruent h (standard_chart (scale m r hr))
  exact gram_of_paired_bounds L hr (show 0 < ((m:ℝ)+1)/r by positivity) (div_mul_cancel₀ _ hr.ne')
    (radius_bounds hm ft h hr hv ha) (radius_bounds hm ft hd (by positivity) hv' hb)

end PachSelection.PolarComparison
