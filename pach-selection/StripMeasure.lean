module

public import CapBand
public import PachCoupledVolume

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Real Metric OrthantWitness Cap Submodule
open scoped RealInnerProductSpace Pointwise
variable {k d : ℕ}
local notation "E" => PachPoint d
local notation "F" => PachPoint (k+1)

def strip (u : E) (a : ℝ) : Set (Sphere d) := {x | |⟪u,x.val⟫| ≤ a}

lemma strip_meas (u : E) (a : ℝ) : MeasurableSet (strip u a) :=
  (isClosed_le (continuous_const.inner continuous_subtype_val).abs continuous_const).measurableSet

private lemma slab (u : F) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    volume.real {x : F | ‖x‖ ≤ 1 ∧ |⟪u,x⟫| ≤ a} ≤ 2*a*ballKappa k := by
  let e := EuclideanSpace.single (0 : Fin (k+1)) (1:ℝ)
  let U := (ℝ ∙ (e-u))ᗮ.reflection
  have he : U e = u := reflection_sub (by simp [e,hu])
  let S := {x : F | ‖x‖ ≤ 1 ∧ |⟪u,x⟫| ≤ a}
  have hs : IsClosed S := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (show Continuous (fun x : F => |⟪u,x⟫|) by fun_prop) continuous_const)
  have hp := U.measurePreserving.comp (join_volume (k:=k))
  have hsub : (U ∘ Cap.join) ⁻¹' S ⊆ Set.Icc (-a) a ×ˢ closedBall (0:PachPoint k) 1 := by
    intro z hz
    have h₁ : ‖U (Cap.join z)‖ ≤ 1 := hz.1
    have h₂ : |⟪u,U (Cap.join z)⟫| ≤ a := hz.2
    rw [← he,U.inner_map_map] at h₂
    rw [U.norm_map] at h₁
    refine ⟨abs_le.mp ?_,?_⟩
    · simpa [e,EuclideanSpace.inner_single_left,Cap.join] using h₂
    · rw [mem_closedBall,dist_zero_right]
      have h := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      rw [join_sq] at h
      nlinarith [sq_nonneg z.1]
  have h := measureReal_mono (μ:=volume.prod volume) hsub (by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith : -a ≤ a),
    show a - -a = 2*a by ring,Measure.real,hp.measure_preimage hs.measurableSet.nullMeasurableSet] at h
  exact h

/-- A dimension-uniform strip estimate, with area normalized on the
    full sphere. The proof uses only cylinder volume and rotation. -/
theorem strip_mass (hd : 0 < d) (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    sphericalMass (strip u a) ≤ 4 * √(d:ℝ) * a := by
  have sub : sector (strip u a) ⊆ {x : E | ‖x‖ ≤ 1 ∧ |⟪u,x⟫| ≤ a} := by
    intro x hx
    refine ⟨mem_closedBall_zero_iff.mp (sector_ball _ hx),?_⟩
    obtain ⟨t,ht,_,⟨z,hz,rfl⟩,rfl⟩ := hx
    rw [real_inner_smul_right,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hz
  have h := measureReal_mono (μ:=volume) sub
    (measure_ne_top_of_subset (fun _ hx => mem_closedBall_zero_iff.mpr hx.1)
      (isCompact_closedBall (0:E) 1).measure_lt_top.ne)
  rw [sector_mass hd (strip_meas _ _)] at h
  apply (mul_le_mul_iff_right₀ (ballKappa_pos hd)).mp
  cases d with
  | zero => omega
  | succ k =>
    refine (h.trans (slab u hu ha)).trans ?_
    refine (mul_le_mul_of_nonneg_left (cylinder_aspect k) (by positivity : 0 ≤ 2*a)).trans_eq ?_
    rw [Nat.cast_succ]
    ring

end PachSelection.LiftBound
