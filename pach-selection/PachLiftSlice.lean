module

public import PachSphereSector
public import ApexSection

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Metric Real ApexSection OrthantWitness
open scoped Pointwise RealInnerProductSpace
variable {k : ℕ} {z : ApexSection.V (k+1)}
local notation "E" => ApexSection.V k
local notation "F" => ApexSection.V (k+1)

/-- Transverse coordinates of orthogonal projection onto the hyperplane normal to `z`. -/
def projection (e : Frame z) (hz : ‖z‖ = 1) : F →ₗ[ℝ] E where
  toFun := trans e hz
  map_add' x y := by
    apply embed_injective e
    rw [embed_trans,embed_add,embed_trans,embed_trans,inner_add_right,add_smul]
    abel
  map_smul' a x := by
    apply embed_injective e
    rw [RingHom.id_apply,embed_trans,embed_smul,embed_trans,real_inner_smul_right,
      smul_sub,mul_smul]

lemma projection_plane (e : Frame z) (hz : ‖z‖ = 1) (s : ℝ) (x : E) :
    projection e hz (plane e s x) = x := by
  apply embed_injective e
  change embed e (trans e hz _) = _
  rw [embed_trans,plane_inner e hz,plane,add_sub_cancel_left]

def Radial (K : Set E) : Prop := ∀ r : ℝ, 0 < r → ∀ x, r • x ∈ K ↔ x ∈ K

def cylinder (e : Frame z) (hz : ‖z‖ = 1) (K : Set E) :=
  closedBall (0:F) 1 ∩ projection e hz ⁻¹' K

lemma cylinder_compact (e : Frame z) (hz : ‖z‖ = 1) {K : Set E} (hc : IsClosed K) :
    IsCompact (cylinder e hz K) :=
  (isCompact_closedBall _ _).inter_right (hc.preimage (projection e hz).continuous_of_finiteDimensional)

private lemma section_mem (e : Frame z) (hz : ‖z‖ = 1) (K : Set E) (s : ℝ) (x : E) :
    x ∈ slice e (cylinder e hz K) s ↔ s^2 + ‖x‖^2 ≤ 1 ∧ x ∈ K := by
  simp only [slice,cylinder,Set.mem_preimage,Set.mem_inter_iff,mem_closedBall,
    dist_zero_right,projection_plane]
  rw [← plane_norm e hz]
  exact and_congr_left' (by constructor <;> intro h <;> nlinarith [norm_nonneg (plane e s x)])

lemma section_volume (hk : 0 < k) (e : Frame z) (hz : ‖z‖ = 1) {K : Set E}
    (hr : Radial K) (s : ℝ) :
    volume.real (slice e (cylinder e hz K) s) =
      √(1-s^2)^k * volume.real (closedBall 0 1 ∩ K) := by
  let r := √(1-s^2)
  by_cases hs : s^2 < 1
  · have hp : 0 < r := sqrt_pos.mpr (sub_pos.mpr hs)
    have he : slice e (cylinder e hz K) s = r • (closedBall 0 1 ∩ K) := by
      ext x
      rw [section_mem]
      have hq : r^2 = 1-s^2 := sq_sqrt (sub_nonneg.mpr hs.le)
      constructor
      · rintro ⟨hm,hx⟩
        refine ⟨r⁻¹ • x,⟨?_,(hr _ (inv_pos.mpr hp) _).mpr hx⟩,smul_inv_smul₀ hp.ne' x⟩
        rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
          inv_mul_le_iff₀ hp,mul_one]
        nlinarith [norm_nonneg x]
      · rintro ⟨y,⟨hy,hk'⟩,rfl⟩
        refine ⟨?_,(hr _ hp _).mpr hk'⟩
        rw [mem_closedBall,dist_zero_right] at hy
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        have hl := mul_le_of_le_one_right hp.le hy
        nlinarith [mul_nonneg hp.le (norm_nonneg y)]
    rw [he,Measure.real,Measure.addHaar_smul_of_nonneg volume hp.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [ApexSection.V,r,Measure.real]
  · have hn : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    have hz' : slice e (cylinder e hz K) s ⊆ {(0:E)} := by
      intro x hx
      rw [section_mem] at hx
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (by nlinarith [hx.1,norm_nonneg x]))
    rw [Measure.real,measure_mono_null hz' (measure_singleton _),ENNReal.toReal_zero,
      sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hs)),zero_pow hk.ne',zero_mul]

/-- Projection onto any transverse hyperplane preserves the angular fraction
of every closed cone. No independence of radius and direction is assumed. -/
theorem cylinder_volume (hk : 0 < k) (e : Frame z) (hz : ‖z‖ = 1) {K : Set E}
    (hc : IsClosed K) (hr : Radial K) :
    volume.real (cylinder e hz K) = ballKappa (k+1) *
      (volume.real (closedBall 0 1 ∩ K) / ballKappa k) := by
  have hU : Radial (Set.univ : Set E) := by intro r _ x; simp
  have hu : cylinder e hz Set.univ = closedBall (0:F) 1 := by simp [cylinder]
  have hb := (slice_formula e hz (cylinder_compact e hz isClosed_univ)).2
  rw [hu] at hb
  rw [(slice_formula e hz (cylinder_compact e hz hc)).2,show ballKappa (k+1) = _ from hb,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  rw [← hu,section_volume hk e hz hr,section_volume hk e hz hU,Set.inter_univ]
  change _ = _ * ballKappa k * _
  field_simp [(ballKappa_pos hk).ne']

/-- A uniform direction in one higher dimension projects to the uniform
angular law. The inclusion suffices, avoiding any choice of inverse direction at the poles. -/
theorem sphere_preimage_le (hk : 0 < k) (e : Frame z) (hz : ‖z‖ = 1) {K : Set E}
    (hc : IsClosed K) (hr : Radial K) :
    sphericalMass {x : Sphere (k+1) | projection e hz x.val ∈ K} ≤
      volume.real (closedBall 0 1 ∩ K) / ballKappa k := by
  let A := {x : Sphere (k+1) | projection e hz x.val ∈ K}
  have hm : MeasurableSet A := (hc.preimage
    ((projection e hz).continuous_of_finiteDimensional.comp continuous_subtype_val)).measurableSet
  have hi : sector A ⊆ cylinder e hz K := by
    intro x hx
    refine ⟨sector_ball A hx,?_⟩
    obtain ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩ := hx
    rw [Set.mem_preimage,map_smul]
    exact (hr t ht.1 _).mpr hy
  apply le_of_mul_le_mul_left _ (ballKappa_pos (Nat.succ_pos k))
  rw [← sector_mass (Nat.succ_pos k) hm,← cylinder_volume hk e hz hc hr]
  exact measureReal_mono hi (cylinder_compact e hz hc).measure_lt_top.ne

end PachSelection.LiftBound
