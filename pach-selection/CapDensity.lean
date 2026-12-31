module

public import CapAffine
public import PachLiftSample

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric OrthantWitness ApexGap ApexSection
variable {k : ℕ}
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

lemma continuous_direction : Continuous (direction (k:=k)) := by
  have h : Continuous (lift (k:=k)) := by
    rw [show lift (k:=k) = fun x => lift 0 + horizontal x by funext x; simpa using lift_add (0:E) x]
    exact continuous_const.add horizontal.continuous_of_finiteDimensional
  exact Continuous.subtype_mk ((h.norm.inv₀ fun x => (lift_pos x).ne').smul h) _

lemma restricted_sector (A : Set (Sphere (k+1))) :
    source k ∩ affine ⁻¹' (direction ⁻¹' A) = sector (cut k ∩ A) := by
  ext x
  constructor
  · rintro ⟨hx,ha⟩
    have he : ‖x‖ * (direction (affine x)).val 0 = x 0 := congrArg (fun y : F => y 0) (affine_dir hx)
    have hc : direction (affine x) ∈ cut k := by
      change 1/((k:ℝ)+1) ≤ _
      apply le_of_mul_le_mul_left _ hx.1
      rw [he,mul_one_div]
      exact hx.2.2
    exact ⟨‖x‖,⟨hx.1,hx.2.1⟩,_,⟨_,⟨hc,ha⟩,rfl⟩,affine_dir hx⟩
  · rintro ⟨t,ht,_,⟨v,⟨hv,ha⟩,rfl⟩,rfl⟩
    have hx : t • v.val ∈ source k := by
      rw [source_sector]
      exact ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
    have he := affine_dir hx
    have hm : ‖v.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using v.property
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hm,mul_one] at he
    have heq : direction (affine (t • v.val)) = v := Subtype.ext (smul_right_injective _ ht.1.ne' he)
    refine ⟨hx,?_⟩
    change direction (affine (t • v.val)) ∈ A
    rwa [heq]

/-- The normalized lifts have exactly the spherical probability law
    conditioned on the cap, including its boundary. -/
theorem lifted (hk : 63 ≤ k) {A : Set (Sphere (k+1))} (hA : MeasurableSet A) :
    (color hk).μ.real (direction ⁻¹' A) = sphericalMass (cut k ∩ A) / sphericalMass (cut k) := by
  change (law k (direction ⁻¹' A)).toReal = _
  rw [law_apply (continuous_direction.measurable hA),restricted_sector,source_sector,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← Measure.real,← Measure.real,
    sector_mass (Nat.succ_pos k) (cut_measurable k),
    sector_mass (Nat.succ_pos k) ((cut_measurable k).inter hA)]
  have h := ballKappa_pos (Nat.succ_pos k)
  have hc : 0 < sphericalMass (cut k) := lt_of_lt_of_le (by norm_num) (cut_large hk)
  field_simp

theorem density (hk : 63 ≤ k) : DensityBound (color hk) 3 := by
  intro A hA
  rw [lifted hk hA]
  have hm : sphericalMass (cut k ∩ A) ≤ sphericalMass A :=
    div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) measureReal_nonneg
  have h := cut_large hk
  have h₀ : 0 ≤ sphericalMass A := div_nonneg measureReal_nonneg measureReal_nonneg
  rw [div_le_iff₀ (by linarith : 0 < sphericalMass (cut k))]
  linarith only [hm,mul_le_mul_of_nonneg_left h h₀]

end PachSelection.LiftBound.Cap
