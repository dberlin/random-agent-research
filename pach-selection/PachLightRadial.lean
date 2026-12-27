module

public import PachLightBasic
public import PachLightSplit

/-! The projective Jacobian for nonunit input rows, integrated along positive rays. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Matrix Finset Module WithLp
open scoped ENNReal
noncomputable section

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {S : Set (ShiftSpace i)}

/-- Split the row coefficients at the selected position and apply the basis. -/
private theorem light_slice (hD : D.det ≠ 0) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) :
    (∫ s : ℝ, ∫ w : ShiftSpace i, f (s • toLp 2 (D i) + lightRows D i w)) =
      |D.det|⁻¹ * ∫ y, f y := by
  let e := (lightSplit (fun _ : Fin d => ℝ) i).symm
  let g : ℝ × ShiftSpace i → Fin d → ℝ := fun q => e (q.1,q.2.ofLp)
  have hg : MeasurePreserving g (volume.prod volume) volume :=
    (lightSplit_preserving (X := fun _ : Fin d => ℝ) (fun _ => volume) i).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp {l // l ≠ i}))
  let L := Dᵀ.toLin'
  have hL : L.det = D.det := by rw [show L = _ from rfl, LinearMap.det_toLin', det_transpose]
  let T := (toLp 2) ∘ L ∘ g
  have hT : Measurable T := (PiLp.volume_preserving_toLp _).measurable.comp
    (L.continuous_of_finiteDimensional.measurable.comp hg.measurable)
  have hm : (volume.prod volume).map T = ENNReal.ofReal |D.det|⁻¹ • volume := by
    rw [show T = _ from rfl, ← Measure.map_map (PiLp.volume_preserving_toLp _).measurable
      (L.continuous_of_finiteDimensional.measurable.comp hg.measurable),
      ← Measure.map_map L.continuous_of_finiteDimensional.measurable hg.measurable,
      hg.map_eq, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (hL.trans_ne hD),
      Measure.map_smul _ (PiLp.volume_preserving_toLp _).measurable.aemeasurable,
      (PiLp.volume_preserving_toLp _).map_eq, hL, abs_inv]
  have hi : Integrable f ((volume.prod volume).map T) := by
    rw [hm]; exact hf.smul_measure ENNReal.ofReal_ne_top
  have he (s : ℝ) (w : ShiftSpace i) : T (s,w) = s • toLp 2 (D i) + lightRows D i w := by
    have he' : g (s,w) = s • Pi.single i 1 + lightPad i w := by
      ext j
      by_cases hj : j = i
      · subst j; simp [g, e]
      · have hh := lightSplit_other (X := fun _ : Fin d => ℝ) i (s,w.ofLp) ⟨j,hj⟩
        simp only [g, e, hh, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj,
          smul_zero, zero_add]
        exact (lightPad_other i w ⟨j,hj⟩).symm
    change toLp 2 (Dᵀ.toLin' (g (s,w))) = _
    rw [he', Matrix.toLin'_apply, mulVec_transpose, add_vecMul, smul_vecMul, single_one_vecMul]
    rfl
  have h := integral_map hT.aemeasurable hi.aestronglyMeasurable
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_prod (fun x => f (T x)) (hi.comp_measurable hT)] at h
  simpa only [he] using h.symm

def lightCone (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (S : Set (ShiftSpace i)) :=
  (fun q : ℝ × ShiftSpace i => q.1 • lightDir D i q.2) '' (Set.Ioc 0 1 ×ˢ S)

private theorem light_ray_unique (hD : D.det ≠ 0) {z w : ShiftSpace i} {s t : ℝ}
    (ht : 0 < t) (he : s • lightDir D i z = t • lightDir D i w) : s = t ∧ z = w := by
  have hs : s = t := mul_right_cancel₀ hD (by rw [← lightDir_det D i z, he, lightDir_det])
  subst s
  have hd := congrArg (fun x => t⁻¹ • x) he
  simp only [inv_smul_smul₀ ht.ne'] at hd
  have hh := congrArg WithLp.ofLp hd
  rw [lightDir_eq, lightDir_eq] at hh
  have heq := sub_right_inj.mp (vecMul_injective_of_isUnit
    (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hD)) hh)
  exact ⟨rfl, by ext j; simpa using congrFun heq j.val⟩

theorem lightCone_measurable (hD : D.det ≠ 0) (hS : MeasurableSet S) :
    MeasurableSet (lightCone D i S) := by
  have hc := (lightRows D i).continuous_of_finiteDimensional
  apply (measurableSet_Ioc.prod hS).image_of_measurable_injOn
  · unfold lightDir; fun_prop
  · exact fun _ _ _ h he => Prod.ext (light_ray_unique hD h.1.1 he).1 (light_ray_unique hD h.1.1 he).2

theorem lightCone_mem (hD : D.det ≠ 0) (s : ℝ) (z : ShiftSpace i) :
    s • lightDir D i z ∈ lightCone D i S ↔ s ∈ Set.Ioc (0 : ℝ) 1 ∧ z ∈ S := by
  constructor
  · rintro ⟨⟨t,w⟩, ⟨ht,hw⟩,he⟩
    obtain ⟨rfl,rfl⟩ := light_ray_unique hD ht.1 he.symm
    exact ⟨ht,hw⟩
  · exact fun h => ⟨(s,z),h,rfl⟩

/-- Radial disintegration of the entire event. The coefficient part costs `s^(d-1)`;
    the remaining `n` determinant factors cost `s^n`. -/
theorem lightCone_integral (hD : D.det ≠ 0) (hS : MeasurableSet S) (n : ℕ)
    (hi : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => |(D.updateRow i y.ofLp).det| ^ n)
      (lightCone D i S)) :
    ((d+n : ℕ) : ℝ) * (∫ y in lightCone D i S, |(D.updateRow i y.ofLp).det| ^ n) =
      |D.det| ^ (n+1) * volume.real S := by
  let k := finrank ℝ (ShiftSpace i)
  have hdim : k + 1 = d := by
    unfold k ShiftSpace
    rw [finrank_euclideanSpace, ← Fintype.card_option,
      Fintype.card_congr (Equiv.optionSubtypeNe i), Fintype.card_fin]
  let f := (lightCone D i S).indicator
    (fun y : EuclideanSpace ℝ (Fin d) => |(D.updateRow i y.ofLp).det| ^ n)
  have hm := lightCone_measurable hD hS
  have hf : Integrable f := (integrable_indicator_iff hm).mpr hi
  have hs (s : ℝ) (hs : s ≠ 0) :
      (∫ w : ShiftSpace i, f (s • toLp 2 (D i) + lightRows D i w)) =
      (Set.Ioc (0:ℝ) 1).indicator (fun s => s ^ (k+n) * (volume.real S * |D.det| ^ n)) s := by
    have h := Measure.integral_comp_smul volume
      (fun w : ShiftSpace i => f (s • toLp 2 (D i) + lightRows D i w)) (-s)
    simp only [map_smul, map_neg, neg_smul, ← smul_sub, ← sub_eq_add_neg, abs_inv, abs_pow, abs_neg,
      smul_eq_mul] at h
    change (∫ z : ShiftSpace i, f (s • lightDir D i z)) = (|s| ^ k)⁻¹ * _ at h
    rw [← mul_inv_cancel_left₀ (pow_ne_zero k (abs_ne_zero.mpr hs))
      (∫ w : ShiftSpace i, f (s • toLp 2 (D i) + lightRows D i w)), ← h]
    by_cases hmem : s ∈ Set.Ioc (0:ℝ) 1
    · have he : (fun z : ShiftSpace i => f (s • lightDir D i z)) =
          S.indicator (fun _ => |s * D.det| ^ n) := by
        ext z
        unfold f
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem ((lightCone_mem hD s z).mpr ⟨hmem,hz⟩),
            Set.indicator_of_mem hz, lightDir_det]
        · rw [Set.indicator_of_notMem (show s • lightDir D i z ∉ lightCone D i S from
            fun h' => hz ((lightCone_mem hD s z).mp h').2), Set.indicator_of_notMem hz]
      rw [he, integral_indicator hS, setIntegral_const, smul_eq_mul, Set.indicator_of_mem hmem,
        abs_mul, abs_of_pos hmem.1, mul_pow, pow_add]
      ring
    · simp [f, Set.indicator, lightCone_mem hD, hmem]
  have h := light_slice hD i hf
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  rw [integral_congr_ae (hne.mono hs), integral_indicator measurableSet_Ioc, integral_mul_const,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, show f = _ from rfl, integral_indicator hm] at h
  have hcast : ((d+n : ℕ) : ℝ) = ((k+n : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d+n = k+n+1)
  rw [hcast, pow_succ]
  have hdet := abs_pos.mpr hD
  field_simp at h
  linarith only [h]

end
end PachSelection
