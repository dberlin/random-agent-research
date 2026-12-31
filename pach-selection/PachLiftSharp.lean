module

public import PachLiftChart
public import PachTheoremNine
public import PachConeResponse

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory ApexSection OrthantWitness ApexGap
variable {k : ℕ} {M : ℝ}
local notation "ι" => Fin (k+1)
local notation "E" => ApexSection.V k

/-- Domination of the normalized lift law by `M` times normalized area
on the full sphere, expressed directly on Borel sets. -/
def DensityBound (C : CompactColor k) (M : ℝ) :=
  ∀ A : Set (Sphere (k+1)), MeasurableSet A → C.μ.real (direction ⁻¹' A) ≤ M * sphericalMass A

lemma cone_mass_le (hk : 0 < k) (hM : 0 ≤ M) (C : CompactColor k) (hC : DensityBound C M)
    (D : ConeFamily k) (e : Frame (direction D.p).val) (i : ι) :
    C.μ.real (D.cone i) ≤ M * vertexSolidAngle (chart D.p e ∘ D.x) i := by
  let x := chart D.p e ∘ D.x
  have hx : AffineIndependent ℝ x := (independent D.x D.nondegenerate).map'
    (chart D.p e).toAffineMap (chart_injective D.p e)
  have hc := closed_cone x (BodyCone.augmented_ne x hx) i
  let A := {y : Sphere (k+1) | projection e (direction_norm D.p) y.val ∈ ballCone x i 0}
  have hm : MeasurableSet A := (hc.preimage
    ((projection e (direction_norm D.p)).continuous_of_finiteDimensional.comp
      continuous_subtype_val)).measurableSet
  have hs : D.cone i ⊆ direction ⁻¹' A := fun _ h => direction_in_cone D.p e D.x i h
  exact (measureReal_mono hs).trans ((hC A hm).trans (mul_le_mul_of_nonneg_left
    (sphere_preimage_le hk e (direction_norm D.p) hc (radial_cone x i)) hM))

/-- Sharpness under the volume criterion: the same projected simplex
controls the masses at every color, regardless of the translation. -/
theorem cone_bound (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (D : ConeFamily k) :
    ∃ i, (C i).μ.real (D.cone i) ≤ M * regularSolidAngle k := by
  let e := frame (direction_norm D.p)
  have hx : AffineIndependent ℝ (chart D.p e ∘ D.x) := (independent D.x D.nondegenerate).map'
    (chart D.p e).toAffineMap (chart_injective D.p e)
  obtain ⟨i,hi⟩ := (theorem9_min hk pl ft _ hx).1
  exact ⟨i,(cone_mass_le hk hM (C i) (hC i) D e i).trans (mul_le_mul_of_nonneg_left hi hM)⟩

/-- The obstruction for an actual common-point selection. Inscribed
finite subhulls preserve any strictly smaller mass, so no simultaneous
empirical approximation or boundary regularity of the selection is needed. -/
theorem selection_bound (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (S : ι → Set E) (p : E)
    (hp : ∀ y : ι → E, (∀ i, y i ∈ S i) → p ∈ convexHull ℝ (Set.range y)) :
    ∃ i, (C i).μ.real (S i) ≤ M * regularSolidAngle k := by
  by_contra! h
  have hlt (i : ι) : ENNReal.ofReal (M * regularSolidAngle k) < (C i).μ (S i) := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff
      ((mul_nonneg hM (regularSolidAngle_pos hk).le).trans_lt (h i))).mpr (h i)
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  choose Y hY hfull hbig using fun i => inscribed_mass (C i).μ (C i).ac (S i) (hlt i)
  obtain ⟨D,hD⟩ := enclose_hulls hk Y p hfull (fun y hy => hp y fun i => hY i (hy i))
  obtain ⟨i,hi⟩ := cone_bound hk pl ft hM C hC D
  have hne := (hbig i).trans_le (measure_mono (hD i))
  have ht := ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _) |>.mpr hne
  rw [ENNReal.toReal_ofReal (mul_nonneg hM (regularSolidAngle_pos hk).le)] at ht
  exact ht.not_ge hi

end PachSelection.LiftBound
