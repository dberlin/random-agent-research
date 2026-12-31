module

public import LogApex
public import CapDensity

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open OrthantWitness ApexSection MeasureTheory
variable {k : ℕ} {M : ℝ}

lemma density_corner (hk : 0 < k) (hM : 0 ≤ M) (C : Fin (k+1) → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (D : ConeFamily k) :
    ∃ i, (C i).μ.real (D.cone i) ≤ M * regularSolidAngle k := by
  let e := frame (direction_norm D.p)
  have hx : AffineIndependent ℝ (chart D.p e ∘ D.x) := (independent D.x D.nondegenerate).map'
    (chart D.p e).toAffineMap (chart_injective D.p e)
  obtain ⟨i,hi⟩ := (LogLift.vertex_minimum hk _ hx).1
  exact ⟨i,(cone_mass_le hk hM (C i) (hC i) D e i).trans (mul_le_mul_of_nonneg_left hi hM)⟩

/-- The projected auxiliary simplex is selected only after all finite
    inner approximations are fixed, so no regularity is required of S. -/
theorem density_selection (hk : 0 < k) (hM : 0 ≤ M) (C : Fin (k+1) → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (S : Fin (k+1) → Set (PachPoint k)) (p : PachPoint k)
    (hp : ∀ y : Fin (k+1) → PachPoint k, (∀ i, y i ∈ S i) → p ∈ convexHull ℝ (Set.range y)) :
    ∃ i, (C i).μ.real (S i) ≤ M * regularSolidAngle k := by
  by_contra! h
  have bound := mul_nonneg hM (regularSolidAngle_pos hk).le
  have large (i) : ENNReal.ofReal (M * regularSolidAngle k) < (C i).μ (S i) := by
    have e := (ENNReal.ofReal_lt_ofReal_iff (bound.trans_lt (h i))).mpr (h i)
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at e
  choose Y sub full mass using fun i => inscribed_mass (C i).μ (C i).ac (S i) (large i)
  obtain ⟨D,cover⟩ := enclose_hulls hk Y p full (fun y hy => hp y fun i => sub i (hy i))
  obtain ⟨i,small⟩ := density_corner hk hM C hC D
  have e := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr
    ((mass i).trans_le (measure_mono (cover i)))
  rw [ENNReal.toReal_ofReal bound] at e
  exact e.not_ge small

namespace Cap

/-- The explicit common cap law, now without external comparison hypotheses. -/
theorem obstruction (hk : 63 ≤ k) (S : Fin (k+1) → Set (PachPoint k)) (p : PachPoint k)
    (hp : ∀ y : Fin (k+1) → PachPoint k, (∀ i, y i ∈ S i) → p ∈ convexHull ℝ (Set.range y)) :
    ∃ i, (color hk).μ.real (S i) ≤ 3 * regularSolidAngle k :=
  density_selection (by omega) (by norm_num) (fun _ => color hk) (fun _ => density hk) S p hp

end Cap
end PachSelection.LiftBound
