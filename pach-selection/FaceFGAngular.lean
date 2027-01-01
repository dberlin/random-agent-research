module

public import FaceFGAffine
public import FaceFGOrient

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real
open _root_.PachSelection.Orthant.Localization (along AngularNeedles moment loss)

variable {K : Set Plane} {w : Profile} {x y : Plane} {L : Plane →L[ℝ] ℝ} {c u : ℝ}

lemma affine_integral {a b : ℝ} (ha : ∀ s ∈ Ioo (0:ℝ) 1, w.val s = sliceLine a b s) (f : Test) :
    segmentLaw w x y f = ∫ t in (0:ℝ)..1, along x y a b f t := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change w.val t*f (path x y t) = sliceLine a b t*f (path x y t)
  rw [ha t ht]

def ZeroSegments (L : Plane →L[ℝ] ℝ) (c : ℝ) (g : Test) : Prop :=
  ∀ {p q : Plane}, p ≠ q → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    (∫ t in (0:ℝ)..1, along p q a b (moment L c) t) = 0 →
    (∫ t in (0:ℝ)..1, along p q a b g t) ≤ 0

lemma oriented_objective {g : Test} (hatom : ∀ z, 0 ≤ cost L c z → g z ≤ 0) (law : ZeroSegments L c g)
    (hv : Convex ℝ K)
    (hx : x ∈ K) (hy : y ∈ K) (hxy : L x ≤ L y) (hw : w ∈ normalized)
    (he : segmentLaw w x y ∈ (feasible (needles K) (cost L c)).extremePoints ℝ) :
    segmentLaw w x y g ≤ 0 := by
  by_contra! hg
  have hf : 0 ≤ segmentLaw w x y (cost L c) := he.1.2
  obtain ⟨hne,s,hs,h₁,h₂⟩ := crossing_of_atom hatom hxy hw hf hg
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ (t-s)*cost L c (path x y t) := by
    rcases le_total t s with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (h₁ t ⟨ht.1.le,h⟩)
    exact mul_nonneg (sub_nonneg.mpr h) (h₂ t ⟨h,ht.2.le⟩)
  obtain ⟨a,b,ha,hb,h⟩ := strict_affine hv hx hy hne hw he hs hh
  rw [affine_integral h] at hf hg
  exact hg.not_ge (Localization.slack_of_segments (L := L) (c := c) g.continuous hatom law hne ha hb hs h₁ h₂ hf)

lemma oriented_loss (law : AngularNeedles) (hu : 0 ≤ u) (hv : Convex ℝ K)
    (hx : x ∈ K) (hy : y ∈ K) (hxy : L x ≤ L y) (hw : w ∈ normalized)
    (he : segmentLaw w x y ∈ (feasible (needles K) (cost L c)).extremePoints ℝ) :
    segmentLaw w x y (objective L c u) ≤ 0 :=
  oriented_objective (L := L) (c := c) (Localization.atom hu) (Localization.segment_loss law hu) hv hx hy hxy hw he

theorem uniform_objective (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    {L : Plane →L[ℝ] ℝ} {c : ℝ} (g : Test) (ha : ∀ z, 0 ≤ cost L c z → g z ≤ 0)
    (law : ZeroSegments L c g) (hm : 0 ≤ ∫ z in K, moment L c z) : (∫ z in K, g z) ≤ 0 := by
  by_contra! hg
  obtain ⟨x,hx,y,hy,w,hw,he,hh⟩ := positive_extreme hk hv hp (cost L c) g hm hg
  rcases le_total (L x) (L y) with h|h
  · exact hh.not_ge (oriented_objective ha law hv hx hy h hw he)
  rw [← reversed_law w x y] at he hh
  exact hh.not_ge (oriented_objective ha law hv hy hx h (reversed_normalized hw) he)

/-- Specialized uniform localization for the gnomonic constraint. No
abstract measure-localization theorem or extra section condition is assumed. -/
theorem uniform_loss (law : AngularNeedles) (hk : IsCompact K) (hv : Convex ℝ K)
    (hp : 0 < volume.real K) (L : Plane →L[ℝ] ℝ) (c : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hm : 0 ≤ ∫ z in K, moment L c z) : (∫ z in K, loss L c u z) ≤ 0 := by
  exact uniform_objective hk hv hp (objective L c u) (Localization.atom hu) (Localization.segment_loss law hu) hm

end PachSelection.Orthant.NeedleSelection
