module

public import PachBodyTree

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory BodyCone
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Ambient volumes of genuine convex hulls of tuples in `B`.
Degenerate tuples are allowed and contribute zero in positive dimension. -/
def inscribedVolumes (B : Set E) :=
  (fun z : ι → E => volume.real (convexHull ℝ (Set.range z))) '' {z | ∀ i, z i ∈ B}

lemma inscribed_max {B : Set E} (hb : IsCompact B) (hn : B.Nonempty) :
    IsGreatest (inscribedVolumes B) (sSup (inscribedVolumes B)) := by
  have hm : Continuous (fun z : ι → E => ballAugment z) := by
    refine continuous_matrix fun i j => ?_
    cases j using Fin.cases with
    | zero => simp only [ballAugment_zero]; exact continuous_const
    | succ j => simp only [ballAugment_succ]; fun_prop
  have hc : Continuous (fun z : ι → E => volume.real (convexHull ℝ (Set.range z))) := by
    simp only [hull_volume]
    exact hm.matrix_det.abs.div_const _
  have ht : IsCompact {z : ι → E | ∀ i, z i ∈ B} := isCompact_pi_infinite (fun _ => hb)
  obtain ⟨b,hb'⟩ := hn
  obtain ⟨z,hz,hmax⟩ := ht.exists_isMaxOn ⟨fun _ => b,fun _ => hb'⟩ hc.continuousOn
  have hg : IsGreatest (inscribedVolumes B) (volume.real (convexHull ℝ (Set.range z))) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hmax hw
  rwa [hg.csSup_eq]

/-- Lemma 6 for every nonempty compact convex body and every common apex.
The supremum on the right is attained (`inscribed_max`). No origin,
symmetry, smoothness, or positive-intersection assumption is imposed. -/
theorem lemma6 {B : Set E} (hb : IsCompact B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (x : ι → E) (hx : AffineIndependent ℝ x) (p : E) :
    (∏ i, volume.real (B ∩ ballCone x i p)) ^ (1 / (↑(k+1 : ℕ):ℝ)) ≤
      ((k:ℝ)/(k+1))^k * sSup (inscribedVolumes B) := by
  obtain ⟨z,hz,h⟩ := inscribed_bound hb hc hn x hx p
  exact h.trans (mul_le_mul_of_nonneg_left ((inscribed_max hb hn).2 ⟨z,hz,rfl⟩) (by positivity))

end PachSelection
