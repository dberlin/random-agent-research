module

public import ExteriorConeRightFinish
public import ExteriorConeMassConvex
public import ExteriorConeMiddleBudget

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Set ConeTransfer

namespace Cone

/-- The signed tests no longer depend on a tangent root, a choice of
corrections, or feasibility. Coincidence is settled by the exact diagonal. -/
def Compact (s : Strip) (n : ℕ) (K : ℝ) : Prop :=
  ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (left s) (rightCut s), x ≠ axis n K T →
    Budget.Check s n K T x

lemma middle_domain {s : Strip} {x : ℝ} (hx : x ∈ Icc (left s) (rightCut s)) :
    x ∈ Icc (-2.25:ℝ) 3.25 :=
  ⟨le_trans (by cases s <;> norm_num [left]) hx.1,
    hx.2.trans (by cases s <;> norm_num [rightCut])⟩

theorem Compact.cones {s : Strip} {n : ℕ} {K t : ℝ} (h : Compact s n K)
    (hs : s.Covers n K) (hb : Bounds s n K) (hr : Left.Certified s ∧ RightRanges s)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) : Cones hs t := by
  have hc := FieldCost.verified s (1/n) t
  refine cones_of_regions hs ?_ (right_point hr.2 hs ht ht₀ he hb hc) ?_
  · intro T hT x hx hxL hf
    obtain ⟨e⟩ := hr.1.left hs ht ht₀ he hb hT
    exact left_point hs ht ht₀ he hb hc hT e hx hxL hf
  intro T hT x hx _ _
  apply middle hs ht ht₀ he hb hT hx
  intro hne
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hm := middle_domain hx
  have h₀ : 3.25 < √(n:ℝ) := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3.25)).mpr (by linarith [hs.1])
  have ha : x ∈ SignedTangent.band n := ⟨by linarith [hm.1],hm.2.trans_lt h₀⟩
  exact (h T hT x hx hne).middle hs ht ht₀ he hb hT
    (Divide.second_mass_nonneg hn (axis_band hs hT).2 ha hne)

end Cone

theorem Remaining.of_compact {n : ℕ} {K : ℝ}
    (hb : ∀ s : Strip, s.Covers n K → Bounds s n K)
    (hr : ∀ s : Strip, Cone.Left.Certified s ∧ Cone.RightRanges s)
    (hc : ∀ s : Strip, s.Covers n K → Cone.Compact s n K) : Remaining n K := by
  intro s hs
  exact ⟨hb s hs,fun _ ht ht₀ he => (hc s hs).cones hs (hb s hs) (hr s) ht ht₀ he⟩

end SphericalCovering.AngularLoss.Exterior.C16
