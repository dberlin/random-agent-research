module

import all AngularBands
import all ExteriorConeLeftAux
public import AngularRootExit
public import AngularRootNegativeScale
public import AngularRootTilt
public import AngularRootPositive

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior Exterior.Diagonal Exterior.C16.Cone

/-- Unlike a uniform bound on the two rays separately, the shared C mean
keeps the auxiliary square small compared to the cost even at the lower end. -/
theorem negative {T x : ℝ} {hr : Band.initial.Covers ((46:ℕ):ℝ) 6.5}
    (hb : proposal.Budgets 46 6.5) (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46)
    (hx₀ : x ≤ -3.5) (hf : T ≤ √6.5*x/46+√((1-6.5/46)*(1-x^2/46))) :
    Nonempty (proposal.RayBounds hr hb 0.75 T x) := by
  let φ := proposal.fields hr hb
  let c := zMean 46 x (fun y => value 30 proposal.C (rayS 46 6.5 T x y))
  obtain ⟨hs,hm,hw,hv,hf₀⟩ := negative_scale ht hx hx₀
  obtain ⟨hh,hc⟩ := tilt ht hx hx₀ hf
  change c ∈ Icc (-0.176:ℝ) 1.051 at hc
  obtain ⟨hX,hY⟩ := paired ht hx hx₀ hf
  obtain ⟨hp,hj⟩ := exit_rays (T := T) hr hb hx hx₀
  obtain ⟨ha,ha'⟩ := ExitBounds.squares hc
  refine ⟨⟨exitScale 46 6.5 x,c+0.25,7,1.65,max 0.26 (0.78*c+0.27),
    by linarith,by linarith [hc.1],by norm_num,?_,hw,hv,?_,ha,ha'⟩⟩
  · rw [hp]
    refine ExitBounds.price ht hs hm hh hc.1 ?_ ?_ hX hf₀
    · exact (φ.bg T ht).trans (by norm_num [eps])
    have hu := (φ.bf T ht).2
    unfold eps at hu ⊢
    linarith only [hu]
  · rw [hj]
    refine ExitBounds.aux ht.2 hs hm hc.1 hY ?_ ((φ.bj T ht).trans (by norm_num [eps]))
    exact b_average (n := 46) (φ := proposal.profile hr hb) (by norm_num) hx
      (fun _ hy => AngularRoot.Cell.rayS_mem (by norm_num) ht hx hf hy.le)
      (fun _ hu => (field_bounds hu).2.2.1)

/-- It remains to check the bounded open interval between the two tails. -/
def Middle : Prop :=
  ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ Ioo (-3.5:ℝ) 3.5,
    T ≤ √6.5*x/46 + √((1-6.5/46)*(1-x^2/46)) → T ≤ 1-(√6.5-x)^2/(2*46) →
    x ≠ axis 46 6.5 T →
    0 ≤ proposal.D 46 6.5 T x ∧
    6.5 * angularN 46 x ^ 2 ≤ 500 * proposal.weight 46 6.5 0.75 x * proposal.D 46 6.5 T x ∧
    proposal.E 46 6.5 T x ^ 2 ≤ (18/100) * proposal.weight 46 6.5 0.75 x * proposal.D 46 6.5 T x

theorem Middle.below (h : Middle) (hb : proposal.Budgets 46 6.5) : BelowCut := by
  intro T ht x h₀ hx h₁ h₂ hne
  rcases le_or_gt x (-3.5) with e|e
  · have hx' : x ∈ SignedTangent.band 46 :=
      abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; exact hx))
    obtain ⟨b⟩ := negative (hr := by norm_num [Band.Covers,Band.row]) hb ht hx' e h₁
    exact b.sound ht hx' hne
  exact h T ht x ⟨e,h₀⟩ h₁ h₂ hne

end SphericalCovering.AngularLoss.AngularRoot.Cell
