module

public import PlanarSweep

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set
variable {μ ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The four unconditional one-third masses in the rotating frame. -/
structure CutData (μ ν : Measure Plane) (θ h t u v : ℝ) : Prop where
  hu : u ∈ Icc (0:ℝ) π
  hv : v ∈ Icc (0:ℝ) π
  first : leftMass μ θ h t u = 1/3
  opp : leftMass ν (θ+π) (-h) (-t) u = 1/3
  last : upper μ (θ+π) (-h) - leftMass μ (θ+π) (-h) (-t) (π-v) = 1/3
  oppLast : upper ν θ h - leftMass ν θ h t (π-v) = 1/3

lemma RegularLaw.bracket (H : RegularLaw μ) {θ b : ℝ} (hb : upper μ θ b = 1/2) :
    ∃ l r, l < b ∧ b < r ∧ upper μ (θ+π) (-l) = 1/3 ∧ upper μ θ r = 1/3 := by
  obtain ⟨l,hl⟩ := H.quantile θ (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  obtain ⟨r,hr⟩ := H.quantile θ (by norm_num : (0:ℝ) < 1/3) (by norm_num)
  exact ⟨l,r,(H.upper_anti θ).lt_iff_gt.mp (by linarith only [hb,hl]),
    (H.upper_anti θ).lt_iff_gt.mp (by linarith only [hb,hr]),
    by linarith only [H.upper_add θ l,hl],hr⟩

/-- A regular pair of laws admits a common pivot and matching opposite
thirds. There is no assumed bisector or prescribed orientation. -/
theorem opposite_cuts (H : RegularLaw μ) (K : RegularLaw ν) :
    ∃ θ h t u v, CutData μ ν θ h t u v := by
  obtain ⟨θ,b,hb,kb⟩ := bisector H K
  obtain ⟨l₁,r₁,hl₁,hr₁,hl₁',hr₁'⟩ := H.bracket hb
  obtain ⟨l₂,r₂,hl₂,hr₂,hl₂',hr₂'⟩ := K.bracket kb
  let l := max l₁ l₂
  let r := min r₁ r₂
  have hl : l < b := max_lt hl₁ hl₂
  have hr : b < r := lt_min hr₁ hr₂
  let A := leftMass μ θ
  let B := opposite (leftMass ν (θ+π))
  let C := dual (leftMass μ (θ+π))
  let D := opposite (dual (leftMass ν θ))
  have f : Crossing A B := (H.sweep θ).crossing (K.sweep (θ+π))
  have g : Crossing C D := (H.sweep (θ+π)).dual_sweep.crossing (K.sweep θ).dual_sweep
  have hA (a : ℝ) : A a 0 π = upper μ θ a := leftMass_end _ _ _ _
  have hB (a : ℝ) : B a 0 π = upper ν (θ+π) (-a) := leftMass_end _ _ _ _
  have hC (a : ℝ) : C a 0 π = upper μ (θ+π) (-a) := by
    simp only [C,dual,sub_self,H.left_zero,sub_zero,leftMass_end]
  have hD (a : ℝ) : D a 0 π = upper ν θ a := by
    simp only [D,opposite,dual,neg_neg,sub_self,K.left_zero,sub_zero,leftMass_end]
  have hleft : 1/3 < A l 0 π ∧ 1/3 < D l 0 π ∧ (B l 0 π = 1/3 ∨ C l 0 π = 1/3) := by
    rw [hA,hD,hB,hC]
    refine ⟨by linarith only [hb,H.upper_anti θ hl],by linarith only [kb,K.upper_anti θ hl],?_⟩
    rcases max_choice l₁ l₂ with h | h
    · right; exact (congrArg (fun a => upper μ (θ+π) (-a)) h).trans hl₁'
    · left; exact (congrArg (fun a => upper ν (θ+π) (-a)) h).trans hl₂'
  have hright : 1/3 < C r 0 π ∧ 1/3 < B r 0 π ∧ (D r 0 π = 1/3 ∨ A r 0 π = 1/3) := by
    rw [hC,hB,hD,hA]
    refine ⟨by linarith only [H.upper_add θ r,hb,H.upper_anti θ hr],
      by linarith only [K.upper_add θ r,kb,K.upper_anti θ hr],?_⟩
    rcases min_choice r₁ r₂ with h | h
    · right; exact (congrArg (upper μ θ) h).trans hr₁'
    · left; exact (congrArg (upper ν θ) h).trans hr₂'
  have hint (a : ℝ) (ha : a ∈ Ioo l r) :
      1/3 < A a 0 π ∧ 1/3 < B a 0 π ∧ 1/3 < C a 0 π ∧ 1/3 < D a 0 π := by
    rw [hA,hB,hC,hD]
    have ha₁ : l₁ < a := lt_of_le_of_lt (le_max_left _ _) ha.1
    have ha₂ : l₂ < a := lt_of_le_of_lt (le_max_right _ _) ha.1
    have hb₁ : a < r₁ := ha.2.trans_le (min_le_left _ _)
    have hb₂ : a < r₂ := ha.2.trans_le (min_le_right _ _)
    exact ⟨hr₁'.symm.trans_lt (H.upper_anti θ hb₁),
      hl₂'.symm.trans_lt (K.upper_anti _ (neg_lt_neg ha₂)),
      hl₁'.symm.trans_lt (H.upper_anti _ (neg_lt_neg ha₁)),hr₂'.symm.trans_lt (K.upper_anti θ hb₂)⟩
  obtain ⟨h,_,t,u,hu,v,hv,ha,hb',hc,hd⟩ := simultaneous_crossing f g (hl.trans hr) hleft hright hint
  refine ⟨θ,h,t,u,v,hu,hv,ha,hb',?_,?_⟩
  · simpa only [C,dual,leftMass_end] using hc
  · simpa only [D,opposite,dual,neg_neg,leftMass_end] using hd

end PachSelection.OppositeThirds
