module
public import InteriorLimit
public import MixedEntropy
public import ComplementPrice
public import ComplementLimits
public import HiddenTail
public import PositiveTest
public import SeparatedTail

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Topology NNReal ENNReal

/-- Increment-relative entropy on the interval `[1,exp u]`. -/
def windowKL (ρ u : ℝ) := klDiv (mixedIncrements ρ u) (reference (duration u))

/-- The constant is determined by the mixed Bessel process alone. -/
def gamma (ρ : ℝ) := 1/2 - limUnder atTop (fun u => (windowKL ρ u).toReal / u)

/-- Identifying the logarithmic cost of observing the surviving mask. The
complementary conditional tests show there is no unaccounted entropy between
windows. A test of the other path alone witnesses a strictly positive gap. -/
theorem entropy_rate {ρ σ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hσ : 0 < σ) :
    (∀ u, 0 < u → windowKL ρ u ≠ ∞) ∧
    Tendsto (fun u => (windowKL ρ u).toReal / u) atTop (𝓝 (1/2-gamma ρ)) ∧
    Tendsto (fun n => survivorEntropy ρ σ n / logLength n) atTop (𝓝 (1/2-gamma ρ)) ∧
    0 < gamma ρ := by
  have hab := variance_weights hρ
  obtain ⟨R,hR,ht⟩ := complementary_tests hab
  obtain ⟨r,hr,hr',hbound,hgap⟩ := entropy_limits hρ hσ (interior_limit hab hσ) (by
    refine ⟨R,hR,?_⟩
    filter_upwards [ht] with u hu
    obtain ⟨x,hx,_,⟨g,hg,rfl⟩,he⟩ := hu
    exact ⟨x,hx,g,hg,he⟩)
  have hm (u : ℝ) (hu : 0 < u) := mixed_entropy hρ hu (hbound u hu)
  have hkl : Tendsto (fun u => (windowKL ρ u).toReal / u) atTop (𝓝 r) := by
    refine hr'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [windowKL,(hm u hu).2]
  have hg : gamma ρ = 1/2-r := by rw [gamma,hkl.limUnder_eq]
  rw [hg,sub_sub_cancel]
  refine ⟨fun u hu => ?_,hkl,hr,?_⟩
  · rw [windowKL,(hm u hu).1]
    exact ENNReal.ofReal_ne_top
  have ha : 0 < √ρ := sqrt_pos.2 hρ.1
  have hb : 0 < √(1-ρ) := sqrt_pos.2 (sub_pos.mpr hρ.2)
  have ha' : √ρ < 1 := by nlinarith [sq_sqrt hρ.1.le,hρ.2]
  obtain ⟨u,hu,x,y,he⟩ := separated_tail ha' hb
  obtain ⟨g,hg',hp⟩ := positive_test hab (duration_pos hu) _
    ((hidden_tail hab ha hb (duration_pos hu) x y).trans_lt he)
  exact (div_pos hp hu).trans_le (hgap u hu g hg')

end
end CriticalOverlap
