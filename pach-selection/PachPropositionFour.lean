module

public import PachSphereSector
public import PachCoreAverage
public import PachSymmetryFactor

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Finset Filter Topology Metric
variable {d : ℕ}
local notation "ι" => Fin d

/-- Fu–Li, Corollary 3.7, in supremum form for a single convex body.
Only strictly smaller comparison factors are tested. In particular we
do not assume the maximizing center exists or choose it measurably. -/
def FuLi (d : ℕ) := ∀ b : ℝ, 0 < b → b < symmetryFactor d → CoreBound d b

lemma mass_nonneg (A : Set (Sphere d)) : 0 ≤ sphericalMass A :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma separated_mass (hd : 0 < d) {b : ℝ} (hb : 0 < b) (hcore : CoreBound d b)
    (A : ι → Set (Sphere d)) (ha : ∀ i, MeasurableSet (A i)) (h : Separated A) :
    (∏ i, sphericalMass (A i))^(1/(d:ℝ)) ≤ 2^d/(b*d.factorial*ballKappa d) := by
  have hk := ballKappa_pos hd
  apply root_le hd (prod_nonneg fun i _ => mass_nonneg (A i)) (by positivity)
  by_cases hp : ∀ i, 0 < sphericalMass (A i)
  · let R (i : ι) := convexHull ℝ (sector (A i))
    have hr (i : ι) : R i ⊆ closedBall 0 1 := convexHull_min (sector_ball (A i)) (convex_closedBall _ _)
    have hle (i : ι) : ballKappa d * sphericalMass (A i) ≤ volume.real (R i) := by
      rw [← sector_mass hd (ha i)]
      exact measureReal_mono (subset_convexHull ℝ _) (measure_ne_top_of_subset (hr i)
        (isCompact_closedBall (0:V d) 1).measure_lt_top.ne)
    have hvol := independent_volume hd hb hcore h.sector_independent (fun i => convex_convexHull ℝ _)
      (fun i => (mul_pos hk (hp i)).trans_le (hle i)) hr
    have hprod : ∏ i, ((b*ballKappa d)*sphericalMass (A i)) ≤ (2^d/(d.factorial:ℝ))^d := by
      refine le_trans (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (mul_pos hb hk).le (mass_nonneg (A i))) ?_) hvol
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hle i) hb.le
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hprod
    rw [show 2^d/(b*d.factorial*ballKappa d) = (2^d/(d.factorial:ℝ))/(b*ballKappa d) by
          rw [← div_mul_eq_div_div]; congr 1; ring,
      div_pow,le_div_iff₀ (by positivity),mul_comm]
    exact hprod
  · push Not at hp
    obtain ⟨i,hi⟩ := hp
    rw [prod_eq_zero (mem_univ i) (le_antisymm hi (mass_nonneg _))]
    positivity

/-- Proposition 4 with the elementary symmetry constant `2⁻ᵈ`. -/
theorem proposition4_elementary (hd : 0 < d) (A : ι → Set (Sphere d))
    (ha : ∀ i, MeasurableSet (A i)) (h : Separated A) :
    (∏ i, sphericalMass (A i))^(1/(d:ℝ)) ≤ 2^d/(((2:ℝ)^d)⁻¹*d.factorial*ballKappa d) :=
  separated_mass hd (by positivity) (elementary_core d) A ha h

/-- Proposition 4. All masses are for the full normalized sphere, and
separation concerns every choice of hull representatives. -/
theorem proposition4 (hd : 0 < d) (hFL : FuLi d) (A : ι → Set (Sphere d))
    (ha : ∀ i, MeasurableSet (A i)) (h : Separated A) :
    (∏ i, sphericalMass (A i))^(1/(d:ℝ)) ≤ 2^d/(symmetryFactor d*d.factorial*ballKappa d) := by
  let p := (∏ i, sphericalMass (A i))^(1/(d:ℝ))
  have hk := ballKappa_pos hd
  have hb := symmetryFactor_pos d
  rw [le_div_iff₀ (by positivity)]
  have hc : Continuous (fun b : ℝ => p*(b*d.factorial*ballKappa d)) := by fun_prop
  apply le_of_tendsto (hc.continuousWithinAt (x := symmetryFactor d) (s := Set.Iio (symmetryFactor d))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with b h₁ h₂
  have hb' : 0 < b := h₂
  exact (le_div_iff₀ (by positivity)).mp (separated_mass hd hb' (hFL b hb' h₁) A ha h)

end PachSelection.OrthantWitness
