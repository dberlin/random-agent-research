module

public import ChartMiddleCoupledCost

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled.Pilot
open ChartGaussian.Moments

/-- Common upper costs for the concentration estimates on the entire band.
The second coefficient is negative, so the lower angular endpoint goes there. -/
noncomputable def box : ChartRadiusBox.Box := ⟨13/100,-1,31/100,13/20,33/25,3/50⟩

def drift : ℚ := 3/1000

def ymax (j : ℕ) : ℚ := (3317/500)*((j+1:ℕ):ℚ)/180

structure Row where
  z : ℚ
  R : ℚ

def Row.data (r : Row) (j : ℕ) : Cost.Data :=
  { price with R := r.R, Y := ymax j, Z := 7*r.R/5, δ := drift, rad := 41000000000 }

def Row.check (r : Row) (j : ℕ) : Bool :=
  decide (0 < r.z ∧ r.z^2+2*(13/20)*r.z ≤
    2-(ymax j)^2/46-(3/2)*(13/100)+44*((j:ℚ)/180)^2-(31/100)*ymax j ∧
    (33/25)/r.z+(3/50)*ymax j/r.z^2 ≤ r.R) &&
  Cost.valid 46 9 180 j N46K9.hats (r.data j)

variable {r : Row} {j : ℕ}

lemma Row.radius (hr : r.check j = true) : RadiusCheck box 46 180 j r.z r.R := by
  simp only [Row.check,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨hp,hb,hu⟩,_⟩ := hr
  have hy : edge 46 180 (j+1) ≤ (ymax j:ℝ) := by
    have hs : Real.sqrt (46-2) ≤ 3317/500 := Real.sqrt_le_iff.mpr (by norm_num)
    unfold edge ymax
    push_cast
    gcongr
  have hy' : 0 ≤ edge 46 180 (j+1) := by unfold edge; positivity
  have hx : (edge 46 180 j)^2 = 44*((j:ℝ)/180)^2 := by
    rw [edge,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  have h₂ : Real.sqrt 2 ≤ 3/2 := Real.sqrt_le_iff.mpr (by norm_num)
  replace hb := (Rat.cast_le (K := ℝ)).mpr hb
  replace hu := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hb hu
  refine ⟨by exact_mod_cast hp,?_,?_⟩
  · simp only [ChartRadiusBox.Box.beta,box,hx,Nat.cast_ofNat]
    linarith only [hb,pow_le_pow_left₀ hy' hy 2,h₂,hy]
  · dsimp only [box]
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) (sq_nonneg _))) hu

/-- No concentration assumptions enter this implication: the actual
reference estimates need only provide `box` and `drift` once per band. -/
def CoversRow (j : ℕ) : Prop :=
  ∃ z R, RadiusCheck box 46 180 j z R ∧ ∀ u ∈ slab 46 9 1,
    ∃ d : Choice 46, Certified (fun F => RegularChecks F (d.input 9 drift) u) ∧
      let b := d.band 9 180 j drift R N46K9.hats
      b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b)

lemma Row.covers (hr : r.check j = true) (hj : j < 180) (w : Fin 4 ↪ Fin 46) : CoversRow j := by
  refine ⟨r.z,r.R,Row.radius hr,fun u hu => ⟨(proposal.law.signed 5).choice 5 w (parameter u),
    regular hu 5 w drift,?_⟩⟩
  rw [Row.check,Bool.and_eq_true] at hr
  have hcost := hr.2
  have hbetter : Compute.better proposal (r.data j) = true := better
  exact (Compute.dominates hbetter).comparison (chart hu).1 hcost (by decide) hj w

end SphericalCovering.ChartMiddle.Coupled.Pilot
