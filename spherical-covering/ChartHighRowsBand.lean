module

public import ChartHighRowsTest
public import ChartHighFrame101

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartHighRows
open ChartMiddle ChartGaussian ChartGaussian.Envelope ChartGaussian.Moments
open ChartRadiusBox ChartShared
open ChartHighFrame101 (costs)
open Real

variable {p : Prices} {j : ℕ}

def edge (j : ℕ) := ChartMiddle.edge 101 80 j

theorem edge_sq (j : ℕ) : edge j ^ 2 = 99*((j:ℝ)/80)^2 := by
  unfold edge ChartMiddle.edge
  norm_num [div_pow,mul_pow,Real.sq_sqrt]
  ring

lemma split_pass (h : pass j p = true) :
    radiusOK j p = true ∧ Cost.valid 101 18 80 j ticks p.data = true := by
  simpa only [pass,Bool.and_eq_true] using h

lemma price_bound (h : pass j p = true) : edge (j+1) ≤ p.Y := by
  have e := (split_pass h).2
  simp only [ChartMiddle.Cost.valid,decide_eq_true_eq] at e
  obtain ⟨_,_,_,_,_,hy,hy',_⟩ := e
  apply le_of_sq_le_sq _ (by exact_mod_cast hy)
  rw [edge_sq]
  replace hy' := Rat.cast_le (K := ℝ) |>.mpr hy'
  norm_num at hy' ⊢
  exact hy'

lemma radius_bound (h : pass j p = true) :
    0 < costs.beta 101 (edge j) (edge (j+1)) ∧
    costs.radius (costs.beta 101 (edge j) (edge (j+1))) (edge (j+1)) ≤ p.R := by
  have hy := price_bound h
  have hy' : 0 ≤ edge (j+1) := by unfold edge ChartMiddle.edge; positivity
  have ht : √2 ≤ (Cost.rt:ℝ) := Real.sqrt_le_iff.mpr (by norm_num [Cost.rt])
  have hb : (beta j p.Y:ℝ) ≤ costs.beta 101 (edge j) (edge (j+1)) := by
    have hsq := pow_le_pow_left₀ hy' hy 2
    rw [costs,Box.beta,edge_sq j]
    unfold beta
    push_cast
    norm_num
    linarith only [hsq,hy,ht]
  have e := (split_pass h).1
  simp only [radiusOK,decide_eq_true_eq] at e
  obtain ⟨hz,hz',hr⟩ := e
  replace hz := Rat.cast_pos (K := ℝ) |>.mpr hz
  replace hz' := Rat.cast_le (K := ℝ) |>.mpr hz'
  replace hr := Rat.cast_le (K := ℝ) |>.mpr hr
  replace hb := hz'.trans hb
  push_cast at hb hr
  have hp := lt_of_lt_of_le (by positivity) hb
  have hlo : (p.z:ℝ) ≤ root (costs.beta 101 (edge j) (edge (j+1))) costs.a₄ := by
    rw [root,le_sub_iff_add_le]
    apply le_sqrt_of_sq_le
    change ((p.z:ℝ)+0.739)^2 ≤ _ + (0.739:ℝ)^2
    linarith only [hb]
  refine ⟨hp,le_trans ?_ hr⟩
  unfold Box.radius
  have h₅ : costs.a₅ = 181/100 := by norm_num [costs]
  have h₆ : costs.a₆ = 49/1000 := by norm_num [costs]
  rw [h₅,h₆]
  have hY := hy'.trans hy
  gcongr

def band (w : Fin 4 ↪ Fin 101) (j : ℕ) (p : Prices) : Band 101 :=
  let b := p.data.band w 18 80 j ticks
  { b with input := { b.input with U := ChartHighRows.top, poly := quartic } }

lemma scalar (w : Fin 4 ↪ Fin 101) (h : pass j p = true) : (band w j p).Scalar := by
  refine ⟨?_,?_,?_,?_,le_rfl,rfl,interpolation _ rfl rfl rfl,ChartHighRows.support,
    coefficients,Cost.comparison (split_pass h).2 (by decide) w⟩
  all_goals norm_num [band,Prices.data,Cost.Data.band,Cost.Data.choice,Choice.band,Choice.input,
    ChartHighRows.top,row]

lemma regular (w : Fin 4 ↪ Fin 101) (h : Inputs) (u : ℝ) (hu : u ∈ Set.Icc (18:ℝ) 18.46) :
    Certified (fun F => RegularChecks F (band w j p).input u) := by
  obtain ⟨entries,valid,verified⟩ := h u hu
  refine ⟨entries,valid,fun F hf => ?_⟩
  have hc := (verified F hf).checks w p.R p.Y p.Z 1259335224002 ChartHighRows.top quartic
  rw [show (1/2000:ℝ) = ((1/2000:ℚ):ℝ) by norm_num] at hc
  exact hc

theorem one (h : Inputs) (ok : pass j p = true) :
    Rows 101 18 18.46 0.0005 costs (edge j) (edge (j+1)) := by
  let w : Fin 4 ↪ Fin 101 := Fin.castLEEmb (by decide)
  obtain ⟨hp,hr⟩ := radius_bound ok
  refine .leaf ⟨band w j p,by unfold edge ChartMiddle.edge; positivity,hp,hr,?_,le_rfl,
    ?_,?_,?_,?_,?_,scalar w ok,ChartHighRows.regular w h⟩
  · norm_num [band,Prices.data,Cost.Data.band,Choice.band,row]
  · change ((j:ℝ)/((80:ℕ):ℝ))^2 ≤ _
    rw [edge_sq]; norm_num
  · change _ ≤ (((j+1:ℕ):ℝ)/((80:ℕ):ℝ))^2
    rw [edge_sq]; norm_num
  all_goals norm_num [band,Prices.data,Cost.Data.band,Cost.Data.choice,Choice.band,Choice.input,
    ChartHighRows.top,row]

end SphericalCovering.ChartHighRows
